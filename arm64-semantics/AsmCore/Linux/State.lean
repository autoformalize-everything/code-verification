/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Memory

/-!
# Linux User-Space OS State & VM Metadata (`AsmCore.Linux.State`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Purpose & Key Exports**: Linux-specific per-byte VM metadata (`LinuxVmMeta`: `lazyFree`, `anon`;
  `Memory := Mem LinuxVmMeta`; `isLazyFree`, `isAnon`, `allNoLazyFree`, `allAnon`), Linux kernel
  process/syscall state types (`OutputStream`, `TraceEvent`, `Timespec`,
  `FsEntry`, `FdAccessMode`, `FdKind`, `FsPath`, `FdEntry`,
  `FsState`, `SigAction`, `SigAltStack`, `LinuxOsState`), and `LinuxOsState` mutators/accessors.
-/

@[expose] public section

namespace AsmCore

/-! ## Linux Per-Byte VM Metadata (`LinuxVmMeta`, `Memory`) -/

/-- Linux per-byte virtual-memory metadata layered on top of architectural 3-bit `Perm`:
    - `lazyFree`: whether the byte is marked `lazyfree` via `madvise(..., MADV_FREE)` (Linux `7.3`,
      asynchronously zeroable until dirtied by a store).
    - `anon`: whether the byte belongs to an anonymous mapping (`vma_is_anonymous` on Linux `7.3`,
      `false` on file-backed `PT_LOAD` pages). -/
structure LinuxVmMeta where
  lazyFree : Bool := false
  anon     : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- Linux VM metadata policy for `Mem`: `MADV_FREE` (`lazyFree`) bytes fail closed on reads and
    are dirtied (`lazyFree := false`) on stores while preserving `anon`. -/
instance : VmMeta LinuxVmMeta where
  defaultMeta := {}
  readable v := !v.lazyFree
  onWrite v := { v with lazyFree := false }

/-- Linux 64-bit user-space virtual memory (`Mem LinuxVmMeta`). -/
abbrev Memory := Mem LinuxVmMeta

namespace Mem

/-- Whether the byte at `addr` is mapped and marked `lazyfree` via `MADV_FREE`
    (so its contents may be asynchronously reclaimed to zero by Linux `7.3` until overwritten). -/
def isLazyFree (m : Memory) (addr : BitVec 64) : Bool :=
  match m.cells addr with
  | some (some (_, v), _) => v.lazyFree
  | _ => false

/-- Whether the byte at `addr` is mapped as anonymous memory (`vma_is_anonymous` on Linux `7.3`;
    `false` on unmapped bytes and file-backed `PT_LOAD` pages). -/
def isAnon (m : Memory) (addr : BitVec 64) : Bool :=
  match m.cells addr with
  | some (some (_, v), _) => v.anon
  | _ => false

/-- Every byte of `[addr, addr + n)` (wrapping modulo `2^64`) has `isLazyFree = false`. -/
def allNoLazyFree (m : Memory) (addr : BitVec 64) : Nat → Bool
  | 0 => true
  | n + 1 => !m.isLazyFree addr && m.allNoLazyFree (addr + 1#64) n

/-- Every byte of `[addr, addr + n)` (wrapping modulo `2^64`) is mapped anonymous (`isAnon = true`). -/
def allAnon (m : Memory) (addr : BitVec 64) : Nat → Bool
  | 0 => true
  | n + 1 => m.isAnon addr && m.allAnon (addr + 1#64) n

/-- Count bytes in `[addr, addr + n)` satisfying `(m.perm a).w && !isStack a`
    (writable non-stack data bytes counted in Linux `mm->data_vm`, `mm/vma.h:621` `vm_is_data`). -/
def countDataRw (m : Memory) (isStack : BitVec 64 → Bool) (addr : BitVec 64) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    (if (match m.perm addr with | some p => p.w | none => false) && !isStack addr then 1 else 0) +
      m.countDataRw isStack (addr + 1#64) n

/-- Count bytes in `[addr, addr + n)` satisfying `(m.perm a).mapped && !isStack a`
    (mapped non-stack bytes that contribute to Linux `mm->data_vm` when made writable). -/
def countDataMapped (m : Memory) (isStack : BitVec 64 → Bool) (addr : BitVec 64) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    (if (m.perm addr).mapped && !isStack addr then 1 else 0) +
      m.countDataMapped isStack (addr + 1#64) n

end Mem

/-! ## Linux Process, Trace, File-System, & Signal State -/

/-- Output stream destination for byte-granular write events (`stdout` = fd 1, `stderr` = fd 2,
    or an arbitrary file descriptor `fd`). -/
inductive OutputStream where
  | stdout
  | stderr
  | fd (num : BitVec 64)
  deriving DecidableEq, Repr, Inhabited, BEq

namespace OutputStream

/-- Map a Linux file descriptor (`1` = `stdout`, `2` = `stderr`) to its `OutputStream`. -/
def ofFd (fd : BitVec 64) : OutputStream :=
  if fd == 1#64 then .stdout
  else if fd == 2#64 then .stderr
  else .fd fd

end OutputStream

/-- Observable event in the execution trace. -/
inductive TraceEvent where
  /-- A byte written by the `write` system call (byte granularity). -/
  | writeByte (stream : OutputStream) (byte : BitVec 8)
  /-- `openat` changed the contents of regular file `path` without writing bytes: it created the
      missing file (`O_CREAT`) or truncated an existing one (`O_TRUNC`, also when it was already
      empty). Not output (`traceStreamBytes` drops it). With the `writeByte (.fd _)` events of
      `write`, it is an event of every system call that changes `FsState.files`, so a trace
      segment without either event tells that the system calls left the files alone. -/
  | fileChanged (path : String)
  /-- A byte read from standard input (`fd = 0` / `.stdio` read) at byte granularity. Ignored by
      `traceStreamBytes` / `stdoutBytes` / `stderrBytes`. -/
  | readStdinByte (byte : BitVec 8)
  deriving DecidableEq, Repr, Inhabited, BEq

namespace TraceEvent

/-- Single-byte read event from `stdin` (`fd = 0`). -/
def stdin (byte : BitVec 8) : TraceEvent := .readStdinByte byte

/-- Single-byte write event to `stdout` (`fd = 1`). -/
def stdout (byte : BitVec 8) : TraceEvent := .writeByte .stdout byte

/-- Single-byte write event to `stderr` (`fd = 2`). -/
def stderr (byte : BitVec 8) : TraceEvent := .writeByte .stderr byte

/-- Convert a sequence of bytes written to `stream` into byte-granular `TraceEvent`s. -/
def ofBytes (stream : OutputStream) (bytes : List (BitVec 8)) : List TraceEvent :=
  bytes.map (.writeByte stream)

/-- Convert a sequence of bytes read from `stdin` into byte-granular `TraceEvent`s. -/
def ofStdinBytes (bytes : List (BitVec 8)) : List TraceEvent :=
  bytes.map .readStdinByte

end TraceEvent

/-- Per-call result of a Linux `clock_gettime` syscall (`struct __kernel_timespec` in
    `include/uapi/linux/time_types.h`, written by `put_timespec64` in `kernel/time/time.c`).

    **Per-call invariants guaranteed by the Linux kernel across all modeled clock IDs `0..7`**
    (`CLOCK_REALTIME = 0`, `CLOCK_MONOTONIC = 1`, `CLOCK_PROCESS_CPUTIME_ID = 2`,
    `CLOCK_THREAD_CPUTIME_ID = 3`, `CLOCK_MONOTONIC_RAW = 4`, `CLOCK_REALTIME_COARSE = 5`,
    `CLOCK_MONOTONIC_COARSE = 6`, `CLOCK_BOOTTIME = 7` in `kernel/time/posix-timers.c` and
    `lib/vdso/gettimeofday.c`):
    - **Normalized nanoseconds (`0 ≤ tv_nsec < 1_000_000_000`, enforced by `Fin 1000000000`)**;
    - **Seconds (`sec : BitVec 64`, unconstrained)** (capturing `CONFIG_TIME_NS` negative
      normalization and backward `CLOCK_REALTIME` adjustments). -/
structure Timespec where
  sec  : BitVec 64 := 0#64
  nsec : Fin 1000000000 := ⟨0, Nat.zero_lt_succ _⟩
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Inode payload in the local file system (`file` byte sequence or `dir` directory entry). -/
inductive FsEntry where
  | file (bytes : List (BitVec 8))
  | dir
  deriving DecidableEq, Repr, Inhabited, BEq

/-- File-descriptor access mode (`O_RDONLY`, `O_WRONLY`, `O_RDWR`). -/
inductive FdAccessMode where
  | rdonly
  | wronly
  | rdwr
  deriving DecidableEq, Repr, Inhabited, BEq

namespace FdAccessMode

/-- True when the open file description permits reading (`O_RDONLY` or `O_RDWR`). -/
def canRead : FdAccessMode → Bool
  | .rdonly | .rdwr => true
  | .wronly => false

/-- True when the open file description permits writing (`O_WRONLY` or `O_RDWR`). -/
def canWrite : FdAccessMode → Bool
  | .wronly | .rdwr => true
  | .rdonly => false

end FdAccessMode

/-- Descriptor backend tag for entries in `FsState.fds`:
    - `localFile`: regular file backed by `FsState.files`.
    - `localDir`: read-only directory descriptor (`O_RDONLY`, `S_IFDIR | 0755`) backed by
      `FsState.files`.
    - `stdio`: standard stream (`stdin` / `stdout` / `stderr`), stored out of band from the
      working-directory file namespace (`FsState.entries`) in `FsState.stdin` / `LinuxOsState.trace`.
    - `custom (tag : Nat)`: extension slot for custom descriptor backends sharing `FsState.fds`. -/
inductive FdKind where
  | localFile
  | localDir
  | stdio
  | custom (tag : Nat)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Linux 64-bit `MAX_LFS_FILESIZE` (`include/linux/fs.h`, `LLONG_MAX = 2 ^ 63 - 1`): maximum
    file size and byte offset (`loff_t`) representable in a signed 64-bit file offset. -/
def MAX_LFS_FILESIZE : Nat := 2 ^ 63 - 1

/-- Canonical relative path in the working-directory file-system model (`[]` = `"."`). -/
abbrev FsPath := List String

/-- Split `s` on `'/'` into raw path segments using pure `List Char` recursion so path
    normalization reduces directly in the Lean kernel (`rfl` / `decide +kernel`) across `module`
    boundaries. -/
def splitSlash (s : String) : List String :=
  let rec go (cur : List Char) : List Char → List String
    | [] => [String.ofList cur.reverse]
    | '/' :: cs => String.ofList cur.reverse :: go [] cs
    | c :: cs => go (c :: cur) cs
  go [] s.toList

/-- True when `path` begins with `'/'`. -/
def hasLeadingSlash (path : String) : Bool :=
  path.toList.head? == some '/'

/-- True when `path` contains a `".."` path segment. -/
def hasDotDot (path : String) : Bool :=
  (splitSlash path).contains ".."

/-- Normalize a relative POSIX pathname into its canonical non-empty, non-`"."` path segments
    (`normalizePath "./foo" = ["foo"]`, `normalizePath ".//a/./b/" = ["a", "b"]`,
    `normalizePath "." = []`, `normalizePath "./" = []`). -/
def normalizePath (path : String) : FsPath :=
  (splitSlash path).filter fun seg => !seg.isEmpty && seg != "."

/-- Non-empty path prefixes of `segs` in top-down order
    (`FsPath.nonEmptyPrefixes ["a", "b", "c"] = [["a"], ["a", "b"], ["a", "b", "c"]]`). -/
def FsPath.nonEmptyPrefixes : FsPath → List FsPath
  | [] => []
  | s :: rest => [s] :: (nonEmptyPrefixes rest).map (s :: ·)

/-- Join `List (List Char)` segments with `'/'` using pure `List Char` recursion. -/
def joinSlashChars : List (List Char) → List Char
  | [] => []
  | [s] => s
  | s :: rest => s ++ ('/' :: joinSlashChars rest)

/-- Canonical `String` form of `p : FsPath` (`[] ↦ "."`, `["a", "b"] ↦ "a/b"`). -/
def FsPath.toPathString : FsPath → String
  | [] => "."
  | segs => String.ofList (joinSlashChars (segs.map String.toList))

/-- Standard-stream backend kind for `FdKind.stdio` descriptors (`fd ∈ {0, 1, 2}` and duplicates):
    - `pipe`: non-seekable FIFO/pipe (`S_IFIFO | 0600`, `lseek` returns `-ESPIPE`, tty ioctls return `-ENOTTY`);
    - `tty`: interactive character terminal (`S_IFCHR | 0620`, `lseek` returns `-ESPIPE`, `TIOCGWINSZ`/`TCGETS` succeed);
    - `regFile`: redirected seekable regular file (`S_IFREG | 0644`, `lseek` succeeds). -/
inductive StdioKind where
  | pipe
  | tty
  | regFile
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Linux kernel `struct winsize` (`include/uapi/asm-generic/termios.h`, 8 bytes little-endian).
    Defaults to a standard 24×80 terminal (`ws_row = 24`, `ws_col = 80`, `0` pixel dimensions). -/
structure TtyWinsize where
  row    : BitVec 16 := 24#16
  col    : BitVec 16 := 80#16
  xpixel : BitVec 16 := 0#16
  ypixel : BitVec 16 := 0#16
  deriving DecidableEq, Repr, Inhabited, BEq

namespace TtyWinsize

/-- Little-endian 8-byte serialization of `struct winsize`. -/
def toBytes (w : TtyWinsize) : List (BitVec 8) :=
  [ w.row.extractLsb' 0 8,    w.row.extractLsb' 8 8
  , w.col.extractLsb' 0 8,    w.col.extractLsb' 8 8
  , w.xpixel.extractLsb' 0 8, w.xpixel.extractLsb' 8 8
  , w.ypixel.extractLsb' 0 8, w.ypixel.extractLsb' 8 8 ]

end TtyWinsize

/-- Default 19-byte Linux `INIT_C_CC` control-character array (`include/asm-generic/termios.h`). -/
def defaultTermiosCc : Vector (BitVec 8) 19 :=
  #v[0x03#8, 0x1c#8, 0x7f#8, 0x15#8, 0x04#8, 0x00#8, 0x01#8, 0x00#8,
     0x11#8, 0x13#8, 0x1a#8, 0x00#8, 0x12#8, 0x0f#8, 0x17#8, 0x16#8,
     0x00#8, 0x00#8, 0x00#8]

/-- Linux `asm-generic` kernel `struct termios` (`include/uapi/asm-generic/termbits.h`, 36 bytes:
    4×4B flags + 1B `c_line` + 19B `c_cc`). Defaults to Linux PTY `tty_std_termios`
    (`ICRNL|IXON`, `OPOST|ONLCR`, `B38400|CS8|CREAD`,
    `ISIG|ICANON|ECHO|ECHOE|ECHOK|ECHOCTL|ECHOKE|IEXTEN`, `N_TTY`, `INIT_C_CC`). -/
structure TtyTermios where
  iflag : BitVec 32 := 0x00000500#32
  oflag : BitVec 32 := 0x00000005#32
  cflag : BitVec 32 := 0x000000bf#32
  lflag : BitVec 32 := 0x00008a3b#32
  line  : BitVec 8  := 0x00#8
  cc    : Vector (BitVec 8) 19 := defaultTermiosCc
  deriving DecidableEq, Repr, Inhabited, BEq

namespace TtyTermios

/-- Little-endian 36-byte serialization of Linux `asm-generic` `struct termios`. -/
def toBytes (t : TtyTermios) : List (BitVec 8) :=
  [ t.iflag.extractLsb' 0 8,  t.iflag.extractLsb' 8 8,
    t.iflag.extractLsb' 16 8, t.iflag.extractLsb' 24 8,
    t.oflag.extractLsb' 0 8,  t.oflag.extractLsb' 8 8,
    t.oflag.extractLsb' 16 8, t.oflag.extractLsb' 24 8,
    t.cflag.extractLsb' 0 8,  t.cflag.extractLsb' 8 8,
    t.cflag.extractLsb' 16 8, t.cflag.extractLsb' 24 8,
    t.lflag.extractLsb' 0 8,  t.lflag.extractLsb' 8 8,
    t.lflag.extractLsb' 16 8, t.lflag.extractLsb' 24 8,
    t.line ] ++ t.cc.toList

end TtyTermios

/-- Open file description entry in the process file-descriptor table (regular files, read-only
    directories, and standard streams). -/
structure FdEntry where
  path    : String
  accMode : FdAccessMode
  append  : Bool := false
  cloexec : Bool := false
  offset  : Nat  := 0
  kind    : FdKind := .localFile
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Process working-directory file-system tree (`entries`, keyed by canonical `FsPath` relative to
    `AT_FDCWD`, with `[]` denoting `"."`), out-of-band standard input stream bytes (`stdin`, plus
    optional subsequent interactive arrival chunks `stdinQueue` and shared `stdinPos`), standard
    stream kinds (`stdinKind`, `stdoutKind`, `stderrKind`), terminal geometry/settings
    (`ttyWinsize`, `ttyTermios`), optional non-negative `.tty`/`.regFile` `F_GETFL` status flags
    (`stdinFlags`, `stdoutFlags`, `stderrFlags`), closed stdio mask `stdioClosed`, and
    open file-descriptor table (`fd ∈ [3, 1024)` plus standard streams `0, 1, 2`). -/
structure FsState where
  entries     : FsPath → Option FsEntry := fun p => if p.isEmpty then some .dir else none
  stdin       : List (BitVec 8) := []
  stdinQueue  : List (List (BitVec 8)) := []
  stdinPos    : Nat := 0
  stdinKind   : StdioKind := .pipe
  stdoutKind  : StdioKind := .pipe
  stderrKind  : StdioKind := .pipe
  ttyWinsize  : TtyWinsize := {}
  ttyTermios  : TtyTermios := {}
  stdinFlags  : Option (BitVec 31) := none
  stdoutFlags : Option (BitVec 31) := none
  stderrFlags : Option (BitVec 31) := none
  stdioClosed : BitVec 3 := 0#3
  fds         : BitVec 64 → Option FdEntry := fun _ => none
  deriving Inhabited

namespace FsState

/-- Maximum open file descriptor number + 1 (`RLIMIT_NOFILE = 1024`). -/
def maxOpenFds : Nat := 1024

/-- Look up canonical relative path `p` in `fs`, treating CWD (`[]`) as always `.dir`. -/
def getEntry (fs : FsState) (p : FsPath) : Option FsEntry :=
  if p.isEmpty then some .dir else fs.entries p

/-- Update canonical relative path `p` in `fs.entries`. -/
def setEntry (fs : FsState) (p : FsPath) (e : Option FsEntry) : FsState :=
  { fs with entries := fun q => if q == p then e else fs.entries q }

/-- Look up `path` in `fs` under its canonical `normalizePath` key. -/
def files (fs : FsState) (path : String) : Option FsEntry :=
  fs.getEntry (normalizePath path)

/-- Update `path` in `fs` under its canonical `normalizePath` key (`(fs.setFile "./f" v).files "f" = v` by `rfl`). -/
def setFile (fs : FsState) (path : String) (e : Option FsEntry) : FsState :=
  fs.setEntry (normalizePath path) e

/-- Byte sequence backing an open `.localFile` or `.stdio` descriptor (`fs.stdin` for `.stdio`,
    `fs.files desc.path` regular-file bytes for `.localFile`, `[]` otherwise). -/
def fdBytes (fs : FsState) (desc : FdEntry) : List (BitVec 8) :=
  match desc.kind with
  | .stdio => fs.stdin
  | .localFile => match fs.files desc.path with | some (.file bs) => bs | _ => []
  | .localDir | .custom _ => []

/-- Update descriptor `fd` in `fs.fds`. -/
def setFd (fs : FsState) (fd : BitVec 64) (e : Option FdEntry) : FsState :=
  { fs with fds := fun k => if k == fd then e else fs.fds k }

/-- Allocate the lowest unused file descriptor `fd ∈ [minFd, maxOpenFds)`. -/
def allocFdFrom (fs : FsState) (minFd : Nat) : Option (BitVec 64) :=
  if minFd ≥ maxOpenFds then none
  else
    ((List.range (maxOpenFds - minFd)).find? fun i =>
      fs.fds (BitVec.ofNat 64 (i + minFd)) == none).map fun i => BitVec.ofNat 64 (i + minFd)

/-- Allocate the lowest unused file descriptor `fd ∈ [3, maxOpenFds)`. -/
def allocFd (fs : FsState) : Option (BitVec 64) :=
  fs.allocFdFrom 3

/-- True when standard descriptor `fd ∈ {0, 1, 2}` has been explicitly closed via `close(2)`. -/
def isStdioClosed (fs : FsState) (fd : BitVec 64) : Bool :=
  decide (fd.toNat < 3) && ((fs.stdioClosed.toNat >>> fd.toNat) &&& 1 == 1)

/-- Record standard descriptor `fd ∈ {0, 1, 2}` as closed in `fs.stdioClosed`. -/
def closeStdio (fs : FsState) (fd : BitVec 64) : FsState :=
  if fd.toNat < 3 then { fs with stdioClosed := fs.stdioClosed ||| (1#3 <<< fd.toNat) }
  else fs

/-- True when some standard descriptor `fd ∈ {0, 1, 2}` has been explicitly closed via `close(2)`
    and its slot is currently free (`fs.fds fd == none`), so Linux `get_unused_fd_flags` would
    allocate `fd < 3` rather than `fs.allocFd` (`≥ 3`). -/
def hasClosedFreeStdioSlot (fs : FsState) : Bool :=
  (fs.isStdioClosed 0#64 && fs.fds 0#64 == none) ||
  (fs.isStdioClosed 1#64 && fs.fds 1#64 == none) ||
  (fs.isStdioClosed 2#64 && fs.fds 2#64 == none)

/-- All bytes of `stdin` across the delivered prefix `fs.stdin` and remaining queued interactive
    arrival chunks `fs.stdinQueue`. -/
def allStdin (fs : FsState) : List (BitVec 8) :=
  fs.stdin ++ fs.stdinQueue.flatten

/-- Standard-stream backend kind for an open `FdKind.stdio` descriptor `desc` at slot `fd`:
    readable stdio descriptors (`fd 0` and any `F_DUPFD` duplicate of `stdin`) use `fs.stdinKind`,
    `fd 2` uses `fs.stderrKind`, and other writable stdio descriptors use `fs.stdoutKind`. -/
def stdioKindOf (fs : FsState) (fd : BitVec 64) (desc : FdEntry) : StdioKind :=
  if desc.accMode.canRead then fs.stdinKind
  else if fd == 2#64 then fs.stderrKind
  else fs.stdoutKind

/-- Exact unread bytes remaining on `stdin` (tracked by the sole shared `fs.stdinPos` offset
    across `fd 0`, any `F_DUPFD` duplicates of `stdin`, `lseek`, and `close(0)`). -/
def unreadStdin (fs : FsState) : List (BitVec 8) :=
  fs.allStdin.drop fs.stdinPos

end FsState

/-- Per-signal 32-byte kernel disposition entry (`struct k_sigaction` on 64-bit Linux,
    `include/linux/signal_types.h`): `handler` (`0` = `SIG_DFL`, `1` = `SIG_IGN`, or a recorded
    user-space handler address for synchronous fault signals `SIGSEGV` / `SIGBUS`), `flags`,
    `restorer`, and 64-bit `mask`. -/
structure SigAction where
  handler  : BitVec 64 := 0#64
  flags    : BitVec 64 := 0#64
  restorer : BitVec 64 := 0#64
  mask     : BitVec 64 := 0#64
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Per-thread alternate signal stack configuration (`current->sas_ss_sp`, `current->sas_ss_size`,
    `current->sas_ss_flags` in `include/linux/sched.h`, `include/linux/sched/signal.h:571-615`, and
    `kernel/signal.c:4458`): `sp` (`0` when disabled), `size` (`0` when disabled, reporting
    `SS_DISABLE = 2`), and the raw stored `ssFlags` word (`sas_ss_flags`). -/
@[ext]
structure SigAltStack where
  sp      : BitVec 64 := 0#64
  size    : BitVec 64 := 0#64
  ssFlags : BitVec 32 := 0#32
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Per-process Linux soft resource limits (`struct rlimit.rlim_cur`,
    `include/asm-generic/resource.h` `INIT_RLIMITS`).
    `none` denotes `RLIM_INFINITY` (the Linux boot-time default for `RLIMIT_AS`, `RLIMIT_DATA`,
    and `RLIMIT_FSIZE`); `some n` denotes a finite soft ceiling of `n` bytes. -/
structure ResourceLimits where
  /-- `RLIMIT_AS` (`9`): maximum total virtual address space in bytes (`mm/mmap.c:1351`
      `may_expand_vm` checks `mm->total_vm + npages > rlimit(RLIMIT_AS) >> PAGE_SHIFT`).
      `none` = `RLIM_INFINITY`. -/
  rlimAs    : Option Nat := none
  /-- `RLIMIT_DATA` (`2`): maximum private writable non-stack data space in bytes
      (`mm/mmap.c:151` `check_data_rlimit` in `brk` and `mm/mmap.c:1355` `may_expand_vm`).
      `none` = `RLIM_INFINITY`.
      - `[INTENTIONAL_SCOPE]`: Models soft limits with `rlim_cur = rlim_max`; Linux's
        Valgrind-specific `may_expand_vm` exception (`rlim_cur == 0 && rlim_max > 0`) is not
        modeled (when `rlimData = some 0`, `may_expand_vm` rejects positive data growth). -/
  rlimData  : Option Nat := none
  /-- `RLIMIT_FSIZE` (`1`): maximum regular-file size in bytes (`fs/read_write.c:1714`
      `generic_write_check_limits`). `none` = `RLIM_INFINITY`. -/
  rlimFsize : Option Nat := none
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Linux user-space process OS state carried alongside ISA CPU state for Linux syscalls and
    process specifications (`brkStart`, `brk`, `fs`, `trace`, `sigActions`,
    `sigAltStack`, `sigMask`, `sigPending`, `physMemAvail`, `rlimits`, `totalVm`, `dataVm`,
    `dataSegBytes`). -/
@[ext]
structure LinuxOsState where
  /-- Initial program break (`mm->start_brk`), fixed at load or snapshot time. -/
  brkStart     : BitVec 64 := 0#64
  /-- Current program break (`mm->brk`). -/
  brk          : BitVec 64 := 0#64
  /-- Cooperative local-disk file system and open file-descriptor table. -/
  fs           : FsState := {}
  /-- Byte-level observable execution trace. -/
  trace        : List TraceEvent := []
  /-- Per-signal recorded kernel `k_sigaction` table (`1..64`), initialized to `SIG_DFL`. -/
  sigActions   : BitVec 32 → SigAction := fun _ => {}
  /-- Per-thread alternate signal stack configuration. -/
  sigAltStack  : SigAltStack := {}
  /-- Per-thread blocked signal mask (`current->blocked`, bit `sig - 1` for `1 ≤ sig ≤ 64`). -/
  sigMask      : BitVec 64 := 0#64
  /-- Per-thread pending signal bitset (`bit sig - 1` for `1 ≤ sig ≤ 64`). -/
  sigPending   : BitVec 64 := 0#64
  /-- Remaining dynamic physical `Perm.rw` byte budget (`mm/mmap.c` `accountable_mapping`). -/
  physMemAvail : Nat := 0
  /-- Per-process soft resource limits (`RLIMIT_AS`, `RLIMIT_DATA`, `RLIMIT_FSIZE`). -/
  rlimits      : ResourceLimits := {}
  /-- Currently mapped virtual address space in bytes (`mm->total_vm << PAGE_SHIFT`), charged
      against `rlimits.rlimAs` by `may_expand_vm` (`mm/mmap.c:1351`). At `execve(2)` time,
      initialized to `PT_LOAD` segments plus the actually mapped initial stack VMA
      (`fs/exec.c:703-719`), not the full `RLIMIT_STACK` window. -/
  totalVm      : Nat := 0
  /-- Currently mapped private writable non-stack virtual bytes (`mm->data_vm << PAGE_SHIFT`),
      charged against `rlimits.rlimData` by `may_expand_vm` (`mm/mmap.c:1355`). -/
  dataVm       : Nat := 0
  /-- Initial writable data-segment byte span (`mm->end_data - mm->start_data`), charged
      against `rlimits.rlimData` by `check_data_rlimit` in `brk` (`mm/mmap.c:151`).
      - `[INTENTIONAL_SCOPE]`: Initialized to page-rounded writable `PT_LOAD` `p_memsz` (a
        conservative upper bound on Linux's unaligned `end_data - start_data`). -/
  dataSegBytes : Nat := 0
  /-- Per-byte `VM_STACK` (`VM_GROWSDOWN`) membership predicate for `mm->data_vm` accounting
      (`mm/vma.h:621` `vm_is_data` excludes `VM_STACK` pages from `RLIMIT_DATA` / `mm->data_vm`). -/
  isStackByte  : BitVec 64 → Bool := fun _ => false
  deriving Inhabited

namespace LinuxOsState

/-- Update the program break (`brk`). -/
def setBrk (os : LinuxOsState) (newBrk : BitVec 64) : LinuxOsState :=
  { os with brk := newBrk }

/-- Update the remaining dynamic physical `Perm.rw` byte budget (`physMemAvail`). -/
def setPhysMemAvail (os : LinuxOsState) (n : Nat) : LinuxOsState :=
  { os with physMemAvail := n }

/-- Update virtual-memory accounting counters (`totalVm`, `dataVm`). -/
def setVmAccounting (os : LinuxOsState) (totalVm dataVm : Nat) : LinuxOsState :=
  { os with totalVm := totalVm, dataVm := dataVm }

/-- Clear `isStackByte` across `[base, base + len)` when unmapping or replacing pages with
    non-stack mappings (`munmap`, `mmap(..., MAP_FIXED)`, `brk` shrink). -/
def clearStackRange (os : LinuxOsState) (base : BitVec 64) (len : Nat) : LinuxOsState :=
  { os with isStackByte := fun a =>
      if decide (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len) then false
      else os.isStackByte a }

/-- Transport `isStackByte` across an `mremap` from `[oldBase, oldBase + oldSize)` to
    `[newBase, newBase + newSize)`, tagging newly grown bytes with `isStackGrow`. -/
def remapStackRange (os : LinuxOsState) (oldBase : BitVec 64) (oldSize : Nat)
    (newBase : BitVec 64) (newSize : Nat) (isStackGrow : Bool) : LinuxOsState :=
  { os with isStackByte := fun a =>
      if decide (newBase.toNat ≤ a.toNat ∧ a.toNat < newBase.toNat + newSize) then
        let off := a.toNat - newBase.toNat
        if off < oldSize then os.isStackByte (oldBase + BitVec.ofNat 64 off)
        else isStackGrow
      else if decide (oldBase.toNat ≤ a.toNat ∧ a.toNat < oldBase.toNat + oldSize) then
        false
      else
        os.isStackByte a }

/-- True when expanding virtual memory by `addBytes` exceeds `rlimits.rlimAs`
    (`mm/mmap.c:1351`: `mm->total_vm + npages > rlimit(RLIMIT_AS) >> PAGE_SHIFT` with 4 KiB
    pages). Always `false` when `rlimAs = none` (`RLIM_INFINITY`). -/
def rlimitAsExceeded (os : LinuxOsState) (addBytes : Nat) : Bool :=
  match os.rlimits.rlimAs with
  | none => false
  | some lim => decide (os.totalVm + addBytes > (lim / 4096) * 4096)

/-- True when expanding private writable non-stack data memory by `addBytes` exceeds
    `rlimits.rlimData` (`mm/mmap.c:1355`: `mm->data_vm + npages > rlimit(RLIMIT_DATA) >> PAGE_SHIFT`
    with 4 KiB pages). Always `false` when `rlimData = none` (`RLIM_INFINITY`). -/
def rlimitDataExceeded (os : LinuxOsState) (addBytes : Nat) : Bool :=
  match os.rlimits.rlimData with
  | none => false
  | some lim => decide (os.dataVm + addBytes > (lim / 4096) * 4096)

/-- True when setting the program break to `newBrk` (`newBrk ≥ os.brkStart`) exceeds
    `rlimits.rlimData` (`include/linux/mm.h:4221` `check_data_rlimit`, called from
    `mm/mmap.c:151` `SYSCALL_DEFINE1(brk)`). Always `false` when `rlimData = none`. -/
def checkBrkDataRlimit (os : LinuxOsState) (newBrk : BitVec 64) : Bool :=
  match os.rlimits.rlimData with
  | none => false
  | some lim => decide ((newBrk.toNat - os.brkStart.toNat) + os.dataSegBytes > lim)

/-- Update the local file system and file-descriptor state (`fs`). -/
def setFs (os : LinuxOsState) (newFs : FsState) : LinuxOsState :=
  { os with fs := newFs }

/-- Read the recorded kernel signal disposition for signal `sig`. -/
def getSigAction (os : LinuxOsState) (sig : BitVec 32) : SigAction :=
  os.sigActions sig

/-- Update the recorded kernel signal disposition for signal `sig`. -/
def setSigAction (os : LinuxOsState) (sig : BitVec 32) (act : SigAction) : LinuxOsState :=
  { os with sigActions := fun k => if k == sig then act else os.sigActions k }

/-- Update the recorded alternate signal stack (`sigAltStack`). -/
def setSigAltStack (os : LinuxOsState) (sas : SigAltStack) : LinuxOsState :=
  { os with sigAltStack := sas }

/-- Update the blocked signal mask (`sigMask`). -/
def setSigMask (os : LinuxOsState) (mask : BitVec 64) : LinuxOsState :=
  { os with sigMask := mask }

/-- Update the pending signal bitset (`sigPending`). -/
def setSigPending (os : LinuxOsState) (pending : BitVec 64) : LinuxOsState :=
  { os with sigPending := pending }

/-- Append byte-level events to the observable execution trace (`os.trace ++ evs`). -/
def appendTrace (os : LinuxOsState) (evs : List TraceEvent) : LinuxOsState :=
  { os with trace := os.trace ++ evs }

/-- Extract all bytes written to `stdout` (`fd = 1`) from `os.trace`, in order. -/
def stdoutBytes (os : LinuxOsState) : List (BitVec 8) :=
  os.trace.filterMap fun
    | .writeByte .stdout b => some b
    | _ => none

/-- Extract all bytes written to `stderr` (`fd = 2`) from `os.trace`, in order. -/
def stderrBytes (os : LinuxOsState) : List (BitVec 8) :=
  os.trace.filterMap fun
    | .writeByte .stderr b => some b
    | _ => none

end LinuxOsState

end AsmCore
