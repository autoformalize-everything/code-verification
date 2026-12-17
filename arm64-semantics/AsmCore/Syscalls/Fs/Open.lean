/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Common

/-!
# Linux VFS Path Resolution, `openat`, & `close` Syscalls (`AsmCore.Syscalls.Fs.Open`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Linux `7.3` Upstream Sources**:
  - `fs/open.c:1430` (`SYSCALL_DEFINE4(openat, int, dfd, const char __user *, filename, int, flags, umode_t, mode)` -> `do_sys_open` -> `do_sys_openat2` -> `do_filp_open`)
  - `fs/open.c:1553` (`SYSCALL_DEFINE1(close, unsigned int, fd)` -> `close_fd`)
  - `fs/namei.c:2505` (`path_lookupat` / `link_path_walk` / `open_last_lookups`)
  - `include/uapi/asm-generic/fcntl.h:19` (`O_RDONLY .. O_CLOEXEC`, `AT_FDCWD = -100`)
  - `include/uapi/linux/limits.h:12-13` (`NAME_MAX = 255`, `PATH_MAX = 4096`)
  - `include/uapi/linux/stat.h:32` (`S_IRUSR | S_IWUSR = 0o600` owner read-write mode bits)
  - `fs/namei.c:4707` (`lookup_fast_for_open`: `O_CREAT` + trailing `'/'` on `LAST_NORM` -> `-EISDIR` before `NAME_MAX`)
  - `fs/libfs.c:71` (`simple_lookup`: component longer than `NAME_MAX` -> `-ENAMETOOLONG`)
  - `fs/open.c:1308` (`build_open_flags`: `O_TRUNC` only adds `MAY_WRITE`, so `O_RDONLY|O_TRUNC` truncates)
-/

@[expose] public section

namespace AsmCore

/-- Architecture-independent Linux `openat` constants (`include/uapi/asm-generic/fcntl.h`).
    Architecture-varying flags (`O_DIRECTORY`, `O_NOFOLLOW`, `O_LARGEFILE`) come from `SyscallAbi`. -/
def AT_FDCWD_W32   : BitVec 32 := 0xffffff9c#32
def O_CREAT_W32    : BitVec 32 := 0x00040#32
def O_EXCL_W32     : BitVec 32 := 0x00080#32
def O_NOCTTY_W32   : BitVec 32 := 0x00100#32
def O_TRUNC_W32    : BitVec 32 := 0x00200#32
def O_APPEND_W32   : BitVec 32 := 0x00400#32
def O_NONBLOCK_W32 : BitVec 32 := 0x00800#32
def O_CLOEXEC_W32  : BitVec 32 := 0x80000#32

/-- Mask of modeled `openat` flags for `abi` (combining generic flags with `abi.oDirectory`,
    `abi.oNofollow`, and `abi.oLargefile`). -/
def openatKnownMask (abi : SyscallAbi) : BitVec 32 :=
  0x3#32 ||| O_CREAT_W32 ||| O_EXCL_W32 ||| O_NOCTTY_W32 ||| O_TRUNC_W32 |||
  O_APPEND_W32 ||| O_NONBLOCK_W32 ||| abi.oDirectory.truncate 32 ||| abi.oNofollow.truncate 32 |||
  abi.oLargefile.truncate 32 ||| O_CLOEXEC_W32

/-- Outcome of reading or resolving a CWD-relative path against `FsState`. -/
inductive FsResolve (α : Type) where
  | ok (val : α)
  | errno (err : BitVec 64)
  | trap (msg : String)

/-- Read a NUL-terminated string of at most `fuel` bytes from user memory `m` starting at `ptr`
    (`fs/namei.c:137` `getname_flags`). Unmapped/unreadable bytes (`!(m.perm ptr).r`) return
    `-EFAULT` (`14`); readable `lazyFree` bytes fail closed (`.trap`) because `getname_flags`
    reads indeterminate old-or-zero bytes on Linux `7.3` rather than returning `-EFAULT`. -/
def readCStringAux (m : Memory) (ptr : BitVec 64) : Nat → List Char → FsResolve String
  | 0, _ => .errno ENAMETOOLONG
  | fuel + 1, acc =>
    if !(m.perm ptr).r then .errno 14#64
    else if !m.canRead ptr 1 then .trap "openat path in lazy-free memory"
    else
      let b := m.read8 ptr
      if b == 0#8 then .ok (String.ofList acc.reverse)
      else readCStringAux m (ptr + 1#64) fuel (Char.ofNat b.toNat :: acc)

def readCString (m : Memory) (ptr : BitVec 64) : FsResolve String :=
  readCStringAux m ptr PATH_MAX []

/-- True when `path` ends with `'/'`. -/
def hasTrailingSlash (path : String) : Bool :=
  path.toList.reverse.head? == some '/'

/-- True when `path` ends with `"/."`. -/
def endsWithSlashDot (path : String) : Bool :=
  match path.toList.reverse with
  | '.' :: '/' :: _ => true
  | _ => false

/-- True when `path` ends with `"/.."`. -/
def endsWithSlashDotDot (path : String) : Bool :=
  match path.toList.reverse with
  | '.' :: '.' :: '/' :: _ => true
  | _ => false

/-- True when `rawPath` syntactically designates a directory (`"."`, `".."`, trailing `'/'`,
    `"/."`, or `"/.."`). -/
def trailingDir (rawPath : String) : Bool :=
  rawPath == "." || rawPath == ".." || hasTrailingSlash rawPath ||
    endsWithSlashDot rawPath || endsWithSlashDotDot rawPath

/-- True when `rawPath` ends with `'/'` after a non-`"."`/non-`".."` final segment (`LAST_NORM` +
    `LOOKUP_DIRECTORY` in Linux `fs/namei.c`, e.g. `"dir/"`, `"reg/"`, `"newslash/"`). -/
def trailingNormSlash (rawPath : String) : Bool :=
  if !hasTrailingSlash rawPath then false
  else
    match ((splitSlash rawPath).filter (!·.isEmpty)).reverse with
    | last :: _ => last != "." && last != ".."
    | [] => false

/-- Collapse non-empty relative path segments with `"."` (no-op) and `".."` (parent), returning
    `none` if any `".."` segment would climb above the working-directory root `[]`. Matches
    `some (normalizePath rawPath)` whenever `".."` is absent. -/
def resolvePathSegments? (rawPath : String) : Option FsPath :=
  if !hasDotDot rawPath then some (normalizePath rawPath)
  else
    let rec go (cur : FsPath) : List String → Option FsPath
      | [] => some cur
      | seg :: rest =>
        if seg == "." then go cur rest
        else if seg == ".." then
          if cur.isEmpty then none
          else go cur.dropLast rest
        else go (cur ++ [seg]) rest
    go [] ((splitSlash rawPath).filter (!·.isEmpty))

/-- Validate and resolve a working-directory-relative pathname for `openat(dfd, rawPath, ...)`:
    - empty `rawPath` returns `-ENOENT` (`getname_flags` in `fs/namei.c`);
    - non-`AT_FDCWD` `dfd` traps fail-closed (`"unmodeled non-AT_FDCWD dirfd"`);
    - leading `'/'` traps fail-closed (`"unmodeled absolute path"`);
    - any `".."` segment that would climb above the working-directory root traps fail-closed
      (`"unmodeled '..' above cwd"`);
    - in-tree `".."` segments (e.g. `"sub/../x"`) collapse inside the working-directory tree and
      are walked left-to-right by `strictAncestorWalkErrno?`. -/
def resolveCwdPath (dfd : BitVec 32) (rawPath : String) : FsResolve FsPath :=
  if rawPath.isEmpty then .errno ENOENT
  else if dfd != AT_FDCWD_W32 then .trap "unmodeled non-AT_FDCWD dirfd"
  else if hasLeadingSlash rawPath then .trap "unmodeled absolute path"
  else
    match resolvePathSegments? rawPath with
    | some segs => .ok segs
    | none => .trap "unmodeled '..' above cwd"

/-- Walk the components of `rawPath` left-to-right from root/CWD `[]` (matching
    `link_path_walk` + `open_last_lookups` in `fs/namei.c`), supporting `"."`, `".."`, and
    leading `'/'`:
    - each strict ancestor component, in order, returns `some ENAMETOOLONG` if longer than
      `NAME_MAX` bytes, `some ENOTDIR` if it is a regular file, or `some ENOENT` if missing;
    - after all ancestors resolve to directories, the final component returns
      `some ENAMETOOLONG` if longer than `NAME_MAX` bytes;
    - otherwise returns `none`. -/
def ancestorWalkErrno? (fs : FsState) (rawPath : String) : Option (BitVec 64) :=
  let segs := (splitSlash rawPath).filter (!·.isEmpty)
  let rec walk (cur : FsPath) : List String → Option (BitVec 64)
    | [] => none
    | seg :: rest =>
      if seg.length > NAME_MAX then some ENAMETOOLONG
      else if seg == "." then walk cur rest
      else if seg == ".." then walk cur.dropLast rest
      else
        let cur' := cur ++ [seg]
        match fs.getEntry cur' with
        | some .dir      => walk cur' rest
        | some (.file _) => some ENOTDIR
        | none           => some ENOENT
  match walk [] segs.dropLast with
  | some err => some err
  | none => if segs.getLast?.any (·.length > NAME_MAX) then some ENAMETOOLONG else none

/-- Walk only the strict ancestor components (`segs.dropLast`) of relative `rawPath`
    left-to-right from `AT_FDCWD` (`link_path_walk` in `fs/namei.c:2360`, before
    `open_last_lookups`). -/
def strictAncestorWalkErrno? (fs : FsState) (rawPath : String) : Option (BitVec 64) :=
  ancestorWalkErrno?.walk fs [] ((splitSlash rawPath).filter (!·.isEmpty)).dropLast

/-- Owner read+write permission mask (`S_IRUSR | S_IWUSR = 0o600 = 0x180`,
    `include/uapi/linux/stat.h:32-33`) required on new regular-file creation in `FsState`
    (which models all regular files as owner-readable and owner-writable without per-file mode bits). -/
def O_CREAT_OWNER_RW_MASK : BitVec 32 := 0x180#32

/-- Outcome of `openat(dfd, rawPath, flags, mode)` against `fs : FsState`:
    - `opened fd fs' changedPath?`: allocates `fd` in `fs'`, optionally appending
      `TraceEvent.fileChanged path` when a file was newly created or truncated (`O_TRUNC`);
    - `errno err`: returns negative errno `-err`, leaving `fs` and `trace` unchanged;
    - `trap msg`: sets `status := .Exception msg` when inputs fall outside the modeled scope. -/
inductive OpenVerdict where
  | opened (fd : BitVec 64) (fs' : FsState) (changedPath? : Option String)
  | errno  (err : BitVec 64)
  | trap   (msg : String)
  deriving Inhabited

/-- Validate `openat` `flags` before copying the user pathname (`fs/open.c:1402` `do_sys_openat2` ->
    `build_open_flags` before `getname_flags`):
    - returns `some (.trap "unmodeled openat flags")` on unknown flag bits or invalid access mode `3`;
    - returns `some (.errno EINVAL)` when both `O_CREAT` and `O_DIRECTORY` are set;
    - returns `none` when `flags` pass pre-`getname_flags` validation. -/
def checkOpenFlags (abi : SyscallAbi) (flags : BitVec 32) : Option OpenVerdict :=
  let oDir := abi.oDirectory.truncate 32
  if (flags &&& ~~~(openatKnownMask abi)) != 0#32 || (flags &&& 3#32) == 3#32 then
    some (.trap "unmodeled openat flags")
  else if (flags &&& O_CREAT_W32) != 0#32 && (flags &&& oDir) != 0#32 then
    some (.errno EINVAL)
  else
    none

/-- Pure working-directory `openat(dfd, rawPath, flags, mode)` decision tree over `fs : FsState`
    once `rawPath` has been read from user memory. Defaults `mode` to `0o666` (`0x1b6#32`);
    creating a missing regular file with `(mode &&& O_CREAT_OWNER_RW_MASK) != O_CREAT_OWNER_RW_MASK`
    fails closed (`.trap`) because `FsState` does not track per-inode permission bits. -/
def openatPure (abi : SyscallAbi) (fs : FsState) (dfd : BitVec 32) (rawPath : String)
    (flags : BitVec 32) (mode : BitVec 32 := 0o666#32) : OpenVerdict :=
  match checkOpenFlags abi flags with
  | some v => v
  | none =>
    if fs.hasClosedFreeStdioSlot then
      .trap "unmodeled openat with closed stdio fd slot"
    else
      let acc : FdAccessMode :=
        if (flags &&& 3#32) == 0#32 then .rdonly
        else if (flags &&& 3#32) == 1#32 then .wronly
        else .rdwr
      let hasCreat   := (flags &&& O_CREAT_W32) != 0#32
      let hasExcl    := (flags &&& O_EXCL_W32) != 0#32
      let hasTrunc   := (flags &&& O_TRUNC_W32) != 0#32
      let hasAppend  := (flags &&& O_APPEND_W32) != 0#32
      let hasDir     := (flags &&& abi.oDirectory.truncate 32) != 0#32
      let hasCloexec := (flags &&& O_CLOEXEC_W32) != 0#32
      match resolveCwdPath dfd rawPath with
      | .trap msg => .trap msg
      | .errno err =>
        match fs.allocFd with
        | none => .errno EMFILE
        | some _ => .errno err
      | .ok segs =>
        match fs.allocFd with
        | none => .errno EMFILE
        | some fd =>
          match strictAncestorWalkErrno? fs rawPath with
          | some err => .errno err
          | none =>
            let isTrailDir := trailingDir rawPath
            let isTrailNormSlash := trailingNormSlash rawPath
            if hasCreat && isTrailNormSlash then .errno EISDIR
            else if ((splitSlash rawPath).filter (!·.isEmpty)).getLast?.any (·.length > NAME_MAX) then
              .errno ENAMETOOLONG
            else
              let storedPath := if hasDotDot rawPath then segs.toPathString else rawPath
              match fs.getEntry segs with
              | some .dir =>
                if hasCreat && hasExcl && !isTrailNormSlash then .errno EEXIST
                else if acc != .rdonly || hasTrunc || hasCreat then .errno EISDIR
                else
                  let fs' := fs.setFd fd
                    (some { path := storedPath, accMode := .rdonly, append := hasAppend,
                            cloexec := hasCloexec, offset := 0, kind := .localDir })
                  .opened fd fs' none
              | some (.file oldBytes) =>
                if isTrailDir || hasDir then .errno ENOTDIR
                else if hasCreat && hasExcl then .errno EEXIST
                else
                  let bs' := if hasTrunc then [] else oldBytes
                  let fs' := (fs.setEntry segs (some (.file bs'))).setFd fd
                    (some { path := storedPath, accMode := acc, append := hasAppend, cloexec := hasCloexec, offset := 0 })
                  .opened fd fs' (if hasTrunc then some segs.toPathString else none)
              | none =>
                if !hasCreat then .errno ENOENT
                else if (mode &&& O_CREAT_OWNER_RW_MASK) != O_CREAT_OWNER_RW_MASK then
                  .trap "unmodeled non-owner-rw O_CREAT mode"
                else
                  let fs' := (fs.setEntry segs (some (.file []))).setFd fd
                    (some { path := storedPath, accMode := acc, append := hasAppend, cloexec := hasCloexec, offset := 0 })
                  .opened fd fs' (some segs.toPathString)

/-- Apply an `OpenVerdict` to `(mem, os)` yielding a `SyscallResult`. -/
def applyOpenVerdict (mem : Memory) (os : LinuxOsState) : OpenVerdict → SyscallResult
  | .opened fd fs' none     => SyscallResult.retVal mem (os.setFs fs') fd
  | .opened fd fs' (some p) => SyscallResult.retVal mem ((os.setFs fs').appendTrace [.fileChanged p]) fd
  | .errno err              => SyscallResult.retVal mem os (-err)
  | .trap msg               => SyscallResult.trap mem os msg

/-- `openat(dfd, filename, flags, mode)` (`fs/open.c:1430` `SYSCALL_DEFINE4(openat)` ->
    `do_sys_openat2` -> `do_filp_open`) over the working-directory tree:
    - `[INTENTIONAL_SCOPE]`: requires `dfd = AT_FDCWD`, relative paths without leading `'/'` or
      `".."` climbing above CWD (in-tree `".."` segments such as `"sub/../x"` are supported and
      walked via `strictAncestorWalkErrno?`), no closed free stdio descriptor slot (`0..2`), and
      owner read-write `mode` (`(mode &&& 0o600) == 0o600`) when creating a missing regular file
      (failing closed with `.Exception` outside scope);
    - walks strict ancestors via `strictAncestorWalkErrno?`, rejects `O_CREAT` + trailing `'/'` on
      a non-`"."` final segment with `-EISDIR` before checking `NAME_MAX` on the final segment
      (`fs/namei.c:4707` `lookup_fast_for_open`), and returns `-ENAMETOOLONG` when the final
      component exceeds `NAME_MAX`;
    - rejects directory write/create/trunc opens with `-EEXIST`/`-EISDIR` and opens directories
      with `O_RDONLY` (`!O_CREAT`, `!O_TRUNC`) as `.localDir` descriptors;
    - records `O_CLOEXEC` in `FdEntry.cloexec`, and emits canonical `TraceEvent.fileChanged` on
      file creation or `O_TRUNC` truncation (any access mode, including `O_RDONLY|O_TRUNC`,
      `fs/open.c:1308`);
    - `[OVERPINNED_BEHAVIOR]`: validates `flags` (`checkOpenFlags` / `build_open_flags`) first, then
      checks `os.fs.allocFd` (`FD_ADD` -> `__FD_PREPARE_INIT` -> `get_unused_fd_flags`,
      `include/linux/file.h:195`) before surfacing `getname_flags` / `do_file_open` `IS_ERR(name)`
      errnos (`-EFAULT`, `-ENAMETOOLONG`, empty-path `-ENOENT`) or walking path components
      (`fs/open.c:1416-1417`, `fs/namei.c:5025`). -/
def execOpenat (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let dfd   := args.a0.truncate 32
  let fname := args.a1
  let flags := args.a2.truncate 32
  let mode  := args.a3.truncate 32
  match checkOpenFlags abi flags with
  | some v => applyOpenVerdict mem os v
  | none =>
    if os.fs.hasClosedFreeStdioSlot then
      SyscallResult.trap mem os "unmodeled openat with closed stdio fd slot"
    else
      match readCString mem fname with
      | .trap msg => SyscallResult.trap mem os msg
      | .errno err =>
        match os.fs.allocFd with
        | none => SyscallResult.retVal mem os (-EMFILE)
        | some _ => SyscallResult.retVal mem os (-err)
      | .ok rawPath => applyOpenVerdict mem os (openatPure abi os.fs dfd rawPath flags mode)

/-- `close(fd)` (`fs/open.c:1553` `SYSCALL_DEFINE1(close)` -> `close_fd`):
    Closes open `.localFile`, `.localDir`, and `.stdio` descriptors (marking closed `fd < 3` in
    `FsState.stdioClosed` and preserving shared `stdinPos`), returning `-EBADF` on already-closed fds. -/
def execClose (_abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let rawFd := args.a0.truncate 32
  if rawFd.slt 0#32 then SyscallResult.retVal mem os (-EBADF)
  else
    let fd := rawFd.zeroExtend 64
    match os.fs.fds fd with
    | none =>
      if fd < 3#64 && !os.fs.isStdioClosed fd then SyscallResult.trap mem os "unmodeled stdio fd"
      else SyscallResult.retVal mem os (-EBADF)
    | some desc =>
      if desc.kind == .stdio then
        let fs1 := (os.fs.setFd fd none).closeStdio fd
        SyscallResult.retVal mem (os.setFs fs1) 0#64
      else if desc.kind != .localFile && desc.kind != .localDir then
        SyscallResult.trap mem os "unmodeled non-file fd"
      else SyscallResult.retVal mem (os.setFs (os.fs.setFd fd none)) 0#64

end AsmCore
