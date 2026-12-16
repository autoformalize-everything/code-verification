/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Common

/-!
# Linux VFS Read, Write, and Seek Syscalls (`AsmCore.Syscalls.Fs.ReadWrite`)

Trusted Computing Base model of Linux `lseek`, `read`, `write`, and `pread64` over `FsState`
(`fs/read_write.c` in Linux 7.3).
-/

@[expose] public section

namespace AsmCore

/-- Current byte contents of regular file `path` in `fs` (`[]` if absent or a directory). -/
def FsState.fileBytes (fs : FsState) (path : String) : List (BitVec 8) :=
  match fs.files path with
  | some (.file bs) => bs
  | _ => []

/-- Effective starting byte offset for `write` on `desc` in `fs` (`(fs.fileBytes desc.path).length`
    when `O_APPEND` is set, otherwise `desc.offset`; `fs/read_write.c:1735` `generic_write_checks`). -/
def FsState.writePos (fs : FsState) (desc : FdEntry) : Nat :=
  if desc.append then (fs.fileBytes desc.path).length else desc.offset

/-- Overwrite or extend `old` starting at byte offset `pos` with `src`, zero-padding any gap
    (`fs/read_write.c:588` `vfs_write`). -/
def writeFileBytes (old : List (BitVec 8)) (pos : Nat) (src : List (BitVec 8)) : List (BitVec 8) :=
  let pre := if pos ≤ old.length then old.take pos else old ++ List.replicate (pos - old.length) 0#8
  pre ++ src ++ old.drop (pos + src.length)

/-- Conservative cross-filesystem regular-file offset/size bound (`0xffffffff = 4,294,967,295`
    bytes, `4 GiB - 1`): lies at or below `s_maxbytes` across `tmpfs` (`MAX_LFS_FILESIZE = 2 ^ 63 - 1`),
    1 KiB/2 KiB/4 KiB-block and non-extent `ext4` (`≥ ~2 TiB`, `fs/ext4/super.c` `ext4_max_size`),
    and `vfat` (`4 GiB - 1`). Failing closed at `newOff ≥ FS_SAFE_MAX_FILESIZE` on `lseek`
    (note `vfs_setpos` checks `offset > maxsize`, so failing closed at `≥` is sound) and
    `pos + count.toNat > FS_SAFE_MAX_FILESIZE` on `write` keeps the model sound across common
    host filesystems. -/
def FS_SAFE_MAX_FILESIZE : Nat := 0xffffffff

/-- Cooperative full-slice `read` (`fs/read_write.c:709` `ksys_read`) and `pread64`
    (`fs/read_write.c:756` `ksys_pread64`):
    - `[INTENTIONAL_SCOPE]`: Models complete reads clamped to `MAX_RW_COUNT = 0x7ffff000`
      (`count' := min count.toNat MAX_RW_COUNT`, `fs/read_write.c:568-569` `vfs_read`) on
      `.localFile` descriptors (with `rw_verify_area` returning `-EINVAL` when
      `pos + count.toNat > MAX_LFS_FILESIZE`, matching `fs/read_write.c:458-472, 565-567`),
      sequential `.stdio` `stdin` (`fd = 0`, `useExplicitPos = false`), and `read`
      (`!useExplicitPos`) on `.localDir` descriptors (`-EISDIR`, `fs/libfs.c:223`
      `generic_read_dir`, assuming `getdents`/`getdents64` is unmodeled so directory `f_pos`
      remains `0`); fails closed with `.Exception` when `chunk` faults after a writable prefix
      (`canWrite buf 1` && `!canWrite buf chunk.length`), or on `pread64` (`useExplicitPos = true`)
      on `.localDir`, closed `fd < 3`, or other non-file FDs.
    - `[OVERPINNED_BEHAVIOR]`: Checks `posR < 0` (`-EINVAL`) before `fd` on `pread64`
      (`fs/read_write.c:756-761`), checks `accMode.canRead` (`FMODE_READ`) and `access_ok`
      (`buf.toNat + count.toNat > abi.userVaLimit.toNat -> -EFAULT`) before `rw_verify_area`
      (`pos + count.toNat > MAX_LFS_FILESIZE -> -EINVAL`) and the `MAX_RW_COUNT` clamp, and checks
      user buffer writability only on the `chunk.length` bytes actually copied (`mm/filemap.c`
      `copy_page_to_iter`, so `chunk.length = 0` at EOF returns `0` without faulting). -/
def execReadCommon (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (useExplicitPos : Bool) : SyscallResult :=
  let rawFd := args.a0.truncate 32
  let buf   := args.a1
  let count := args.a2
  let posR  := args.a3
  let vaLim := abi.userVaLimit.toNat
  if useExplicitPos && posR.slt 0#64 then SyscallResult.retVal mem os (-EINVAL)
  else if rawFd.slt 0#32 then SyscallResult.retVal mem os (-EBADF)
  else
    let fd := rawFd.zeroExtend 64
    match os.fs.fds fd with
    | none =>
      if fd < 3#64 && !os.fs.isStdioClosed fd then SyscallResult.trap mem os "unmodeled stdio fd"
      else SyscallResult.retVal mem os (-EBADF)
    | some desc =>
      if !useExplicitPos && desc.kind == .localDir then
        if !desc.accMode.canRead then SyscallResult.retVal mem os (-EBADF)
        else if buf.toNat + count.toNat > vaLim then SyscallResult.retVal mem os EFAULT_RET
        else if decide (desc.offset + count.toNat > MAX_LFS_FILESIZE) then
          SyscallResult.retVal mem os (-EINVAL)
        else SyscallResult.retVal mem os (-EISDIR)
      else if !(desc.kind == .localFile || (!useExplicitPos && desc.kind == .stdio)) then
        SyscallResult.trap mem os "unmodeled non-file fd"
      else if !desc.accMode.canRead then SyscallResult.retVal mem os (-EBADF)
      else if decide (buf.toNat + count.toNat > vaLim) then
        SyscallResult.retVal mem os EFAULT_RET
      else if desc.kind == .stdio then
        let count' := min count.toNat MAX_RW_COUNT
        let pos := os.fs.stdinPos
        let avail := os.fs.stdin.drop pos
        if avail.isEmpty && count' > 0 then
          match os.fs.stdinQueue with
          | nextChunk :: rest =>
            let chunk := nextChunk.take count'
            if mem.canWrite buf chunk.length then
              let mem1 := mem.writeBytes buf chunk
              let newPos := pos + chunk.length
              let fs1 := { os.fs with stdin := os.fs.stdin ++ nextChunk, stdinQueue := rest, stdinPos := newPos }
              let fs2 := fs1.setFd fd (some { desc with offset := newPos })
              let os1 := (os.setFs fs2).appendTrace (TraceEvent.ofStdinBytes chunk)
              SyscallResult.retVal mem1 os1 (BitVec.ofNat 64 chunk.length)
            else if !mem.canWrite buf 1 then
              SyscallResult.retVal mem os EFAULT_RET
            else
              SyscallResult.trap mem os "unmodeled partial-fault short read"
          | [] =>
            if mem.canWrite buf 0 then
              SyscallResult.retVal mem os 0#64
            else
              SyscallResult.retVal mem os EFAULT_RET
        else
          let chunk := avail.take count'
          if mem.canWrite buf chunk.length then
            let mem1 := mem.writeBytes buf chunk
            let newPos := pos + chunk.length
            let fs1 := { os.fs with stdinPos := newPos }
            let os1 := (os.setFs (fs1.setFd fd (some { desc with offset := newPos }))).appendTrace
              (TraceEvent.ofStdinBytes chunk)
            SyscallResult.retVal mem1 os1 (BitVec.ofNat 64 chunk.length)
          else if !mem.canWrite buf 1 then
            SyscallResult.retVal mem os EFAULT_RET
          else
            SyscallResult.trap mem os "unmodeled partial-fault short read"
      else
        let pos := if useExplicitPos then posR.toNat else desc.offset
        if decide (pos + count.toNat > MAX_LFS_FILESIZE) then
          SyscallResult.retVal mem os (-EINVAL)
        else
          let count' := min count.toNat MAX_RW_COUNT
          let fileBytes := os.fs.fdBytes desc
          let chunk := (fileBytes.drop pos).take count'
          if mem.canWrite buf chunk.length then
            let mem1 := mem.writeBytes buf chunk
            let os1 := if useExplicitPos then os else os.setFs (os.fs.setFd fd (some { desc with offset := pos + chunk.length }))
            SyscallResult.retVal mem1 os1 (BitVec.ofNat 64 chunk.length)
          else if !mem.canWrite buf 1 then
            SyscallResult.retVal mem os EFAULT_RET
          else
            SyscallResult.trap mem os "unmodeled partial-fault short read"

/-- `read(fd, buf, count)` (`fs/read_write.c:709` `SYSCALL_DEFINE3(read)`). -/
def execRead (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  execReadCommon abi args mem os false

/-- Linux `RLIMIT_FSIZE` limit-exceeded outcome when writing at `pos ≥ rlim_fsize`
    (`fs/read_write.c:1726-1731` `generic_write_check_limits` + `kernel/signal.c` `sig_ignored`):
    - if `SIGXFSZ` (`25`) is unblocked and `SIG_IGN` (`1`), returns `-EFBIG`;
    - if `SIGXFSZ` (`25`) is unblocked and `SIG_DFL` (`0`), terminates with `.Signaled 25#7`;
    - otherwise (blocked `SIGXFSZ` — which Linux never ignores even under `SIG_IGN` — or a caught
      user handler), fails closed with `.Exception`. -/
def fsizeExceededResult (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let act := os.getSigAction 25#32
  let blocked := (os.sigMask &&& (1#64 <<< 24)) != 0#64
  if !blocked && act.handler == 1#64 then
    SyscallResult.retVal mem os (-EFBIG)
  else if !blocked && act.handler == 0#64 then
    SyscallResult.halt mem os (.Signaled 25#7)
  else
    SyscallResult.trap mem os "unmodeled blocked or caught SIGXFSZ"

/-- `write(fd, buf, count)` (`fs/read_write.c:733` `SYSCALL_DEFINE3(write)`):
    stream trace output for `fd ∈ {1, 2}`; file update otherwise.
    - `[INTENTIONAL_SCOPE]`: Models complete writes clamped to `MAX_RW_COUNT = 0x7ffff000`
      (`count' := min count.toNat MAX_RW_COUNT`, `fs/read_write.c:681-682` `vfs_write`) on
      `stdout`/`stderr` (`fd ∈ {1, 2}`) and open `.localFile` descriptors (returning `-EINVAL`
      when `count > 0` and `desc.offset + count.toNat > MAX_LFS_FILESIZE`, matching
      `fs/read_write.c:458-472` `rw_verify_area` on `file->f_pos`), and returns `-EBADF` on
      `.localDir` descriptors; fails closed with `.Exception` when `buf` faults after a readable
      prefix (`allPerm (·.r) buf 1` && `!allPerm (·.r) buf count'`), when a file write exceeds
      `FS_SAFE_MAX_FILESIZE` (`0xffffffff`) or `MAX_LFS_FILESIZE`, or on closed `fd = 0` or custom FDs.
    - `[OVERPINNED_BEHAVIOR]`: Checks `fd`, `accMode.canWrite` (`FMODE_WRITE`), `access_ok`
      (`buf.toNat + count.toNat > abi.userVaLimit.toNat -> -EFAULT`, including `count = 0`),
      `count == 0` (`0`), and `rw_verify_area` (`desc.offset + count.toNat > MAX_LFS_FILESIZE -> -EINVAL`)
      on the unclamped `count` before clamping to `MAX_RW_COUNT` and reading `buf`, returning `-EFAULT`
      only when the first byte is not readable (`!allPerm (·.r) buf 1`, matching `mm/filemap.c`
      `generic_perform_write`). -/
def execWrite (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let rawFd := args.a0.truncate 32
  let buf   := args.a1
  let count := args.a2
  let vaLim := abi.userVaLimit.toNat
  if rawFd.slt 0#32 then
    SyscallResult.retVal mem os (-EBADF)
  else
    let fd32 := rawFd.zeroExtend 64
    match os.fs.fds fd32 with
    | none =>
      if fd32 < 3#64 && !os.fs.isStdioClosed fd32 then SyscallResult.trap mem os "unmodeled stdio fd"
      else SyscallResult.retVal mem os (-EBADF)
    | some desc =>
      if (fd32 == 1#64 || fd32 == 2#64) && desc.kind == .stdio then
        if !desc.accMode.canWrite then
          SyscallResult.retVal mem os (-EBADF)
        else if os.fs.isStdioClosed fd32 then
          SyscallResult.trap mem os "unmodeled redirected stdio fd"
        else if decide (buf.toNat + count.toNat > vaLim) then
          SyscallResult.retVal mem os EFAULT_RET
        else if count == 0#64 then
          SyscallResult.retVal mem os 0#64
        else
          let count' := min count.toNat MAX_RW_COUNT
          if mem.canRead buf count' then
            let events := TraceEvent.ofBytes (OutputStream.ofFd fd32) (mem.readBytes buf count')
            SyscallResult.retVal mem (os.appendTrace events) (BitVec.ofNat 64 count')
          else if !mem.allPerm (·.r) buf 1 then
            SyscallResult.retVal mem os EFAULT_RET
          else if !mem.allPerm (·.r) buf count' then
            SyscallResult.trap mem os "unmodeled partial-fault short write"
          else
            SyscallResult.trap mem os "write from lazy-free memory"
      else if desc.kind == .localDir then
        SyscallResult.retVal mem os (-EBADF)
      else if desc.kind != .localFile then
        SyscallResult.trap mem os "unmodeled non-file fd"
      else if !desc.accMode.canWrite then
        SyscallResult.retVal mem os (-EBADF)
      else if decide (buf.toNat + count.toNat > vaLim) then
        SyscallResult.retVal mem os EFAULT_RET
      else if desc.offset + count.toNat > MAX_LFS_FILESIZE then
        SyscallResult.retVal mem os (-EINVAL)
      else if count == 0#64 then
        SyscallResult.retVal mem os 0#64
      else
        let count' := min count.toNat MAX_RW_COUNT
        let oldBytes := os.fs.fileBytes desc.path
        let pos := os.fs.writePos desc
        let fsizeChecked : Except SyscallResult Nat :=
          match os.rlimits.rlimFsize with
          | none => .ok count'
          | some lim =>
            if decide (pos ≥ lim) then
              .error (fsizeExceededResult mem os)
            else
              .ok (min count' (lim - pos))
        match fsizeChecked with
        | .error res => res
        | .ok count'' =>
          if pos + count'' > MAX_LFS_FILESIZE then
            SyscallResult.trap mem os "append write exceeds MAX_LFS_FILESIZE"
          else if decide (pos + count'' > FS_SAFE_MAX_FILESIZE) then
            SyscallResult.trap mem os "unmodeled file write past FS_SAFE_MAX_FILESIZE"
          else if mem.canRead buf count'' then
            let data := mem.readBytes buf count''
            let newBytes := writeFileBytes oldBytes pos data
            let fs' := (os.fs.setFile desc.path (some (.file newBytes))).setFd fd32
              (some { desc with offset := pos + count'' })
            let events := TraceEvent.ofBytes (OutputStream.fd fd32) data
            SyscallResult.retVal mem ((os.setFs fs').appendTrace events) (BitVec.ofNat 64 count'')
          else if !mem.allPerm (·.r) buf 1 then
            SyscallResult.retVal mem os EFAULT_RET
          else if !mem.allPerm (·.r) buf count'' then
            SyscallResult.trap mem os "unmodeled partial-fault short write"
          else
            SyscallResult.trap mem os "write from lazy-free memory"

/-- `lseek(fd, offset, whence)` (`fs/read_write.c:412` `SYSCALL_DEFINE3(lseek)` ->
    `ksys_lseek` -> `generic_file_llseek_size` / `fs/libfs.c` `dcache_dir_lseek` &
    `offset_dir_llseek`, `include/uapi/linux/fs.h:52-57`
    `SEEK_SET = 0`, `SEEK_CUR = 1`, `SEEK_END = 2`, `SEEK_DATA = 3`, `SEEK_HOLE = 4`):
    - `[INTENTIONAL_SCOPE]`: Models `SEEK_SET`/`SEEK_CUR`/`SEEK_END` below `FS_SAFE_MAX_FILESIZE`
      (`0xffffffff`) and past-EOF `SEEK_DATA`/`SEEK_HOLE` (`offS ≥ fileLen` -> `-ENXIO`, matching
      `fs/read_write.c:122-138`, `mm/shmem.c:3606`, and `fs/ext4/file.c`) on `.localFile` and
      `.regFile` `.stdio` descriptors, `-ESPIPE` on `.pipe`/`.tty` `.stdio` descriptors, and the
      filesystem-independent 64-bit `SEEK_SET`/`SEEK_CUR` intersection on `.localDir` descriptors
      (`0 ≤ newOff < 2 ^ 63`, matching Linux `ext4`/`tmpfs` 64-bit directory `lseek`; `-EINVAL` on
      negative/overflow result or unknown `whence ∉ 0..4`);
      fails closed with `.Exception` on `newOff ≥ FS_SAFE_MAX_FILESIZE` for regular files, negative
      or in-bounds `SEEK_DATA`/`SEEK_HOLE` (`offS < fileLen`), `SEEK_END`/`SEEK_DATA`/`SEEK_HOLE`
      on `.localDir` descriptors (which diverge across `ext4`/`tmpfs`/`procfs`/classic
      `dcache_dir_lseek`), unmodeled non-file descriptor kinds, and absent non-closed `fd < 3`. -/
def execLseek (_abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let rawFd  := args.a0.truncate 32
  let offS   := args.a1.toInt
  let whence := args.a2.truncate 32
  if rawFd.slt 0#32 then SyscallResult.retVal mem os (-EBADF)
  else
    let fd := rawFd.zeroExtend 64
    match os.fs.fds fd with
    | none =>
      if fd < 3#64 && !os.fs.isStdioClosed fd then SyscallResult.trap mem os "unmodeled stdio fd"
      else SyscallResult.retVal mem os (-EBADF)
    | some desc =>
      if desc.kind == .stdio then
        match os.fs.stdioKindOf fd desc with
        | .pipe | .tty => SyscallResult.retVal mem os (-ESPIPE)
        | .regFile =>
          let allBytes := os.fs.allStdin
          let fileLen : Int := allBytes.length
          let curOff : Nat := os.fs.stdinPos
          if whence == 3#32 || whence == 4#32 then
            if decide (offS ≥ fileLen) then SyscallResult.retVal mem os (-ENXIO)
            else SyscallResult.trap mem os "unmodeled SEEK_DATA/SEEK_HOLE in-bounds offset"
          else
            let baseOff? : Option Int :=
              if whence == 0#32 then some 0
              else if whence == 1#32 then some (Int.ofNat curOff)
              else if whence == 2#32 then some fileLen
              else none
            match baseOff? with
            | none => SyscallResult.retVal mem os (-EINVAL)
            | some base =>
              let newOff := base + offS
              if newOff < 0 || newOff ≥ 2 ^ 63 then SyscallResult.retVal mem os (-EINVAL)
              else if decide (newOff ≥ Int.ofNat FS_SAFE_MAX_FILESIZE) then
                SyscallResult.trap mem os "unmodeled lseek offset >= FS_SAFE_MAX_FILESIZE"
              else
                let n := newOff.toNat
                let fs1 := { os.fs with stdin := allBytes, stdinQueue := [], stdinPos := n }
                let fs' := fs1.setFd fd (some { desc with offset := n })
                SyscallResult.retVal mem (os.setFs fs') (BitVec.ofNat 64 n)
      else if desc.kind == .localDir then
        if whence == 0#32 || whence == 1#32 then
          let base : Int := if whence == 0#32 then 0 else Int.ofNat desc.offset
          let newOff := base + offS
          if newOff < 0 || newOff ≥ 2 ^ 63 then SyscallResult.retVal mem os (-EINVAL)
          else
            let n := newOff.toNat
            let fs' := os.fs.setFd fd (some { desc with offset := n })
            SyscallResult.retVal mem (os.setFs fs') (BitVec.ofNat 64 n)
        else if whence == 2#32 || whence == 3#32 || whence == 4#32 then
          SyscallResult.trap mem os "unmodeled SEEK_END/SEEK_DATA/SEEK_HOLE on directory fd"
        else
          SyscallResult.retVal mem os (-EINVAL)
      else if desc.kind != .localFile then SyscallResult.trap mem os "unmodeled non-file fd"
      else
        let fileLen : Int := match os.fs.files desc.path with | some (.file bs) => bs.length | _ => 0
        if whence == 3#32 || whence == 4#32 then
          if decide (offS ≥ fileLen) then
            SyscallResult.retVal mem os (-ENXIO)
          else
            SyscallResult.trap mem os "unmodeled SEEK_DATA/SEEK_HOLE in-bounds offset"
        else
          let baseOff? : Option Int :=
            if whence == 0#32 then some 0
            else if whence == 1#32 then some (Int.ofNat desc.offset)
            else if whence == 2#32 then some fileLen
            else none
          match baseOff? with
          | none => SyscallResult.retVal mem os (-EINVAL)
          | some base =>
            let newOff := base + offS
            if newOff < 0 || newOff ≥ 2 ^ 63 then SyscallResult.retVal mem os (-EINVAL)
            else if decide (newOff ≥ Int.ofNat FS_SAFE_MAX_FILESIZE) then
              SyscallResult.trap mem os "unmodeled lseek offset >= FS_SAFE_MAX_FILESIZE"
            else
              let n := newOff.toNat
              let fs' := os.fs.setFd fd (some { desc with offset := n })
              SyscallResult.retVal mem (os.setFs fs') (BitVec.ofNat 64 n)

/-- `pread64(fd, buf, count, pos)` (`fs/read_write.c:756` `SYSCALL_DEFINE4(pread64)`). -/
def execPread64 (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  execReadCommon abi args mem os true

end AsmCore
