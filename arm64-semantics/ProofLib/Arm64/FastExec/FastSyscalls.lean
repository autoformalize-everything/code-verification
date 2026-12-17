/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.FastExec.State
public import ProofLib.Arm64.FastExec.FastSyscallsSignal

/-!
# Fast Partial & Relocatable-`mmap` Linux AArch64 Syscall Evaluator (`ProofLib.Arm64.FastExec.FastSyscalls`)

- **Layer / Role**: AArch64 fast-execution syscall layer (`ProofLibFastExecArm64`, `Role::Proof`).
- **Purpose & Key Exports**:
  1. **Closure-free partial Linux AArch64 syscall evaluator (`fastExecSyscallPartial`)**:
     Soundly evaluates 25 modeled Linux AArch64 syscalls over `Arm64PartialFastState` using $O(1)$
     `FastMem` VMA layer operations, $O(1)$ `PartialMemTags` range stamps, and `FastFs` file-system
     operations across both static and relocatable `.relPtr` buffers (while failing closed when any
     static memory or VMA write overlaps `ps.guardedStatic`):
     - Virtual memory: demonic non-fixed relocatable `SYS_mmap` (`222`, via shadow allocation and
       pigeonhole non-OOM gap validation), `MAP_FIXED` `SYS_mmap` (static and relocatable),
       relocatable and static `SYS_munmap` (`215`), `SYS_brk` (`214`), `SYS_mprotect` (`226`),
       and `SYS_madvise` (`233`).
     - File-system and stream I/O: `SYS_read` (`63`), `SYS_write` (`64`), `SYS_writev` (`66`,
       preserving `.relPtr` tags on spilled `struct iovec` base pointers), `SYS_openat` (`56`),
       `SYS_close` (`57`), `SYS_lseek` (`62`), `SYS_fstat` (`80`), `SYS_ioctl` (`29`), and
       `SYS_fcntl` (`25`).
     - Signals and futex (delegated to `FastSyscallsSignal`): `SYS_tkill` (`130`), `SYS_tgkill`
       (`131`), `SYS_sigaltstack` (`132`), `SYS_rt_sigaction` (`134`), `SYS_rt_sigprocmask`
       (`135`), and `SYS_futex` (`98`).
     - Process identity and termination: `SYS_set_tid_address` (`96`), `SYS_getpid` (`172`),
       `SYS_gettid` (`178`), `SYS_exit` (`93`), and `SYS_exit_group` (`94`).
  2. **Zero-allocation constant-time `.varTime`-freedom checkers (`svcIsNoVarTime`,
     `svcStepIsNoVarTime`)**:
     Decidable classifiers on the syscall number and post-status proved to imply
     `(AsmCore.ctTrace? (Arm64.stepEffects prog s s')).isSome = true` on `SVC #0` transitions.
  3. **Universal demonic soundness theorem (`fastExecSyscallPartial_sound`)**:
     Proves `Arm64.StepReaches Arm64.Program.pureMem` with existential placement extension `∃ ρ'`
     and `s.mem.KeepsFrozen s'.mem`, covering every non-deterministic OS placement chosen by
     `Arm64.execMmapRel`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.FastExec

open ProofLib.Core.FastExec

/-! ## 1. Low-Level State, Tag, & Constant-Time Helpers -/

/-- Check whether the low 32 bits (bytes `0..3`) of a `RegTag` are guaranteed concrete. -/
@[expose] def regTagLow32Conc : RegTag → Bool
  | .conc => true
  | .bytes bs => bs.b0.isConc && bs.b1.isConc && bs.b2.isConc && bs.b3.isConc
  | .unknown => false
  | .relPtr _ _ => false
  | .negRelPtr _ _ => false

/-- Check whether `Arm64PartialFastState` has status `.Running`. -/
@[expose] def isRunningStatus : AsmCore.ExecStatus → Bool
  | .Running => true
  | _ => false

/-- Update `ps.fs` with a new `FastFs`. -/
@[expose, inline] def psWithFs (ps : Arm64PartialFastState) (newFs : FastFs) :
    Arm64PartialFastState :=
  { ps with fs := ps.fs.withFs newFs }

/-- Append trace events to `ps.fs.trace`. -/
@[expose, inline] def psAppendTrace (ps : Arm64PartialFastState) (evs : List AsmCore.TraceEvent) :
    Arm64PartialFastState :=
  { ps with fs := ps.fs.appendTrace evs }

/-- Update `ps.fs.brk`. -/
@[expose, inline] def psWithBrk (ps : Arm64PartialFastState) (newBrk : BitVec 64) :
    Arm64PartialFastState :=
  { ps with fs := ps.fs.withBrk newBrk }

/-- Update `ps.fs.physMemAvail`. -/
@[expose, inline] def psWithPhysMemAvail (ps : Arm64PartialFastState) (n : Nat) :
    Arm64PartialFastState :=
  { ps with fs := ps.fs.withPhysMemAvail n }

/-- Return a concrete 64-bit value in `X0` and advance `PC` by 4 bytes. -/
@[expose, inline] def retSyscallConc (ps : Arm64PartialFastState) (v : BitVec 64) :
    Arm64PartialFastState :=
  (ps.setReg64Conc .x0 v).advancePc

/-- Return a tagged 64-bit value in `X0` and advance `PC` by 4 bytes. -/
@[expose, inline] def retSyscallTag (ps : Arm64PartialFastState) (v : BitVec 64) (tag : RegTag) :
    Arm64PartialFastState :=
  (ps.setReg64 .x0 v tag).advancePc

/-- Update `ps.fs.mem` and `ps.memTags`, forcing the tag overlay spine. -/
@[expose, inline] def psWithMemTags (ps : Arm64PartialFastState) (fm : FastMem)
    (mt : PartialMemTags) : Arm64PartialFastState :=
  mt.force fun mt' => { ps with fs := ps.fs.withMem fm, memTags := mt' }

/-- Zero-allocation check that syscall number `nr` never emits `.varTime` in `Arm64.linuxSvcEffects`
    whenever the post-state remains `.Running`. -/
@[expose] def svcIsNoVarTime (nr : BitVec 64) : Bool :=
  nr == 57#64  || nr == 62#64  ||
  nr == 63#64  || nr == 64#64  || nr == 67#64  || nr == 80#64  ||
  nr == 96#64  || nr == 113#64 || nr == 123#64 || nr == 130#64 ||
  nr == 131#64 || nr == 172#64 || nr == 178#64 || nr == 214#64 ||
  nr == 215#64 || nr == 216#64 || nr == 222#64 || nr == 226#64 ||
  nr == 233#64 || nr == 278#64

/-- Zero-allocation check that `(nr, status')` guarantees `.varTime`-free `Arm64.linuxSvcEffects`
    across `.Running`, `.Exited`, and `.Signaled` post-states. -/
@[expose] def svcStepIsNoVarTime (nr : BitVec 64) : AsmCore.ExecStatus → Bool
  | .Running => svcIsNoVarTime nr
  | .Exited _ => nr == 93#64 || nr == 94#64
  | .Signaled _ => nr == 130#64 || nr == 131#64
  | _ => false

/-! ## 2. Partial C-String & `struct iovec` Readers -/

/-- Read a NUL-terminated C string from a static concrete address up to `fuel` bytes, returning
    `none` when encountering non-concrete tags, unmapped bytes while dynamic `mmap` regions are
    active, or addresses outside `USER_VA_LIMIT`. -/
@[expose] def readCStringStaticAux (ps : Arm64PartialFastState) (ptr : BitVec 64) :
    Nat → List Char → Option (AsmCore.FsResolve String)
  | 0, _ => some (.errno AsmCore.ENAMETOOLONG)
  | fuel + 1, acc =>
    if ptr.toNat < Arm64.USER_VA_LIMIT then
      if (ps.fs.mem.perm ptr).r then
        if (ps.memTags.get ptr).isConc then
          let b := ps.fs.mem.read8 ptr
          if b == 0#8 then some (.ok (String.ofList acc.reverse))
          else readCStringStaticAux ps (ptr + 1#64) fuel (Char.ofNat b.toNat :: acc)
        else none
      else if noActiveMmaps ps.mmaps then
        some (.errno 14#64)
      else none
    else none

/-- Read a NUL-terminated C string from active relocatable `mmap` region `r` starting at byte
    offset `off` up to `fuel` bytes, returning `none` if the scan leaves `r` or hits a non-`.conc`
    tag. -/
@[expose] def readCStringRelAux (ps : Arm64PartialFastState) (r : MmapRegion) (off : Nat) :
    Nat → List Char → Option (AsmCore.FsResolve String)
  | 0, _ => some (.errno AsmCore.ENAMETOOLONG)
  | fuel + 1, acc =>
    if off < r.len then
      let sa := r.shadowBase + BitVec.ofNat 64 off
      if (ps.fs.mem.perm sa).r then
        if (ps.memTags.get sa).isConc then
          let b := ps.fs.mem.read8 sa
          if b == 0#8 then some (.ok (String.ofList acc.reverse))
          else readCStringRelAux ps r (off + 1) fuel (Char.ofNat b.toNat :: acc)
        else none
      else
        some (.errno 14#64)
    else none

/-- Helper dispatching `readCStringPartial` on a looked-up relocatable `MmapRegion`. -/
@[expose] def readCStringRelOpt (ps : Arm64PartialFastState) (id : Nat) (off addr : BitVec 64) :
    Option MmapRegion → Option (AsmCore.FsResolve String)
  | none => none
  | some r =>
    if r.active && (addr == shadowBaseOfId id + off) then
      readCStringRelAux ps r off.toNat AsmCore.PATH_MAX []
    else none

/-- Read a NUL-terminated C string (up to `PATH_MAX` bytes) from either a static `.conc` pointer
    or an active `.relPtr` pointer. -/
@[expose] def readCStringPartial (ps : Arm64PartialFastState) (addr : BitVec 64) :
    RegTag → Option (AsmCore.FsResolve String)
  | .conc => readCStringStaticAux ps addr AsmCore.PATH_MAX []
  | .relPtr id off => readCStringRelOpt ps id off addr (lookupMmapRegion ps.mmaps id)
  | .negRelPtr _ _ => none
  | .unknown => none
  | .bytes _ => none

/-! ## 3. Closure-Free `openat` Decision Tree (`FastFs`) -/

/-- Closure-free counterpart of `AsmCore.OpenVerdict` backed by `FastFs`. -/
inductive FastOpenVerdict where
  | opened (fd : BitVec 64) (fs' : FastFs) (changedPath? : Option String)
  | errno  (err : BitVec 64)
  | trap   (msg : String)
  deriving Inhabited

/-- Pre-`getname_flags` `openat` flag validation matching `Arm64.checkOpenFlags`. -/
@[expose] def fastCheckOpenFlags (flags : BitVec 32) : Option FastOpenVerdict :=
  let oDir := Arm64.O_DIRECTORY_W32
  if (flags &&& ~~~Arm64.OPENAT_KNOWN_MASK) != 0#32 || (flags &&& 3#32) == 3#32 then
    some (.trap "unmodeled openat flags")
  else if (flags &&& AsmCore.O_CREAT_W32) != 0#32 && (flags &&& oDir) != 0#32 then
    some (.errno AsmCore.EINVAL)
  else
    none

/-- Helper for `fastOpenatPure` after reading an existing or missing `FsEntry` at `segs`. -/
@[expose] def fastOpenatEntry (ff : FastFs) (segs : AsmCore.FsPath) (fd : BitVec 64)
    (rawPath : String) (acc : AsmCore.FdAccessMode)
    (hasCreat hasExcl hasTrunc hasAppend hasDir hasCloexec isTrailDir isTrailNormSlash : Bool)
    (mode : BitVec 32) : Option AsmCore.FsEntry → FastOpenVerdict
  | some .dir =>
    if hasCreat && hasExcl && !isTrailNormSlash then .errno AsmCore.EEXIST
    else if acc != .rdonly || hasTrunc || hasCreat then .errno AsmCore.EISDIR
    else
      let storedPath := if AsmCore.hasDotDot rawPath then segs.toPathString else rawPath
      let ff' := ff.setFd fd
        (some { path := storedPath, accMode := .rdonly, append := hasAppend,
                cloexec := hasCloexec, offset := 0, kind := .localDir })
      .opened fd ff' none
  | some (.file oldBytes) =>
    if isTrailDir || hasDir then .errno AsmCore.ENOTDIR
    else if hasCreat && hasExcl then .errno AsmCore.EEXIST
    else
      let storedPath := if AsmCore.hasDotDot rawPath then segs.toPathString else rawPath
      let bs' := if hasTrunc then [] else oldBytes
      let ff' := (ff.setEntry segs (some (.file bs'))).setFd fd
        (some { path := storedPath, accMode := acc, append := hasAppend,
                cloexec := hasCloexec, offset := 0 })
      .opened fd ff' (if hasTrunc then some segs.toPathString else none)
  | none =>
    if !hasCreat then .errno AsmCore.ENOENT
    else if (mode &&& AsmCore.O_CREAT_OWNER_RW_MASK) != AsmCore.O_CREAT_OWNER_RW_MASK then
      .trap "unmodeled non-owner-rw O_CREAT mode"
    else
      let storedPath := if AsmCore.hasDotDot rawPath then segs.toPathString else rawPath
      let ff' := (ff.setEntry segs (some (.file []))).setFd fd
        (some { path := storedPath, accMode := acc, append := hasAppend,
                cloexec := hasCloexec, offset := 0 })
      .opened fd ff' (some segs.toPathString)

/-- Helper for `fastOpenatPure` after walking strict ancestors. -/
@[expose] def fastOpenatAfterWalk (ff : FastFs) (segs : AsmCore.FsPath) (fd : BitVec 64)
    (rawPath : String) (acc : AsmCore.FdAccessMode)
    (hasCreat hasExcl hasTrunc hasAppend hasDir hasCloexec : Bool)
    (mode : BitVec 32) : Option (BitVec 64) → FastOpenVerdict
  | some err => .errno err
  | none =>
    let isTrailDir := AsmCore.trailingDir rawPath
    let isTrailNormSlash := AsmCore.trailingNormSlash rawPath
    if hasCreat && isTrailNormSlash then .errno AsmCore.EISDIR
    else if ((AsmCore.splitSlash rawPath).filter (!·.isEmpty)).getLast?.any
        (·.length > AsmCore.NAME_MAX) then
      .errno AsmCore.ENAMETOOLONG
    else
      fastOpenatEntry ff segs fd rawPath acc hasCreat hasExcl hasTrunc hasAppend
        hasDir hasCloexec isTrailDir isTrailNormSlash mode (ff.getEntry segs)

/-- Helper for `fastOpenatPure` after `ff.allocFd` on a resolved path `segs`. -/
@[expose] def fastOpenatAllocOk (ff : FastFs) (segs : AsmCore.FsPath) (rawPath : String)
    (acc : AsmCore.FdAccessMode)
    (hasCreat hasExcl hasTrunc hasAppend hasDir hasCloexec : Bool)
    (mode : BitVec 32) : Option (BitVec 64) → FastOpenVerdict
  | none => .errno AsmCore.EMFILE
  | some fd =>
    fastOpenatAfterWalk ff segs fd rawPath acc hasCreat hasExcl hasTrunc hasAppend
      hasDir hasCloexec mode (ff.strictAncestorWalkErrno? rawPath)

/-- Helper for `fastOpenatPure` after `ff.allocFd` on a path-resolution errno. -/
@[expose] def fastOpenatAllocErr (err : BitVec 64) : Option (BitVec 64) → FastOpenVerdict
  | none => .errno AsmCore.EMFILE
  | some _ => .errno err

/-- Helper for `fastOpenatPure` dispatching on `resolveCwdPath`. -/
@[expose] def fastOpenatResolved (ff : FastFs) (rawPath : String) (acc : AsmCore.FdAccessMode)
    (hasCreat hasExcl hasTrunc hasAppend hasDir hasCloexec : Bool)
    (mode : BitVec 32) : AsmCore.FsResolve AsmCore.FsPath → FastOpenVerdict
  | .trap msg => .trap msg
  | .errno err => fastOpenatAllocErr err ff.allocFd
  | .ok segs =>
    fastOpenatAllocOk ff segs rawPath acc hasCreat hasExcl hasTrunc hasAppend
      hasDir hasCloexec mode ff.allocFd

/-- Closure-free `openat` decision tree over `FastFs`, matching `Arm64.openatPure`. -/
@[expose] def fastOpenatPure (ff : FastFs) (dfd : BitVec 32) (rawPath : String)
    (flags mode : BitVec 32) : FastOpenVerdict :=
  Option.casesOn (motive := fun _ => FastOpenVerdict)
    (fastCheckOpenFlags flags)
    (let acc : AsmCore.FdAccessMode :=
      if (flags &&& 3#32) == 0#32 then .rdonly
      else if (flags &&& 3#32) == 1#32 then .wronly
      else .rdwr
    let hasCreat   := (flags &&& AsmCore.O_CREAT_W32) != 0#32
    let hasExcl    := (flags &&& AsmCore.O_EXCL_W32) != 0#32
    let hasTrunc   := (flags &&& AsmCore.O_TRUNC_W32) != 0#32
    let hasAppend  := (flags &&& AsmCore.O_APPEND_W32) != 0#32
    let hasDir     := (flags &&& Arm64.O_DIRECTORY_W32) != 0#32
    let hasCloexec := (flags &&& AsmCore.O_CLOEXEC_W32) != 0#32
    fastOpenatResolved ff rawPath acc hasCreat hasExcl hasTrunc hasAppend
      hasDir hasCloexec mode (AsmCore.resolveCwdPath dfd rawPath))
    id

/-- Apply a `FastOpenVerdict` to `ps`, returning `none` on fail-closed traps. -/
@[expose] def fastApplyOpenVerdict (ps : Arm64PartialFastState) :
    FastOpenVerdict → Option Arm64PartialFastState
  | .opened fd ff' none => some (retSyscallConc (psWithFs ps ff') fd)
  | .opened fd ff' (some p) =>
    some (retSyscallConc (psAppendTrace (psWithFs ps ff') [.fileChanged p]) fd)
  | .errno err => some (retSyscallConc ps (-err))
  | .trap _ => none

/-! ## 4. Individual Partial Syscall Handlers -/

/-! ### 4.1 Virtual Memory Syscalls (`mmap`, `munmap`, `brk`, `mprotect`, `madvise`) -/

/-- Execute `MAP_FIXED` anonymous `mmap` on a static concrete address `addr` when `[addr, addr+size)`
    is either already fully mapped in `ps.fs.mem` (works even with active dynamic `mmap` regions)
    or `noActiveMmaps ps.mmaps = true` with gap adjustment. -/
@[expose] def fastExecMmapFixedStatic (ps : Arm64PartialFastState) (addr prot : BitVec 64)
    (size : Nat) : Option Arm64PartialFastState :=
  if addr.toNat % AsmCore.PAGE_SIZE != 0 || addr.toNat < AsmCore.MMAP_MIN_ADDR ||
      !decide (addr.toNat + size ≤ Arm64.USER_VA_LIMIT) then
    none
  else if !ps.fs.mem.fastAllNonFrozen addr size ||
      overlapsGuarded ps.guardedStatic addr size then
    none
  else
    let allMapped := ps.fs.mem.fastAllMapped addr size
    let noAct := noActiveMmaps ps.mmaps
    if !allMapped && !(noAct &&
        (decide (addr.toNat + size ≤ ps.staticHiStart) || decide (ps.staticLoEnd ≤ addr.toNat))) then
      none
    else
      let lo' :=
        if allMapped then ps.staticLoEnd
        else if addr.toNat + size ≤ ps.staticHiStart then max ps.staticLoEnd (addr.toNat + size)
        else ps.staticLoEnd
      let hi' :=
        if allMapped then ps.staticHiStart
        else if addr.toNat + size ≤ ps.staticHiStart then ps.staticHiStart
        else min ps.staticHiStart addr.toNat
      let reclaimed := ps.fs.mem.fastCountRw addr size
      if prot == AsmCore.MMAP_PROT_NONE then
        let fm1 := (ps.fs.mem.unmapNonFrozen addr size).mapZero addr size AsmCore.Perm.protNone true
        let mt1 := ps.memTags.clearRange addr size
        let phys' := if reclaimed == 0 then ps.fs.physMemAvail else ps.fs.physMemAvail + reclaimed
        let ps1 : Arm64PartialFastState :=
          mt1.force fun mt' =>
            { ps with
              fs := (ps.fs.withMem fm1).withPhysMemAvail phys'
              memTags := mt'
              staticLoEnd := lo'
              staticHiStart := hi' }
        some (retSyscallConc ps1 addr)
      else if !decide (size ≤ ps.fs.physMemAvail + reclaimed) then
        some (ps.setStatus .OutOfMemory)
      else
        let fm1 := (ps.fs.mem.unmapNonFrozen addr size).mapZero addr size AsmCore.Perm.rw true
        let mt1 := ps.memTags.clearRange addr size
        let ps1 : Arm64PartialFastState :=
          mt1.force fun mt' =>
            { ps with
              fs := (ps.fs.withMem fm1).withPhysMemAvail (ps.fs.physMemAvail + reclaimed - size)
              memTags := mt'
              staticLoEnd := lo'
              staticHiStart := hi' }
        some (retSyscallConc ps1 addr)

/-- Helper executing `MAP_FIXED` anonymous `mmap` on a page-aligned subrange of an active
    relocatable `MmapRegion`. -/
@[expose] def fastExecMmapFixedRelOpt (ps : Arm64PartialFastState) (id : Nat)
    (off addr prot : BitVec 64) (size : Nat) : Option MmapRegion → Option Arm64PartialFastState
  | none => none
  | some r =>
    if !r.active || off.toNat % AsmCore.PAGE_SIZE != 0 ||
        !decide (off.toNat + size ≤ r.len) || (addr != shadowBaseOfId id + off) then
      none
    else if !ps.fs.mem.fastAllNonFrozen addr size then
      none
    else
      let reclaimed := ps.fs.mem.fastCountRw addr size
      if prot == AsmCore.MMAP_PROT_NONE then
        let fm1 := (ps.fs.mem.unmapNonFrozen addr size).mapZero addr size AsmCore.Perm.protNone true
        let mt1 := ps.memTags.clearRange addr size
        let phys' := if reclaimed == 0 then ps.fs.physMemAvail else ps.fs.physMemAvail + reclaimed
        let ps1 := psWithPhysMemAvail (psWithMemTags ps fm1 mt1) phys'
        some (retSyscallTag ps1 addr (.relPtr id off))
      else if !decide (size ≤ ps.fs.physMemAvail + reclaimed) then
        some (ps.setStatus .OutOfMemory)
      else
        let fm1 := (ps.fs.mem.unmapNonFrozen addr size).mapZero addr size AsmCore.Perm.rw true
        let mt1 := ps.memTags.clearRange addr size
        let ps1 := psWithPhysMemAvail (psWithMemTags ps fm1 mt1)
          (ps.fs.physMemAvail + reclaimed - size)
        some (retSyscallTag ps1 addr (.relPtr id off))

/-- Dispatch `MAP_FIXED` anonymous `mmap` on `X0`'s tag (`.conc` or `.relPtr`). -/
@[expose] def fastExecMmapFixedTag (ps : Arm64PartialFastState) (addr prot : BitVec 64)
    (size : Nat) : RegTag → Option Arm64PartialFastState
  | .conc => fastExecMmapFixedStatic ps addr prot size
  | .relPtr id off => fastExecMmapFixedRelOpt ps id off addr prot size (lookupMmapRegion ps.mmaps id)
  | .negRelPtr _ _ => none
  | .unknown => none
  | .bytes _ => none

/-- Partial `SYS_mmap` (`222`) evaluator: handles `len = 0` (`-EINVAL`), static and relocatable
    `MAP_FIXED`, and demonic non-fixed anonymous `mmap` via $O(1)$ shadow region allocation and
    pigeonhole VA gap verification. -/
@[expose] def fastExecMmapPartial (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  if !((ps.getGprTag .x1).isConc && (ps.getGprTag .x2).isConc &&
       (ps.getGprTag .x3).isConc && (ps.getGprTag .x5).isConc) then
    none
  else
    let len   := (ps.fs.readReg64 .x1).toNat
    let prot  := ps.fs.readReg64 .x2
    let flags := ps.fs.readReg64 .x3
    let off   := ps.fs.readReg64 .x5
    if (prot != AsmCore.MMAP_PROT_RW && prot != AsmCore.MMAP_PROT_NONE) ||
        (flags != AsmCore.MMAP_FLAGS_PRIVATE_ANON &&
         flags != AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK &&
         flags != AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
        off != 0#64 then
      none
    else if len == 0 then
      some (retSyscallConc ps (-AsmCore.EINVAL))
    else if flags == AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED then
      let size := AsmCore.pageAlignUp len
      fastExecMmapFixedTag ps (ps.fs.readReg64 .x0) prot size (ps.getGprTag .x0)
    else
      let size := AsmCore.pageAlignUp len
      let gapOk := decide (
        AsmCore.pageAlignUp ps.staticLoEnd +
        activeMmapCount ps.mmaps * (size + (AsmCore.PAGE_SIZE - 1)) +
        activeMmapTotalLen ps.mmaps + size ≤ ps.staticHiStart)
      if !(decide (0 < size && size ≤ MAX_MMAP_LEN && ps.nextMmapId < MAX_MMAP_REGIONS) && gapOk) then
        none
      else if prot == AsmCore.MMAP_PROT_NONE then
        let id := ps.nextMmapId
        let sBase := shadowBaseOfId id
        let fm1 := ps.fs.mem.mapZero sBase size AsmCore.Perm.protNone true
        let mt1 := ps.memTags.clearRange sBase size
        let reg : MmapRegion :=
          { id := id, len := size, active := true, perm := AsmCore.Perm.protNone }
        let ps1 : Arm64PartialFastState :=
          mt1.force fun mt' =>
            { ps with
              fs := ps.fs.withMem fm1
              memTags := mt'
              mmaps := reg :: ps.mmaps
              nextMmapId := id + 1 }
        some (retSyscallTag ps1 sBase (.relPtr id 0#64))
      else if !decide (size ≤ ps.fs.physMemAvail) then
        some (ps.setStatus .OutOfMemory)
      else
        let id := ps.nextMmapId
        let sBase := shadowBaseOfId id
        let fm1 := ps.fs.mem.mapZero sBase size AsmCore.Perm.rw true
        let mt1 := ps.memTags.clearRange sBase size
        let reg : MmapRegion :=
          { id := id, len := size, active := true, perm := AsmCore.Perm.rw }
        let ps1 : Arm64PartialFastState :=
          mt1.force fun mt' =>
            { ps with
              fs := (ps.fs.withMem fm1).withPhysMemAvail (ps.fs.physMemAvail - size)
              memTags := mt'
              mmaps := reg :: ps.mmaps
              nextMmapId := id + 1 }
        some (retSyscallTag ps1 sBase (.relPtr id 0#64))

/-- Helper for full-region relocatable `SYS_munmap` on an active `MmapRegion`. -/
@[expose] def fastExecMunmapRelOpt (ps : Arm64PartialFastState) (id : Nat)
    (off addr : BitVec 64) (len : Nat) : Option MmapRegion → Option Arm64PartialFastState
  | none => none
  | some r =>
    if !r.active || (addr != shadowBaseOfId id + off) then
      none
    else if off.toNat % AsmCore.PAGE_SIZE != 0 || len == 0 then
      if off.toNat ≤ r.len then some (retSyscallConc ps (-AsmCore.EINVAL)) else none
    else
      let size := AsmCore.pageAlignUp len
      if off != 0#64 || size != r.len then
        none
      else if !ps.fs.mem.fastAllNonFrozen r.shadowBase r.len then
        none
      else
        let reclaimed := ps.fs.mem.fastCountRw r.shadowBase r.len
        let fm1 := ps.fs.mem.unmapNonFrozen r.shadowBase r.len
        let mt1 := ps.memTags.clearRange r.shadowBase r.len
        let ps1 : Arm64PartialFastState :=
          mt1.force fun mt' =>
            { ps with
              fs := (ps.fs.withMem fm1).withPhysMemAvail (ps.fs.physMemAvail + reclaimed)
              memTags := mt'
              mmaps := deactivateMmapRegion ps.mmaps id }
        some (retSyscallConc ps1 0#64)

/-- Dispatch `SYS_munmap` (`215`) on `X0`'s tag (`.conc` or `.relPtr`). -/
@[expose] def fastExecMunmapTag (ps : Arm64PartialFastState) (rawAddr : BitVec 64) (len : Nat) :
    RegTag → Option Arm64PartialFastState
  | .conc =>
    let addr := Arm64.untaggedAddr rawAddr
    let size := AsmCore.pageAlignUp len
    if addr.toNat % AsmCore.PAGE_SIZE != 0 || len == 0 ||
        !decide (addr.toNat + size ≤ Arm64.USER_VA_LIMIT) then
      some (retSyscallConc ps (-AsmCore.EINVAL))
    else if !(noActiveMmaps ps.mmaps || ps.fs.mem.fastAllMapped addr size) then
      none
    else if !ps.fs.mem.fastAllNonFrozen addr size ||
        overlapsGuarded ps.guardedStatic addr size then
      none
    else
      let reclaimed := ps.fs.mem.fastCountRw addr size
      let fm1 := ps.fs.mem.unmapNonFrozen addr size
      let mt1 := ps.memTags.clearRange addr size
      let ps1 := psWithPhysMemAvail (psWithMemTags ps fm1 mt1) (ps.fs.physMemAvail + reclaimed)
      some (retSyscallConc ps1 0#64)
  | .relPtr id off =>
    fastExecMunmapRelOpt ps id off rawAddr len (lookupMmapRegion ps.mmaps id)
  | .negRelPtr _ _ => none
  | .unknown => none
  | .bytes _ => none

/-- Partial `SYS_munmap` (`215`) evaluator supporting both static concrete ranges and full-region
    relocatable `.relPtr` unmapping in $O(1)$ VMA operations. -/
@[expose] def fastExecMunmapPartial (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  if (ps.getGprTag .x1).isConc then
    fastExecMunmapTag ps (ps.fs.readReg64 .x0) (ps.fs.readReg64 .x1).toNat (ps.getGprTag .x0)
  else none

/-- Partial `SYS_brk` (`214`) evaluator supporting query, same-page adjustment, shrink, and grow
    via $O(1)$ `FastMem.mapZero` / `unmapNonFrozen`. -/
@[expose] def fastExecBrkPartial (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  if !(ps.getGprTag .x0).isConc then
    none
  else
    let addr := ps.fs.readReg64 .x0
    if addr == 0#64 || addr.ult ps.fs.brkStart then
      some (retSyscallConc ps ps.fs.brk)
    else
      let oldPage := AsmCore.pageAlignUp ps.fs.brk.toNat
      let newPage := AsmCore.pageAlignUp addr.toNat
      if newPage == oldPage then
        if addr.toNat ≤ ps.staticLoEnd then
          some (retSyscallConc (psWithBrk ps addr) addr)
        else if noActiveMmaps ps.mmaps && decide (addr.toNat ≤ ps.staticHiStart) then
          let ps1 := { ps with fs := ps.fs.withBrk addr, staticLoEnd := max ps.staticLoEnd addr.toNat }
          some (retSyscallConc ps1 addr)
        else none
      else if newPage < oldPage then
        let shrinkBase := BitVec.ofNat 64 newPage
        let shrinkBytes := oldPage - newPage
        if !(noActiveMmaps ps.mmaps || ps.fs.mem.fastAllMapped shrinkBase shrinkBytes) then
          none
        else if ps.fs.mem.fastCanMap shrinkBase shrinkBytes then
          some (retSyscallConc ps ps.fs.brk)
        else if !ps.fs.mem.fastAllNonFrozen shrinkBase shrinkBytes ||
            overlapsGuarded ps.guardedStatic shrinkBase shrinkBytes then
          none
        else
          let reclaimed := ps.fs.mem.fastCountRw shrinkBase shrinkBytes
          let fm1 := ps.fs.mem.unmapNonFrozen shrinkBase shrinkBytes
          let mt1 := ps.memTags.clearRange shrinkBase shrinkBytes
          let ps1 := psWithPhysMemAvail (psWithBrk (psWithMemTags ps fm1 mt1) addr)
            (ps.fs.physMemAvail + reclaimed)
          some (retSyscallConc ps1 addr)
      else
        let growBytes := newPage - oldPage
        if !decide (newPage + AsmCore.BRK_GUARD_GAP ≤ Arm64.USER_VA_LIMIT) then
          some (retSyscallConc ps ps.fs.brk)
        else if !noActiveMmaps ps.mmaps then
          none
        else if !ps.fs.mem.fastCanMap (BitVec.ofNat 64 oldPage) (growBytes + AsmCore.BRK_GUARD_GAP) then
          some (retSyscallConc ps ps.fs.brk)
        else if !decide (growBytes ≤ ps.fs.physMemAvail) then
          some (ps.setStatus .OutOfMemory)
        else if !decide (newPage ≤ ps.staticHiStart) then
          none
        else
          let growBase := BitVec.ofNat 64 oldPage
          let fm1 := ps.fs.mem.mapZero growBase growBytes AsmCore.Perm.rw true
          let mt1 := ps.memTags.clearRange growBase growBytes
          let ps1 : Arm64PartialFastState :=
            mt1.force fun mt' =>
              { ps with
                fs := ((ps.fs.withMem fm1).withBrk addr).withPhysMemAvail
                  (ps.fs.physMemAvail - growBytes)
                memTags := mt'
                staticLoEnd := max ps.staticLoEnd newPage }
          some (retSyscallConc ps1 addr)

/-- Helper executing `SYS_mprotect` (`226`) on a static concrete range. -/
@[expose] def fastExecMprotectStatic (ps : Arm64PartialFastState) (rawAddr : BitVec 64)
    (len : Nat) (prot : BitVec 64) : Option Arm64PartialFastState :=
  let addr := Arm64.untaggedAddr rawAddr
  let size := AsmCore.pageAlignUp len
  if prot != AsmCore.MMAP_PROT_NONE && prot != AsmCore.MMAP_PROT_RW && prot != AsmCore.MMAP_PROT_RX then
    none
  else if addr.toNat % AsmCore.PAGE_SIZE != 0 then
    some (retSyscallConc ps (-AsmCore.EINVAL))
  else if len == 0 then
    some (retSyscallConc ps 0#64)
  else if !decide (len ≤ 2 ^ 64 - AsmCore.PAGE_SIZE) || !decide (addr.toNat + size < 2 ^ 64) then
    some (retSyscallConc ps (-AsmCore.ENOMEM))
  else if !decide (addr.toNat + size ≤ Arm64.USER_VA_LIMIT) then
    none
  else if !(noActiveMmaps ps.mmaps || ps.fs.mem.fastAllMapped addr size) then
    none
  else if prot == AsmCore.MMAP_PROT_RX then
    if ps.fs.mem.fastAllRx addr size then
      some (retSyscallConc ps 0#64)
    else if ps.fs.mem.fastCanMap addr size then
      some (retSyscallConc ps (-AsmCore.ENOMEM))
    else none
  else if !ps.fs.mem.fastAllNonFrozen addr size ||
      overlapsGuarded ps.guardedStatic addr size then
    none
  else if !ps.fs.mem.fastAllMapped addr size then
    if ps.fs.mem.fastCanMap addr size then
      some (retSyscallConc ps (-AsmCore.ENOMEM))
    else none
  else if prot == AsmCore.MMAP_PROT_NONE then
    let fm1 := ps.fs.mem.setPermNonFrozen addr size AsmCore.Perm.protNone
    some (retSyscallConc { ps with fs := ps.fs.withMem fm1 } 0#64)
  else
    let oldRw := ps.fs.mem.fastCountRw addr size
    let needed := size - oldRw
    if !decide (needed ≤ ps.fs.physMemAvail) then
      some (ps.setStatus .OutOfMemory)
    else
      let fm1 := ps.fs.mem.setPermNonFrozen addr size AsmCore.Perm.rw
      let ps1 := { ps with fs := (ps.fs.withMem fm1).withPhysMemAvail (ps.fs.physMemAvail - needed) }
      some (retSyscallConc ps1 0#64)

/-- Helper executing `SYS_mprotect` (`226`) on a page-aligned subrange of an active relocatable
    `MmapRegion`. -/
@[expose] def fastExecMprotectRelOpt (ps : Arm64PartialFastState) (id : Nat)
    (off addr : BitVec 64) (len : Nat) (prot : BitVec 64) :
    Option MmapRegion → Option Arm64PartialFastState
  | none => none
  | some r =>
    if prot != AsmCore.MMAP_PROT_NONE && prot != AsmCore.MMAP_PROT_RW && prot != AsmCore.MMAP_PROT_RX then
      none
    else if !r.active || (addr != shadowBaseOfId id + off) || !decide (off.toNat ≤ r.len) then
      none
    else if off.toNat % AsmCore.PAGE_SIZE != 0 then
      some (retSyscallConc ps (-AsmCore.EINVAL))
    else if len == 0 then
      some (retSyscallConc ps 0#64)
    else
      let size := AsmCore.pageAlignUp len
      if !decide (len ≤ 2 ^ 64 - AsmCore.PAGE_SIZE) || !decide (off.toNat + size ≤ r.len) then
        none
      else if prot == AsmCore.MMAP_PROT_RX then
        if ps.fs.mem.fastAllRx addr size then
          some (retSyscallConc ps 0#64)
        else none
      else if !ps.fs.mem.fastAllNonFrozen addr size then
        none
      else if prot == AsmCore.MMAP_PROT_NONE then
        let fm1 := ps.fs.mem.setPermNonFrozen addr size AsmCore.Perm.protNone
        some (retSyscallConc { ps with fs := ps.fs.withMem fm1 } 0#64)
      else
        let oldRw := ps.fs.mem.fastCountRw addr size
        let needed := size - oldRw
        if !decide (needed ≤ ps.fs.physMemAvail) then
          some (ps.setStatus .OutOfMemory)
        else
          let fm1 := ps.fs.mem.setPermNonFrozen addr size AsmCore.Perm.rw
          let ps1 := { ps with fs := (ps.fs.withMem fm1).withPhysMemAvail (ps.fs.physMemAvail - needed) }
          some (retSyscallConc ps1 0#64)

/-- Dispatch `SYS_mprotect` (`226`) on `X0`'s tag. -/
@[expose] def fastExecMprotectTag (ps : Arm64PartialFastState) (rawAddr : BitVec 64)
    (len : Nat) (prot : BitVec 64) : RegTag → Option Arm64PartialFastState
  | .conc => fastExecMprotectStatic ps rawAddr len prot
  | .relPtr id off => fastExecMprotectRelOpt ps id off rawAddr len prot (lookupMmapRegion ps.mmaps id)
  | .negRelPtr _ _ => none
  | .unknown => none
  | .bytes _ => none

/-- Partial `SYS_mprotect` (`226`) evaluator supporting static and relocatable ranges. -/
@[expose] def fastExecMprotectPartial (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  if (ps.getGprTag .x1).isConc && (ps.getGprTag .x2).isConc then
    fastExecMprotectTag ps (ps.fs.readReg64 .x0) (ps.fs.readReg64 .x1).toNat
      (ps.fs.readReg64 .x2) (ps.getGprTag .x0)
  else none

/-- Predicate for modeled `madvise` advice values that leave memory unchanged (no-op hints). -/
@[expose] def isMadvNoopHint (advice : BitVec 64) : Bool :=
  advice == AsmCore.MADV_NORMAL || advice == AsmCore.MADV_RANDOM ||
  advice == AsmCore.MADV_SEQUENTIAL || advice == AsmCore.MADV_WILLNEED ||
  advice == AsmCore.MADV_HUGEPAGE || advice == AsmCore.MADV_NOHUGEPAGE ||
  advice == AsmCore.MADV_DONTDUMP || advice == AsmCore.MADV_DODUMP ||
  advice == AsmCore.MADV_KEEPONFORK

/-- Predicate matching `madvise_behavior_valid` in `AsmCore.execMadvise`. -/
@[expose] def isMadvBehaviorValid (advice : BitVec 64) : Bool :=
  BitVec.ult advice 5#64 ||
  (!BitVec.ult advice 8#64 && BitVec.ult advice 26#64) ||
  (!BitVec.ult advice 100#64 && BitVec.ult advice 104#64)

/-- Helper executing `SYS_madvise` (`233`) on a static concrete range (returns `none` on
    `MADV_FREE` to preserve `NoLazyFree`). -/
@[expose] def fastExecMadviseStatic (ps : Arm64PartialFastState) (rawStart : BitVec 64)
    (len : Nat) (advice : BitVec 64) : Option Arm64PartialFastState :=
  let addr := Arm64.untaggedAddr rawStart
  let size := AsmCore.pageAlignUp len
  if !isMadvBehaviorValid advice then
    some (retSyscallConc ps (-AsmCore.EINVAL))
  else if advice != AsmCore.MADV_DONTNEED && advice != AsmCore.MADV_WIPEONFORK &&
      !isMadvNoopHint advice then
    none
  else if rawStart.toNat % AsmCore.PAGE_SIZE != 0 ||
      !decide (len ≤ 2 ^ 64 - AsmCore.PAGE_SIZE) || !decide (rawStart.toNat + size < 2 ^ 64) then
    some (retSyscallConc ps (-AsmCore.EINVAL))
  else if len == 0 then
    some (retSyscallConc ps 0#64)
  else if !decide (addr.toNat + size ≤ Arm64.USER_VA_LIMIT) then
    none
  else if !(noActiveMmaps ps.mmaps || ps.fs.mem.fastAllMapped addr size) then
    none
  else if !ps.fs.mem.fastAllNonFrozen addr size then
    none
  else if !ps.fs.mem.fastAllMapped addr size then
    if ps.fs.mem.fastCanMap addr size then
      some (retSyscallConc ps (-AsmCore.ENOMEM))
    else none
  else if advice == AsmCore.MADV_DONTNEED then
    if !ps.fs.mem.fastAllAnon addr size || overlapsGuarded ps.guardedStatic addr size then none
    else
      let fm1 := ps.fs.mem.zeroNonFrozen addr size
      let mt1 := ps.memTags.clearRange addr size
      some (retSyscallConc (psWithMemTags ps fm1 mt1) 0#64)
  else if advice == AsmCore.MADV_WIPEONFORK then
    if !ps.fs.mem.fastAllAnon addr size then
      some (retSyscallConc ps (-AsmCore.EINVAL))
    else
      some (retSyscallConc ps 0#64)
  else
    some (retSyscallConc ps 0#64)

/-- Helper executing `SYS_madvise` (`233`) on a page-aligned subrange of an active relocatable
    `MmapRegion`. -/
@[expose] def fastExecMadviseRelOpt (ps : Arm64PartialFastState) (id : Nat)
    (off addr : BitVec 64) (len : Nat) (advice : BitVec 64) :
    Option MmapRegion → Option Arm64PartialFastState
  | none => none
  | some r =>
    if !isMadvBehaviorValid advice then
      some (retSyscallConc ps (-AsmCore.EINVAL))
    else if advice != AsmCore.MADV_DONTNEED && advice != AsmCore.MADV_WIPEONFORK &&
        !isMadvNoopHint advice then
      none
    else if !r.active || (addr != shadowBaseOfId id + off) || !decide (off.toNat ≤ r.len) then
      none
    else if off.toNat % AsmCore.PAGE_SIZE != 0 || !decide (len ≤ 2 ^ 64 - AsmCore.PAGE_SIZE) then
      some (retSyscallConc ps (-AsmCore.EINVAL))
    else if len == 0 then
      some (retSyscallConc ps 0#64)
    else
      let size := AsmCore.pageAlignUp len
      if !decide (off.toNat + size ≤ r.len) then
        none
      else if !ps.fs.mem.fastAllNonFrozen addr size then
        none
      else if advice == AsmCore.MADV_DONTNEED then
        if !ps.fs.mem.fastAllAnon addr size then none
        else
          let fm1 := ps.fs.mem.zeroNonFrozen addr size
          let mt1 := ps.memTags.clearRange addr size
          some (retSyscallConc (psWithMemTags ps fm1 mt1) 0#64)
      else if advice == AsmCore.MADV_WIPEONFORK then
        if !ps.fs.mem.fastAllAnon addr size then
          some (retSyscallConc ps (-AsmCore.EINVAL))
        else
          some (retSyscallConc ps 0#64)
      else
        some (retSyscallConc ps 0#64)

/-- Dispatch `SYS_madvise` (`233`) on `X0`'s tag. -/
@[expose] def fastExecMadviseTag (ps : Arm64PartialFastState) (rawStart : BitVec 64)
    (len : Nat) (advice : BitVec 64) : RegTag → Option Arm64PartialFastState
  | .conc => fastExecMadviseStatic ps rawStart len advice
  | .relPtr id off => fastExecMadviseRelOpt ps id off rawStart len advice (lookupMmapRegion ps.mmaps id)
  | .negRelPtr _ _ => none
  | .unknown => none
  | .bytes _ => none

/-- Partial `SYS_madvise` (`233`) evaluator supporting `MADV_DONTNEED`, `MADV_WIPEONFORK`, and
    all behavioral no-op hints across static and relocatable ranges. -/
@[expose] def fastExecMadvisePartial (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  if (ps.getGprTag .x1).isConc && regTagLow32Conc (ps.getGprTag .x2) then
    let advice := (ps.fs.readReg32 .x2).signExtend 64
    fastExecMadviseTag ps (ps.fs.readReg64 .x0) (ps.fs.readReg64 .x1).toNat advice (ps.getGprTag .x0)
  else none

/-! ### 4.2 File-System & Stream I/O Syscalls (`read`, `write`, `writev`, `openat`, `close`, `lseek`, `fstat`, `ioctl`, `fcntl`) -/

/-- Helper checking whether `(bufAddr, bufTag)` is guaranteed within `USER_VA_LIMIT` for `count`
    bytes, or guaranteed to overflow `USER_VA_LIMIT` (returning `some false`). -/
@[expose] def checkBufAccessOk (ps : Arm64PartialFastState) (bufAddr : BitVec 64) (bufTag : RegTag)
    (count : Nat) : Option Bool :=
  Option.casesOn (motive := fun _ => Option Bool)
    (ps.resolvePtr bufAddr bufTag count)
    (if bufTag.isConc && decide (bufAddr.toNat + count > Arm64.USER_VA_LIMIT) then some false
     else none)
    (fun _ => some true)

/-- Helper executing `SYS_read` (`63`) on an open descriptor `desc`. -/
@[expose] def fastExecReadDesc (ps : Arm64PartialFastState) (fd bufAddr count : BitVec 64)
    (bufTag : RegTag) (desc : AsmCore.FdEntry) : Option Arm64PartialFastState :=
  if desc.kind == .localDir then
    if !desc.accMode.canRead then
      some (retSyscallConc ps (-AsmCore.EBADF))
    else
      Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
        (checkBufAccessOk ps bufAddr bufTag count.toNat) none fun ok =>
        if !ok then some (retSyscallConc ps AsmCore.EFAULT_RET)
        else if decide (desc.offset + count.toNat > AsmCore.MAX_LFS_FILESIZE) then
          some (retSyscallConc ps (-AsmCore.EINVAL))
        else some (retSyscallConc ps (-AsmCore.EISDIR))
  else if !(desc.kind == .localFile || desc.kind == .stdio) then
    none
  else if !desc.accMode.canRead then
    some (retSyscallConc ps (-AsmCore.EBADF))
  else
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (checkBufAccessOk ps bufAddr bufTag count.toNat) none fun ok =>
      if !ok then
        some (retSyscallConc ps AsmCore.EFAULT_RET)
      else if desc.kind == .stdio then
        let count' := min count.toNat AsmCore.MAX_RW_COUNT
        let pos := ps.fs.fs.stdinPos
        let avail := ps.fs.fs.stdin.drop pos
        if avail.isEmpty && count' > 0 then
          some (retSyscallConc ps 0#64)
        else
          let chunk := avail.take count'
          Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
            (ps.writeBytesConcrete? bufAddr bufTag chunk) none fun ps1 =>
            let newPos := pos + chunk.length
            let ff' := (ps1.fs.fs.setStdinPos newPos).setFd fd (some { desc with offset := newPos })
            some (retSyscallConc
              (psAppendTrace (psWithFs ps1 ff') (AsmCore.TraceEvent.ofStdinBytes chunk))
              (BitVec.ofNat 64 chunk.length))
      else if decide (desc.offset + count.toNat > AsmCore.MAX_LFS_FILESIZE) then
        some (retSyscallConc ps (-AsmCore.EINVAL))
      else
        let count' := min count.toNat AsmCore.MAX_RW_COUNT
        let fileBytes := ps.fs.fs.fdBytes desc
        let chunk := (fileBytes.drop desc.offset).take count'
        Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
          (ps.writeBytesConcrete? bufAddr bufTag chunk) none fun ps1 =>
          let ff' := ps1.fs.fs.setFd fd (some { desc with offset := desc.offset + chunk.length })
          some (retSyscallConc (psWithFs ps1 ff') (BitVec.ofNat 64 chunk.length))

/-- Helper dispatching `SYS_read` (`63`) on `ps.fs.fs.getFd fd`. -/
@[expose] def fastExecReadFdOpt (ps : Arm64PartialFastState) (fd bufAddr count : BitVec 64)
    (bufTag : RegTag) : Option AsmCore.FdEntry → Option Arm64PartialFastState
  | none => if fd < 3#64 then none else some (retSyscallConc ps (-AsmCore.EBADF))
  | some desc => fastExecReadDesc ps fd bufAddr count bufTag desc

/-- Partial `SYS_read` (`63`) evaluator supporting `stdin`, regular files, and both static and
    `.relPtr` destination buffers. -/
@[expose] def fastExecReadPartial (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  if !(regTagLow32Conc (ps.getGprTag .x0) && (ps.getGprTag .x2).isConc) then
    none
  else
    let rawFd := ps.fs.readReg32 .x0
    if rawFd.slt 0#32 then
      some (retSyscallConc ps (-AsmCore.EBADF))
    else
      let fd := rawFd.zeroExtend 64
      fastExecReadFdOpt ps fd (ps.fs.readReg64 .x1) (ps.fs.readReg64 .x2)
        (ps.getGprTag .x1) (ps.fs.fs.getFd fd)

/-- Helper executing `SYS_write` (`64`) on an open descriptor `desc`. -/
@[expose] def fastExecWriteDesc (ps : Arm64PartialFastState) (fd32 bufAddr count : BitVec 64)
    (bufTag : RegTag) (desc : AsmCore.FdEntry) : Option Arm64PartialFastState :=
  if (fd32 == 1#64 || fd32 == 2#64) && desc.kind == .stdio then
    if !desc.accMode.canWrite then
      some (retSyscallConc ps (-AsmCore.EBADF))
    else
      Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
        (checkBufAccessOk ps bufAddr bufTag count.toNat) none fun ok =>
        if !ok then
          some (retSyscallConc ps AsmCore.EFAULT_RET)
        else if count == 0#64 then
          some (retSyscallConc ps 0#64)
        else
          let count' := min count.toNat AsmCore.MAX_RW_COUNT
          Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
            (ps.readBytesConcrete? bufAddr bufTag count') none fun data =>
            let events := AsmCore.TraceEvent.ofBytes (AsmCore.OutputStream.ofFd fd32) data
            some (retSyscallConc (psAppendTrace ps events) (BitVec.ofNat 64 count'))
  else if desc.kind == .localDir then
    some (retSyscallConc ps (-AsmCore.EBADF))
  else if desc.kind != .localFile then
    none
  else if !desc.accMode.canWrite then
    some (retSyscallConc ps (-AsmCore.EBADF))
  else
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (checkBufAccessOk ps bufAddr bufTag count.toNat) none fun ok =>
      if !ok then
        some (retSyscallConc ps AsmCore.EFAULT_RET)
      else if decide (desc.offset + count.toNat > AsmCore.MAX_LFS_FILESIZE) then
        some (retSyscallConc ps (-AsmCore.EINVAL))
      else if count == 0#64 then
        some (retSyscallConc ps 0#64)
      else
        let count' := min count.toNat AsmCore.MAX_RW_COUNT
        let oldBytes := ps.fs.fs.fileBytes desc.path
        let pos := ps.fs.fs.writePos desc
        if decide (pos + count' > AsmCore.MAX_LFS_FILESIZE) ||
            decide (pos + count' > AsmCore.FS_SAFE_MAX_FILESIZE) then
          none
        else
          Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
            (ps.readBytesConcrete? bufAddr bufTag count') none fun data =>
            let newBytes := AsmCore.writeFileBytes oldBytes pos data
            let ff' := (ps.fs.fs.setFile desc.path (some (.file newBytes))).setFd fd32
              (some { desc with offset := pos + count' })
            let events := AsmCore.TraceEvent.ofBytes (AsmCore.OutputStream.fd fd32) data
            some (retSyscallConc (psAppendTrace (psWithFs ps ff') events) (BitVec.ofNat 64 count'))

/-- Helper dispatching `SYS_write` (`64`) on `ps.fs.fs.getFd fd32`. -/
@[expose] def fastExecWriteFdOpt (ps : Arm64PartialFastState) (fd32 bufAddr count : BitVec 64)
    (bufTag : RegTag) : Option AsmCore.FdEntry → Option Arm64PartialFastState
  | none => if fd32 < 3#64 then none else some (retSyscallConc ps (-AsmCore.EBADF))
  | some desc => fastExecWriteDesc ps fd32 bufAddr count bufTag desc

/-- Partial `SYS_write` (`64`) evaluator for explicit `(rawFd, bufAddr, bufTag, count)`. -/
@[expose] def fastExecWriteArgs (ps : Arm64PartialFastState) (rawFd : BitVec 32)
    (bufAddr : BitVec 64) (bufTag : RegTag) (count : BitVec 64) : Option Arm64PartialFastState :=
  if rawFd.slt 0#32 then
    some (retSyscallConc ps (-AsmCore.EBADF))
  else
    let fd32 := rawFd.zeroExtend 64
    fastExecWriteFdOpt ps fd32 bufAddr count bufTag (ps.fs.fs.getFd fd32)

/-- Partial `SYS_write` (`64`) evaluator supporting `stdout`, `stderr`, regular files, and both
    static and `.relPtr` source buffers. -/
@[expose] def fastExecWritePartial (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  if !(regTagLow32Conc (ps.getGprTag .x0) && (ps.getGprTag .x2).isConc) then
    none
  else
    fastExecWriteArgs ps (ps.fs.readReg32 .x0) (ps.fs.readReg64 .x1) (ps.getGprTag .x1)
      (ps.fs.readReg64 .x2)

/-- One parsed `struct iovec` entry carrying the preserved `RegTag` of `iov_base`. -/
structure TaggedIovec where
  base    : BitVec 64
  baseTag : RegTag
  len     : BitVec 64
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for TaggedIovec
end

/-- Read `n` 16-byte `struct iovec` entries starting at `(vecAddr, vecTag)`, preserving `.relPtr`
    tags on each `iov_base` pointer and requiring concrete non-negative `iov_len`. -/
@[expose] def readTaggedIovecsAux (ps : Arm64PartialFastState) (vecAddr : BitVec 64)
    (vecTag : RegTag) : Nat → Option (List TaggedIovec)
  | 0 => some []
  | n + 1 =>
    Option.casesOn (motive := fun _ => Option (List TaggedIovec))
      (ps.resolvePtr vecAddr vecTag 8) none fun raBase =>
    Option.casesOn (motive := fun _ => Option (List TaggedIovec))
      (ps.readMemPartial8 raBase) none fun bPair =>
    Option.casesOn (motive := fun _ => Option (List TaggedIovec))
      (ps.resolveAddr vecAddr vecTag 8#64 8) none fun raLen =>
    Option.casesOn (motive := fun _ => Option (List TaggedIovec))
      (ps.readMemPartial8 raLen) none fun lPair =>
      if !lPair.2.isConc || lPair.1.slt 0#64 then none
      else
        Option.casesOn (motive := fun _ => Option (List TaggedIovec))
          (readTaggedIovecsAux ps (vecAddr + 16#64) (vecTag.addOff 16#64) n) none fun rest =>
          some ({ base := bPair.1, baseTag := bPair.2, len := lPair.1 } :: rest)

/-- Sum of `iov_len.toNat` across parsed `TaggedIovec` segments. -/
@[expose] def taggedIovecsTotal : List TaggedIovec → Nat
  | [] => 0
  | seg :: rest => seg.len.toNat + taggedIovecsTotal rest

/-- Check that every segment `(base, baseTag, len)` resolves within `USER_VA_LIMIT`. -/
@[expose] def taggedIovecsAllInBounds (ps : Arm64PartialFastState) : List TaggedIovec → Bool
  | [] => true
  | seg :: rest =>
    (ps.resolvePtr seg.base seg.baseTag seg.len.toNat).isSome && taggedIovecsAllInBounds ps rest

/-- Apply a single `write` segment on `ps` (without modifying `X0` or `PC`), updating `trace` and
    regular-file state identically to `AsmCore.execWrite` when `seg.len.toNat ≤ MAX_RW_COUNT`. -/
@[expose] def fastWritevSegStep (ps : Arm64PartialFastState) (fd32 : BitVec 64)
    (seg : TaggedIovec) : Option Arm64PartialFastState :=
  if seg.len == 0#64 then
    some ps
  else
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (ps.fs.fs.getFd fd32) none fun desc =>
      if (fd32 == 1#64 || fd32 == 2#64) && desc.kind == .stdio then
        if !desc.accMode.canWrite then none
        else
          Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
            (ps.readBytesConcrete? seg.base seg.baseTag seg.len.toNat) none fun data =>
            let events := AsmCore.TraceEvent.ofBytes (AsmCore.OutputStream.ofFd fd32) data
            some (psAppendTrace ps events)
      else if desc.kind != .localFile || !desc.accMode.canWrite then none
      else if decide (desc.offset + seg.len.toNat > AsmCore.MAX_LFS_FILESIZE) then none
      else
        let oldBytes := ps.fs.fs.fileBytes desc.path
        let pos := ps.fs.fs.writePos desc
        if decide (pos + seg.len.toNat > AsmCore.MAX_LFS_FILESIZE) ||
            decide (pos + seg.len.toNat > AsmCore.FS_SAFE_MAX_FILESIZE) then
          none
        else
          Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
            (ps.readBytesConcrete? seg.base seg.baseTag seg.len.toNat) none fun data =>
            let newBytes := AsmCore.writeFileBytes oldBytes pos data
            let ff' := (ps.fs.fs.setFile desc.path (some (.file newBytes))).setFd fd32
              (some { desc with offset := pos + seg.len.toNat })
            let events := AsmCore.TraceEvent.ofBytes (AsmCore.OutputStream.fd fd32) data
            some (psAppendTrace (psWithFs ps ff') events)

/-- Sequentially execute all validated `TaggedIovec` write segments on `ps`. -/
@[expose] def fastWritevLoop (ps : Arm64PartialFastState) (fd32 : BitVec 64) :
    List TaggedIovec → Option Arm64PartialFastState
  | [] => some ps
  | seg :: rest =>
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (fastWritevSegStep ps fd32 seg) none fun ps1 =>
      fastWritevLoop ps1 fd32 rest

/-- Descriptor pre-check for `SYS_writev` matching `execWrite` zero-length probe.
    Returns `some (some err)` on negative probe error, `some none` on valid writable descriptor,
    and `none` on unmodeled/trapping descriptors. -/
@[expose] def fastWritevProbeFdOpt (fd32 : BitVec 64) :
    Option AsmCore.FdEntry → Option (Option (BitVec 64))
  | none => if fd32 < 3#64 then none else some (some (-AsmCore.EBADF))
  | some desc =>
    if (fd32 == 1#64 || fd32 == 2#64) && desc.kind == .stdio then
      if !desc.accMode.canWrite then some (some (-AsmCore.EBADF)) else some none
    else if desc.kind == .localDir then some (some (-AsmCore.EBADF))
    else if desc.kind != .localFile then none
    else if !desc.accMode.canWrite then some (some (-AsmCore.EBADF))
    else if decide (desc.offset > AsmCore.MAX_LFS_FILESIZE) then some (some (-AsmCore.EINVAL))
    else some none

/-- Descriptor pre-check for `SYS_writev` matching `AsmCore.execRwvCommon execWrite false`. -/
@[expose] def fastWritevProbe (ps : Arm64PartialFastState) (rawFd : BitVec 32) :
    Option (Option (BitVec 64)) :=
  if rawFd.slt 0#32 then some (some (-AsmCore.EBADF))
  else
    let fd32 := rawFd.zeroExtend 64
    fastWritevProbeFdOpt fd32 (ps.fs.fs.getFd fd32)

/-- Helper checking `.localFile` `offset + total > MAX_LFS_FILESIZE` for `SYS_writev`. -/
@[expose] def fastWritevPosOverflow (total : Nat) : Option AsmCore.FdEntry → Bool
  | some desc => desc.kind == .localFile && decide (desc.offset + total > AsmCore.MAX_LFS_FILESIZE)
  | none => false

/-- Partial `SYS_writev` (`66`) evaluator supporting static and `.relPtr` `struct iovec` arrays
    and static and `.relPtr` segment buffers across `stdout`, `stderr`, and regular files. -/
@[expose] def fastExecWritevPartial (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  if !(regTagLow32Conc (ps.getGprTag .x0) && regTagLow32Conc (ps.getGprTag .x2)) then
    none
  else
    let rawFd := ps.fs.readReg32 .x0
    let fd32 := rawFd.zeroExtend 64
    let nrSegs := (ps.fs.readReg32 .x2).toNat
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (fastWritevProbe ps rawFd) none fun probeErr? =>
      Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
        probeErr?
        (if nrSegs > AsmCore.UIO_MAXIOV then
          some (retSyscallConc ps (-AsmCore.EINVAL))
        else if nrSegs == 0 then
          some (retSyscallConc ps 0#64)
        else
          let vecAddr := ps.fs.readReg64 .x1
          let vecTag := ps.getGprTag .x1
          Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
            (checkBufAccessOk ps vecAddr vecTag (16 * nrSegs)) none fun vecOk =>
            if !vecOk then
              some (retSyscallConc ps AsmCore.EFAULT_RET)
            else
              Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
                (readTaggedIovecsAux ps vecAddr vecTag nrSegs) none fun segs =>
                let total := taggedIovecsTotal segs
                if total > AsmCore.MAX_RW_COUNT then none
                else if !taggedIovecsAllInBounds ps segs then none
                else if total == 0 then
                  some (retSyscallConc ps 0#64)
                else if fastWritevPosOverflow total (ps.fs.fs.getFd fd32) then
                  some (retSyscallConc ps (-AsmCore.EINVAL))
                else
                  Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
                    (fastWritevLoop ps fd32 segs) none fun ps1 =>
                    some (retSyscallConc ps1 (BitVec.ofNat 64 total)))
        (fun err => some (retSyscallConc ps err))

/-- Helper for `SYS_openat` (`56`) after `readCStringPartial`. -/
@[expose] def fastExecOpenatPath (ps : Arm64PartialFastState) (dfd flags mode : BitVec 32) :
    AsmCore.FsResolve String → Option Arm64PartialFastState
  | .trap _ => none
  | .errno err =>
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      ps.fs.fs.allocFd
      (some (retSyscallConc ps (-AsmCore.EMFILE)))
      (fun _ => some (retSyscallConc ps (-err)))
  | .ok rawPath =>
    fastApplyOpenVerdict ps (fastOpenatPure ps.fs.fs dfd rawPath flags mode)

/-- Partial `SYS_openat` (`56`) evaluator supporting static and `.relPtr` pathnames. -/
@[expose] def fastExecOpenatPartial (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  if !(regTagLow32Conc (ps.getGprTag .x0) && regTagLow32Conc (ps.getGprTag .x2)) then
    none
  else
    let dfd   := ps.fs.readReg32 .x0
    let flags := ps.fs.readReg32 .x2
    let mode  := ps.fs.readReg32 .x3
    if ((flags &&& AsmCore.O_CREAT_W32) != 0#32) && !regTagLow32Conc (ps.getGprTag .x3) then
      none
    else
      Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
        (fastCheckOpenFlags flags)
        (Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
          (readCStringPartial ps (ps.fs.readReg64 .x1) (ps.getGprTag .x1)) none
          (fastExecOpenatPath ps dfd flags mode))
        (fastApplyOpenVerdict ps)

/-- Helper dispatching `SYS_close` (`57`) on `ps.fs.fs.getFd fd`. -/
@[expose] def fastExecCloseFdOpt (ps : Arm64PartialFastState) (fd : BitVec 64) :
    Option AsmCore.FdEntry → Option Arm64PartialFastState
  | none => if fd < 3#64 then none else some (retSyscallConc ps (-AsmCore.EBADF))
  | some desc =>
    if desc.kind != .localFile && desc.kind != .localDir then none
    else some (retSyscallConc (psWithFs ps (ps.fs.fs.setFd fd none)) 0#64)

/-- Partial `SYS_close` (`57`) evaluator. -/
@[expose] def fastExecClosePartial (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  if !regTagLow32Conc (ps.getGprTag .x0) then none
  else
    let rawFd := ps.fs.readReg32 .x0
    if rawFd.slt 0#32 then some (retSyscallConc ps (-AsmCore.EBADF))
    else
      let fd := rawFd.zeroExtend 64
      fastExecCloseFdOpt ps fd (ps.fs.fs.getFd fd)

/-- Helper computing `fileLen` for `SYS_lseek` (`62`) from `Option FsEntry`. -/
@[expose] def lseekEntryLen : Option AsmCore.FsEntry → Int
  | some (.file bs) => Int.ofNat bs.length
  | _ => 0

/-- Helper dispatching `SYS_lseek` (`62`) on `ps.fs.fs.getFd fd`. -/
@[expose] def fastExecLseekFdOpt (ps : Arm64PartialFastState) (fd : BitVec 64) (offS : Int)
    (whence : BitVec 32) : Option AsmCore.FdEntry → Option Arm64PartialFastState
  | none => if fd < 3#64 then none else some (retSyscallConc ps (-AsmCore.EBADF))
  | some desc =>
    if desc.kind != .localFile then none
    else
      let fileLen : Int := lseekEntryLen (ps.fs.fs.files desc.path)
      if whence == 3#32 || whence == 4#32 then
        if decide (offS ≥ fileLen) then some (retSyscallConc ps (-AsmCore.ENXIO))
        else none
      else
        let baseOff? : Option Int :=
          if whence == 0#32 then some 0
          else if whence == 1#32 then some (Int.ofNat desc.offset)
          else if whence == 2#32 then some fileLen
          else none
        Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
          baseOff? (some (retSyscallConc ps (-AsmCore.EINVAL))) fun base =>
          let newOff := base + offS
          if newOff < 0 || newOff ≥ 2 ^ 63 then
            some (retSyscallConc ps (-AsmCore.EINVAL))
          else if decide (newOff ≥ Int.ofNat AsmCore.FS_SAFE_MAX_FILESIZE) then
            none
          else
            let n := newOff.toNat
            let ff' := ps.fs.fs.setFd fd (some { desc with offset := n })
            some (retSyscallConc (psWithFs ps ff') (BitVec.ofNat 64 n))

/-- Partial `SYS_lseek` (`62`) evaluator. -/
@[expose] def fastExecLseekPartial (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  if !(regTagLow32Conc (ps.getGprTag .x0) && (ps.getGprTag .x1).isConc &&
       regTagLow32Conc (ps.getGprTag .x2)) then
    none
  else
    let rawFd := ps.fs.readReg32 .x0
    if rawFd.slt 0#32 then some (retSyscallConc ps (-AsmCore.EBADF))
    else
      let fd := rawFd.zeroExtend 64
      fastExecLseekFdOpt ps fd (ps.fs.readReg64 .x1).toInt (ps.fs.readReg32 .x2) (ps.fs.fs.getFd fd)

/-- Helper dispatching `SYS_fstat` (`80`) on `ps.fs.fs.getFd fd`. -/
@[expose] def fastExecFstatFdOpt (ps : Arm64PartialFastState) (fd statAddr : BitVec 64)
    (statTag : RegTag) : Option AsmCore.FdEntry → Option Arm64PartialFastState
  | none => if fd < 3#64 then none else some (retSyscallConc ps (-AsmCore.EBADF))
  | some desc =>
    if desc.kind != .localFile && desc.kind != .localDir then none
    else
      let entry :=
        if desc.kind == .localDir then AsmCore.FsEntry.dir
        else (ps.fs.fs.files desc.path).getD (.file [])
      let statBytes := Arm64.encodeLinuxStat entry
      Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
        (ps.writeBytesConcrete? statAddr statTag statBytes) none fun ps1 =>
        some (retSyscallConc ps1 0#64)

/-- Partial `SYS_fstat` (`80`) evaluator supporting static and `.relPtr` `struct stat` buffers. -/
@[expose] def fastExecFstatPartial (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  if !regTagLow32Conc (ps.getGprTag .x0) then none
  else
    let rawFd := ps.fs.readReg32 .x0
    if rawFd.slt 0#32 then some (retSyscallConc ps (-AsmCore.EBADF))
    else
      let fd := rawFd.zeroExtend 64
      fastExecFstatFdOpt ps fd (ps.fs.readReg64 .x1) (ps.getGprTag .x1) (ps.fs.fs.getFd fd)

/-- Helper dispatching `SYS_ioctl` (`29`) on `ps.fs.fs.getFd fd`. -/
@[expose] def fastExecIoctlFdOpt (ps : Arm64PartialFastState) (fd : BitVec 64) (cmd : BitVec 32)
    (argAddr : BitVec 64) (argTag : RegTag) :
    Option AsmCore.FdEntry → Option Arm64PartialFastState
  | none => if fd < 3#64 then none else some (retSyscallConc ps (-AsmCore.EBADF))
  | some desc =>
    if (desc.kind == .localFile || desc.kind == .localDir) &&
        (cmd == AsmCore.FIOCLEX_W32 || cmd == AsmCore.FIONCLEX_W32) then
      let ff' := ps.fs.fs.setFd fd (some { desc with cloexec := cmd == AsmCore.FIOCLEX_W32 })
      some (retSyscallConc (psWithFs ps ff') 0#64)
    else if desc.kind != .localFile then
      none
    else if cmd == AsmCore.FIONREAD_W32 then
      let avail : BitVec 32 :=
        BitVec.ofNat 32 (ps.fs.fs.fdBytes desc).length - BitVec.ofNat 32 desc.offset
      Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
        (ps.writeBytesConcrete? argAddr argTag (AsmCore.leBytes32 avail)) none fun ps1 =>
        some (retSyscallConc ps1 0#64)
    else if AsmCore.isTtyOnlyIoctl cmd then
      some (retSyscallConc ps (-AsmCore.ENOTTY))
    else none

/-- Partial `SYS_ioctl` (`29`) evaluator supporting `FIOCLEX`, `FIONCLEX`, `FIONREAD` (static and
    `.relPtr`), and terminal-only `-ENOTTY` on regular files. -/
@[expose] def fastExecIoctlPartial (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  if !(regTagLow32Conc (ps.getGprTag .x0) && regTagLow32Conc (ps.getGprTag .x1)) then
    none
  else
    let rawFd := ps.fs.readReg32 .x0
    if rawFd.slt 0#32 then some (retSyscallConc ps (-AsmCore.EBADF))
    else
      let fd := rawFd.zeroExtend 64
      fastExecIoctlFdOpt ps fd (ps.fs.readReg32 .x1) (ps.fs.readReg64 .x2)
        (ps.getGprTag .x2) (ps.fs.fs.getFd fd)

/-- Helper dispatching `SYS_fcntl` (`25`) on `ps.fs.fs.getFd fd`. -/
@[expose] def fastExecFcntlFdOpt (ps : Arm64PartialFastState) (fd : BitVec 64) (cmd : BitVec 32) :
    Option AsmCore.FdEntry → Option Arm64PartialFastState
  | none => if fd < 3#64 then none else some (retSyscallConc ps (-AsmCore.EBADF))
  | some desc =>
    if !(desc.kind == .localFile || desc.kind == .localDir) then none
    else if cmd == AsmCore.F_GETFD_W32 then
      some (retSyscallConc ps (if desc.cloexec then 1#64 else 0#64))
    else if cmd == AsmCore.F_SETFD_W32 then
      if !(ps.getGprTag .x2).isConc then none
      else
        let arg := ps.fs.readReg64 .x2
        let ff' := ps.fs.fs.setFd fd (some { desc with cloexec := (arg &&& 1#64) != 0#64 })
        some (retSyscallConc (psWithFs ps ff') 0#64)
    else none

/-- Partial `SYS_fcntl` (`25`) evaluator supporting `F_GETFD` and `F_SETFD`. -/
@[expose] def fastExecFcntlPartial (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  if !(regTagLow32Conc (ps.getGprTag .x0) && regTagLow32Conc (ps.getGprTag .x1)) then
    none
  else
    let rawFd := ps.fs.readReg32 .x0
    if rawFd.slt 0#32 then some (retSyscallConc ps (-AsmCore.EBADF))
    else
      let fd := rawFd.zeroExtend 64
      fastExecFcntlFdOpt ps fd (ps.fs.readReg32 .x1) (ps.fs.fs.getFd fd)

/-! ### 4.3 Master Syscall Dispatcher (`fastExecSyscallPartial`) -/

/-- Partial Linux AArch64 `SVC #0` evaluator over `Arm64PartialFastState`, dispatching on concrete
    `X8` across 25 modeled syscalls (`read`, `write`, `writev`, `mmap`, `munmap`, `brk`,
    `mprotect`, `madvise`, `openat`, `close`, `lseek`, `fstat`, `ioctl`, `fcntl`,
    `set_tid_address`, `getpid`, `gettid`, `exit`, `exit_group`, plus signal/futex syscalls
    `tkill`, `tgkill`, `sigaltstack`, `rt_sigaction`, `rt_sigprocmask`, `futex`). -/
@[expose] def fastExecSyscallPartial (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  if !isRunningStatus ps.fs.status || !(ps.getGprTag .x8).isConc then
    none
  else
    let nr := ps.fs.readReg64 .x8
    if nr == Arm64.SYS_READ then fastExecReadPartial ps
    else if nr == Arm64.SYS_WRITE then fastExecWritePartial ps
    else if nr == Arm64.SYS_WRITEV then fastExecWritevPartial ps
    else if nr == Arm64.SYS_MMAP then fastExecMmapPartial ps
    else if nr == Arm64.SYS_MUNMAP then fastExecMunmapPartial ps
    else if nr == Arm64.SYS_BRK then fastExecBrkPartial ps
    else if nr == Arm64.SYS_MPROTECT then fastExecMprotectPartial ps
    else if nr == Arm64.SYS_MADVISE then fastExecMadvisePartial ps
    else if nr == Arm64.SYS_OPENAT then fastExecOpenatPartial ps
    else if nr == Arm64.SYS_CLOSE then fastExecClosePartial ps
    else if nr == Arm64.SYS_LSEEK then fastExecLseekPartial ps
    else if nr == Arm64.SYS_FSTAT then fastExecFstatPartial ps
    else if nr == Arm64.SYS_IOCTL then fastExecIoctlPartial ps
    else if nr == Arm64.SYS_FCNTL then fastExecFcntlPartial ps
    else if nr == Arm64.SYS_SET_TID_ADDRESS then some (retSyscallConc ps AsmCore.SIM_TID)
    else if nr == Arm64.SYS_GETPID || nr == Arm64.SYS_GETTID then
      some (retSyscallConc ps AsmCore.SIM_TID)
    else if nr == Arm64.SYS_EXIT || nr == Arm64.SYS_EXIT_GROUP then
      if (ps.getGprTag .x0).isConc then
        some (ps.setStatus (.Exited (ps.fs.readReg64 .x0 &&& 0xff#64)))
      else none
    else fastExecSignalSyscallPartial nr ps

/-! ## 5. Core Bridge, Arithmetic, & State-Update Soundness Lemmas -/

private theorem bv64_add_sub_toNat {b a : BitVec 64} (hle : b.toNat ≤ a.toNat) :
    b + BitVec.ofNat 64 (a.toNat - b.toNat) = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hlt : a.toNat - b.toNat < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt, Nat.add_sub_of_le hle, Nat.mod_eq_of_lt a.isLt]

private theorem bv64_add_ofNat_toNat {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt h]

private theorem bv64_add_add_ofNat (a b : BitVec 64) (k : Nat) :
    (a + b) + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (b.toNat + k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bv64_add_sub_cancel_left (a b : BitVec 64) : (a + b) - a = b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add]
  omega

private theorem bv64_add_sub_cancel_right (a b : BitVec 64) : a + (b - a) = b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  omega

private theorem userVaLimit_le_shadowBase : Arm64.USER_VA_LIMIT ≤ SHADOW_MMAP_BASE := by
  unfold Arm64.USER_VA_LIMIT SHADOW_MMAP_BASE; omega

private theorem untaggedAddr_of_lt_2pow55 {a : BitVec 64} (hlt : a.toNat < 2 ^ 55) :
    Arm64.untaggedAddr a = a := by
  unfold Arm64.untaggedAddr
  have hb55 : a.getLsbD 55 = false := by
    simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
    rfl
  rw [hb55]
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have hmask : (0x00ffffffffffffff#64).toNat = 2 ^ 56 - 1 := by decide
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

private theorem untaggedAddr_of_le_userVa {a : BitVec 64} (hle : a.toNat ≤ Arm64.USER_VA_LIMIT) :
    Arm64.untaggedAddr a = a :=
  untaggedAddr_of_lt_2pow55 (by unfold Arm64.USER_VA_LIMIT at hle; omega)

private theorem pageAlignUp_ge (n : Nat) : n ≤ AsmCore.pageAlignUp n := by
  unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega

private theorem pageAlignUp_mod (n : Nat) : AsmCore.pageAlignUp n % AsmCore.PAGE_SIZE = 0 := by
  unfold AsmCore.pageAlignUp; exact Nat.mul_mod_left _ _

private theorem pageAlignUp_pos {n : Nat} (h : 0 < n) : 0 < AsmCore.pageAlignUp n := by
  have := pageAlignUp_ge n; omega

private theorem pageAlignUp_le_of_le_mul {n m : Nat} (hle : n ≤ m)
    (hmod : m % AsmCore.PAGE_SIZE = 0) : AsmCore.pageAlignUp n ≤ m := by
  unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE at *; omega

private theorem sub_lt_iff_bounds {a base : BitVec 64} {len : Nat}
    (hwrap : base.toNat + len ≤ 2 ^ 64) :
    (a - base).toNat < len ↔ base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len := by
  have ha := a.isLt; have hb := base.isLt
  rw [BitVec.toNat_sub]; omega

private theorem perm_of_cells_eq {m1 m2 : AsmCore.Memory} {a : BitVec 64}
    (h : m1.cells a = m2.cells a) : m1.perm a = m2.perm a := by
  unfold AsmCore.Mem.perm; rw [h]

private theorem vmMeta_of_cells_eq {m1 m2 : AsmCore.Memory} {a : BitVec 64}
    (h : m1.cells a = m2.cells a) : m1.vmMeta a = m2.vmMeta a := by
  unfold AsmCore.Mem.vmMeta; rw [h]

private theorem read8_of_cells_eq {m1 m2 : AsmCore.Memory} {a : BitVec 64}
    (h : m1.cells a = m2.cells a) : m1.read8 a = m2.read8 a := by
  unfold AsmCore.Mem.read8; rw [h]

private theorem perm_of_cells_none {m : AsmCore.Memory} {a : BitVec 64}
    (h : m.cells a = none) : m.perm a = none := by
  unfold AsmCore.Mem.perm; rw [h]

private theorem vmMeta_of_cells_none {m : AsmCore.Memory} {a : BitVec 64}
    (h : m.cells a = none) : m.vmMeta a = none := by
  unfold AsmCore.Mem.vmMeta; rw [h]

private theorem perm_of_cells_some {m : AsmCore.Memory} {a : BitVec 64}
    {p : AsmCore.Perm} {v : AsmCore.LinuxVmMeta} {b : BitVec 8}
    (h : m.cells a = some (some (p, v), b)) : m.perm a = some p := by
  unfold AsmCore.Mem.perm; rw [h]

private theorem vmMeta_of_cells_some {m : AsmCore.Memory} {a : BitVec 64}
    {p : AsmCore.Perm} {v : AsmCore.LinuxVmMeta} {b : BitVec 8}
    (h : m.cells a = some (some (p, v), b)) : m.vmMeta a = some v := by
  unfold AsmCore.Mem.vmMeta; rw [h]

private theorem read8_of_cells_some {m : AsmCore.Memory} {a : BitVec 64}
    {p : AsmCore.Perm} {v : AsmCore.LinuxVmMeta} {b : BitVec 8}
    (h : m.cells a = some (some (p, v), b)) : m.read8 a = b := by
  unfold AsmCore.Mem.read8; rw [h]

private theorem unmapNonFrozen_cells_eq (m : AsmCore.Memory) (addr : BitVec 64) (len : Nat)
    (a : BitVec 64) :
    (m.unmapNonFrozen addr len).cells a =
      if (a - addr).toNat < len && !(m.perm a).frozen then none else m.cells a := rfl

private theorem mapZero_cells_eq (m : AsmCore.Memory) (addr : BitVec 64) (len : Nat)
    (a : BitVec 64) :
    (m.mapZero addr len).cells a =
      if (a - addr).toNat < len && !(m.perm a).mapped then
        some (some (AsmCore.Perm.rw, { lazyFree := false, anon := true }), 0#8)
      else m.cells a := rfl

private theorem setPermNonFrozen_cells_eq (m : AsmCore.Memory) (addr : BitVec 64) (len : Nat)
    (p : AsmCore.Perm) (a : BitVec 64) :
    (m.setPermNonFrozen addr len p).cells a =
      if (a - addr).toNat < len && (m.perm a).mapped && !(m.perm a).frozen then
        some (some (p, { lazyFree := m.isLazyFree a, anon := m.isAnon a }), m.read8 a)
      else m.cells a := rfl

private theorem zeroNonFrozen_cells_eq (m : AsmCore.Memory) (addr : BitVec 64) (len : Nat)
    (a : BitVec 64) :
    (m.zeroNonFrozen addr len).cells a =
      if (a - addr).toNat < len && (m.perm a).mapped && !(m.perm a).frozen then
        some ((m.perm a).map fun p => (p, { lazyFree := false, anon := m.isAnon a }), 0#8)
      else m.cells a := rfl

private theorem perm_zeroNonFrozen (m : AsmCore.Memory) (addr : BitVec 64) (len : Nat)
    (a : BitVec 64) :
    (m.zeroNonFrozen addr len).perm a = m.perm a := by
  by_cases hc : ((a - addr).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) = true
  · have hcs : (m.zeroNonFrozen addr len).cells a =
        some ((m.perm a).map fun p => (p, { lazyFree := false, anon := m.isAnon a }), 0#8) := by
      rw [zeroNonFrozen_cells_eq]; simp only [hc, ↓reduceIte]
    cases hp : m.perm a with
    | none => rw [hp] at hcs; unfold AsmCore.Mem.perm; rw [hcs]; rfl
    | some p => rw [hp] at hcs; exact perm_of_cells_some hcs
  · have hce : (m.zeroNonFrozen addr len).cells a = m.cells a := by
      rw [zeroNonFrozen_cells_eq]; simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
    exact perm_of_cells_eq hce

private theorem perm_setPermNonFrozen_mapped (m : AsmCore.Memory) (addr : BitVec 64) (len : Nat)
    (p : AsmCore.Perm) (a : BitVec 64) :
    ((m.setPermNonFrozen addr len p).perm a).mapped = (m.perm a).mapped := by
  by_cases hc : ((a - addr).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) = true
  · have hcs : (m.setPermNonFrozen addr len p).cells a =
        some (some (p, { lazyFree := m.isLazyFree a, anon := m.isAnon a }), m.read8 a) := by
      rw [setPermNonFrozen_cells_eq]; simp only [hc, ↓reduceIte]
    rw [perm_of_cells_some hcs]
    simp only [Bool.and_eq_true] at hc
    exact hc.1.2.symm
  · have hce : (m.setPermNonFrozen addr len p).cells a = m.cells a := by
      rw [setPermNonFrozen_cells_eq]; simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
    rw [perm_of_cells_eq hce]

private theorem vmMeta_eq_none_of_perm_eq_none {m : AsmCore.Memory} {a : BitVec 64}
    (hp : m.perm a = none) : m.vmMeta a = none := by
  unfold AsmCore.Mem.perm at hp
  unfold AsmCore.Mem.vmMeta
  cases hc : m.cells a with
  | none => rfl
  | some cb =>
    rcases cb with ⟨_ | ⟨p, v⟩, b⟩
    · rfl
    · simp [hc] at hp

private theorem fastMem_vmMeta_eq_none_of_perm_eq_none {fm : FastMem} {a : BitVec 64}
    (hp : fm.perm a = none) : fm.vmMeta a = none := by
  rw [FastMem.perm_eq] at hp
  rw [FastMem.vmMeta_eq]
  exact vmMeta_eq_none_of_perm_eq_none hp

private theorem isLazyFree_eq_false_of_perm_eq_none {m : AsmCore.Memory} {a : BitVec 64}
    (hp : m.perm a = none) : m.isLazyFree a = false := by
  unfold AsmCore.Mem.perm at hp
  unfold AsmCore.Mem.isLazyFree
  cases hc : m.cells a with
  | none => rfl
  | some cb =>
    rcases cb with ⟨_ | ⟨p, v⟩, b⟩
    · rfl
    · simp [hc] at hp

private theorem isAnon_eq_of_vmMeta_eq {m1 m2 : AsmCore.Memory} {a1 a2 : BitVec 64}
    (h : m1.vmMeta a1 = m2.vmMeta a2) : m1.isAnon a1 = m2.isAnon a2 := by
  unfold AsmCore.Mem.isAnon
  unfold AsmCore.Mem.vmMeta at h
  cases hc1 : m1.cells a1 <;> cases hc2 : m2.cells a2
  · rfl
  · rename_i cb2; rcases cb2 with ⟨_ | ⟨p2, v2⟩, b2⟩ <;> simp [hc1, hc2] at h ⊢
  · rename_i cb1; rcases cb1 with ⟨_ | ⟨p1, v1⟩, b1⟩ <;> simp [hc1, hc2] at h ⊢
  · rename_i cb1 cb2
    rcases cb1 with ⟨_ | ⟨p1, v1⟩, b1⟩ <;> rcases cb2 with ⟨_ | ⟨p2, v2⟩, b2⟩ <;>
      simp [hc1, hc2] at h ⊢
    rw [h]

private theorem allPerm_iff_forall {m : AsmCore.Memory} {p : Option AsmCore.Perm → Bool}
    {a : BitVec 64} :
    ∀ {n : Nat}, m.allPerm p a n = true ↔ ∀ k < n, p (m.perm (a + BitVec.ofNat 64 k)) = true
  | 0 => ⟨fun _ _ hk => absurd hk (Nat.not_lt_zero _), fun _ => rfl⟩
  | n + 1 => by
    simp only [AsmCore.Mem.allPerm, Bool.and_eq_true, allPerm_iff_forall]
    constructor
    · rintro ⟨h0, hrest⟩ k hk
      cases k with
      | zero => simpa using h0
      | succ k' =>
        have hstep : a + BitVec.ofNat 64 (k' + 1) = (a + 1#64) + BitVec.ofNat 64 k' := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hstep]; exact hrest k' (Nat.lt_of_succ_lt_succ hk)
    · intro hall
      refine ⟨by simpa using hall 0 (Nat.zero_lt_succ n), fun k hk => ?_⟩
      have hstep : (a + 1#64) + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hstep]; exact hall (k + 1) (Nat.succ_lt_succ hk)

private theorem allPerm_congr {m1 m2 : AsmCore.Memory} {p : Option AsmCore.Perm → Bool}
    {a1 a2 : BitVec 64} :
    ∀ {n : Nat},
      (∀ k < n, m1.perm (a1 + BitVec.ofNat 64 k) = m2.perm (a2 + BitVec.ofNat 64 k)) →
      m1.allPerm p a1 n = m2.allPerm p a2 n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [AsmCore.Mem.allPerm]
    have h0 : m1.perm a1 = m2.perm a2 := by simpa using h 0 (Nat.zero_lt_succ n)
    rw [h0]
    congr 1
    apply allPerm_congr
    intro k hk
    have h1 : (a1 + 1#64) + BitVec.ofNat 64 k = a1 + BitVec.ofNat 64 (k + 1) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h2 : (a2 + 1#64) + BitVec.ofNat 64 k = a2 + BitVec.ofNat 64 (k + 1) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [h1, h2]
    exact h (k + 1) (Nat.succ_lt_succ hk)

private theorem countPerm_congr {m1 m2 : AsmCore.Memory} {p : Option AsmCore.Perm → Bool}
    {a1 a2 : BitVec 64} :
    ∀ {n : Nat},
      (∀ k < n, m1.perm (a1 + BitVec.ofNat 64 k) = m2.perm (a2 + BitVec.ofNat 64 k)) →
      m1.countPerm p a1 n = m2.countPerm p a2 n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [AsmCore.Mem.countPerm]
    have h0 : m1.perm a1 = m2.perm a2 := by simpa using h 0 (Nat.zero_lt_succ n)
    rw [h0]
    congr 1
    apply countPerm_congr
    intro k hk
    have h1 : (a1 + 1#64) + BitVec.ofNat 64 k = a1 + BitVec.ofNat 64 (k + 1) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h2 : (a2 + 1#64) + BitVec.ofNat 64 k = a2 + BitVec.ofNat 64 (k + 1) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [h1, h2]
    exact h (k + 1) (Nat.succ_lt_succ hk)

private theorem allAnon_congr {m1 m2 : AsmCore.Memory} {a1 a2 : BitVec 64} :
    ∀ {n : Nat},
      (∀ k < n, m1.vmMeta (a1 + BitVec.ofNat 64 k) = m2.vmMeta (a2 + BitVec.ofNat 64 k)) →
      m1.allAnon a1 n = m2.allAnon a2 n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [AsmCore.Mem.allAnon]
    have h0 : m1.isAnon a1 = m2.isAnon a2 :=
      isAnon_eq_of_vmMeta_eq (by simpa using h 0 (Nat.zero_lt_succ n))
    rw [h0]
    congr 1
    apply allAnon_congr
    intro k hk
    have h1 : (a1 + 1#64) + BitVec.ofNat 64 k = a1 + BitVec.ofNat 64 (k + 1) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h2 : (a2 + 1#64) + BitVec.ofNat 64 k = a2 + BitVec.ofNat 64 (k + 1) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [h1, h2]
    exact h (k + 1) (Nat.succ_lt_succ hk)

private theorem allPerm_append {m : AsmCore.Memory} {p : Option AsmCore.Perm → Bool}
    {a : BitVec 64} {n1 n2 : Nat}
    (h1 : m.allPerm p a n1 = true) (h2 : m.allPerm p (a + BitVec.ofNat 64 n1) n2 = true) :
    m.allPerm p a (n1 + n2) = true := by
  rw [allPerm_iff_forall] at h1 h2 ⊢
  intro k hk
  by_cases hlt : k < n1
  · exact h1 k hlt
  · have hk2 : k - n1 < n2 := by omega
    have hstep : (a + BitVec.ofNat 64 n1) + BitVec.ofNat 64 (k - n1) = a + BitVec.ofNat 64 k := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hr := h2 (k - n1) hk2
    rwa [hstep] at hr

private theorem canRead_append {m : AsmCore.Memory} {a : BitVec 64} {n1 n2 : Nat}
    (h1 : m.canRead a n1 = true) (h2 : m.canRead (a + BitVec.ofNat 64 n1) n2 = true) :
    m.canRead a (n1 + n2) = true := by
  simp only [AsmCore.Mem.canRead, Bool.and_eq_true] at h1 h2 ⊢
  refine ⟨allPerm_append h1.1 h2.1, ?_⟩
  have hmr : ∀ (k : Nat) (b : BitVec 64), m.allMetaReadable b k = true ↔
      ∀ i < k, m.metaReadable (b + BitVec.ofNat 64 i) = true := by
    intro k
    induction k with
    | zero => intro _; exact ⟨fun _ _ hi => absurd hi (Nat.not_lt_zero _), fun _ => rfl⟩
    | succ r ih =>
      intro b
      simp only [AsmCore.Mem.allMetaReadable, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h0, hrest⟩ i hi
        cases i with
        | zero => simpa using h0
        | succ i' =>
          have hs : b + BitVec.ofNat 64 (i' + 1) = (b + 1#64) + BitVec.ofNat 64 i' := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hs]; exact hrest i' (Nat.lt_of_succ_lt_succ hi)
      · intro hall
        refine ⟨by simpa using hall 0 (Nat.zero_lt_succ r), fun i hi => ?_⟩
        have hs : (b + 1#64) + BitVec.ofNat 64 i = b + BitVec.ofNat 64 (i + 1) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hs]; exact hall (i + 1) (Nat.succ_lt_succ hi)
  rw [hmr] at h1 h2 ⊢
  intro i hi
  by_cases hlt : i < n1
  · exact h1.2 i hlt
  · have hs : (a + BitVec.ofNat 64 n1) + BitVec.ofNat 64 (i - n1) = a + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hr := h2.2 (i - n1) (by omega)
    rwa [hs] at hr

/-! ### `Step` / `evalSvcRel` / `wrapSvcState` Helpers -/

private theorem step_pureMem_svc_iff {s s' : Arm64.State}
    (hrun : s.status = .Running)
    (hfetch : Arm64.Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16)) :
    Arm64.Step Arm64.Program.pureMem s s' ↔ Arm64.evalSvcRel Arm64.Syscall.standard s s' := by
  constructor
  · intro hstep
    cases hstep with
    | exec _ hf hnot =>
      rw [hfetch] at hf
      injection hf with heq
      exact absurd heq.symm hnot
    | exec_svc _ _ hsvc => exact hsvc
    | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
  · exact Arm64.Step.exec_svc hrun hfetch

private theorem wrapSvcState_eq_of_keepsFrozen {s sRaw : Arm64.State}
    (hkf : s.mem.KeepsFrozen sRaw.mem) (htpidr : sRaw.tpidrEl0 = s.tpidrEl0) :
    Arm64.wrapSvcState s sRaw = sRaw := by
  have hmem :
      (⟨fun a => if (s.mem.perm a).frozen then s.mem.cells a else sRaw.mem.cells a⟩ : AsmCore.Memory) =
        sRaw.mem := by
    cases hsm : sRaw.mem with
    | mk cells =>
      congr 1; funext a
      by_cases hf : (s.mem.perm a).frozen = true
      · simp only [hf, ↓reduceIte]
        have hfr : s.mem.Frozen a := by
          unfold AsmCore.Mem.Frozen
          unfold AsmCore.Mem.perm at hf ⊢
          cases hc : s.mem.cells a with
          | none => simp [hc] at hf
          | some cb =>
            rcases cb with ⟨_ | ⟨p, v⟩, b⟩
            · simp [hc] at hf
            · simp only [hc] at hf ⊢; exact hf
        have heq := keepsFrozen_cells_eq hkf hfr
        rw [hsm] at heq; exact heq.symm
      · simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ↓reduceIte]
  cases sRaw
  dsimp only [Arm64.wrapSvcState] at hmem htpidr ⊢
  simp only [hmem, htpidr]

private theorem step_of_evalSvcRel_det {ρ : Nat → BitVec 64}
    {ps' : Arm64PartialFastState} {s sRaw : Arm64.State}
    (hrun : s.status = .Running)
    (hfetch : Arm64.Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16))
    (hsvc : ∀ sr, Arm64.Syscall.standard s sr ↔ sr = sRaw)
    (hag' : ps'.Agrees ρ sRaw)
    (hkf : s.mem.KeepsFrozen sRaw.mem)
    (htpidr : sRaw.tpidrEl0 = s.tpidrEl0) :
    s.status = .Running ∧
    (∃ s', Arm64.Step Arm64.Program.pureMem s s') ∧
    (∀ s', Arm64.Step Arm64.Program.pureMem s s' →
      ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) := by
  have hwrap : Arm64.wrapSvcState s sRaw = sRaw := wrapSvcState_eq_of_keepsFrozen hkf htpidr
  refine ⟨hrun,
    ⟨{ sRaw with sve := s.sve }, (step_pureMem_svc_iff hrun hfetch).mpr
      ⟨sRaw, s.sve, (hsvc sRaw).mpr rfl, rfl, by rw [hwrap]⟩⟩, ?_⟩
  intro s' hstep
  obtain ⟨sr, sve', hsr, _, rfl⟩ := (step_pureMem_svc_iff hrun hfetch).mp hstep
  have hsr_eq : sr = sRaw := (hsvc sr).mp hsr
  subst hsr_eq
  rw [hwrap]
  exact ⟨ρ, hag'.setSve sve', hkf⟩

private theorem step_of_evalSvcRel_det_guarded {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s sRaw : Arm64.State}
    (hrun : s.status = .Running)
    (hfetch : Arm64.Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16))
    (hsvc : ∀ sr, Arm64.Syscall.standard s sr ↔ sr = sRaw)
    (hag' : ps'.Agrees ρ sRaw)
    (hkf : s.mem.KeepsFrozen sRaw.mem)
    (htpidr : sRaw.tpidrEl0 = s.tpidrEl0)
    (hgs : ps'.guardedStatic = ps.guardedStatic)
    (hgm : GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem sRaw.mem) :
    s.status = .Running ∧
    (∃ s', Arm64.Step Arm64.Program.pureMem s s') ∧
    (∀ s', Arm64.Step Arm64.Program.pureMem s s' →
      ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) := by
  have hwrap : Arm64.wrapSvcState s sRaw = sRaw := wrapSvcState_eq_of_keepsFrozen hkf htpidr
  refine ⟨hrun,
    ⟨{ sRaw with sve := s.sve }, (step_pureMem_svc_iff hrun hfetch).mpr
      ⟨sRaw, s.sve, (hsvc sRaw).mpr rfl, rfl, by rw [hwrap]⟩⟩, ?_⟩
  intro s' hstep
  obtain ⟨sr, sve', hsr, _, rfl⟩ := (step_pureMem_svc_iff hrun hfetch).mp hstep
  have hsr_eq : sr = sRaw := (hsvc sr).mp hsr
  subst hsr_eq
  rw [hwrap]
  exact ⟨ρ, hag'.setSve sve', hkf, hgs, hgm⟩

/-! ### `Arm64PartialFastState` Field Update Preservation Helpers -/

private theorem readReg32_eq_of_low32Conc {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {r : Arm64.Reg}
    (hc : regTagLow32Conc (ps.getGprTag r) = true) :
    s.readReg32 r = ps.fs.readReg32 r := by
  have hag := h.readReg64_agrees r
  unfold Arm64.CpuState.readReg32 Arm64FastState.readReg32
  cases ht : ps.getGprTag r with
  | conc =>
    rw [ht] at hag
    exact congrArg (BitVec.truncate 32) hag
  | bytes bs =>
    rw [ht] at hag hc
    simp only [regTagLow32Conc, Bool.and_eq_true, ByteTag.isConc_iff] at hc
    obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hc
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbyte : i / 8 < 4 := by omega
    have hbi : bs.get (i / 8) = .conc := by
      have hc4 : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
      rcases hc4 with h0 | h1 | h2 | h3
      · rw [h0]; exact hb0
      · rw [h1]; exact hb1
      · rw [h2]; exact hb2
      · rw [h3]; exact hb3
    have hba := hag (i / 8) (by omega)
    rw [hbi] at hba
    have hbit := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) hba
    have hdiv : 8 * (i / 8) + i % 8 = i := by omega
    simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, hdiv] at hbit ⊢
    exact hbit
  | unknown => rw [ht] at hc; cases hc
  | relPtr _ _ => rw [ht] at hc; cases hc
  | negRelPtr _ _ => rw [ht] at hc; cases hc

private theorem isRunningStatus_eq_true_iff (st : AsmCore.ExecStatus) :
    isRunningStatus st = true ↔ st = .Running := by
  cases st <;> simp [isRunningStatus]

private theorem resolvedAddr_realEa_add_le_userVaLimit {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} (h : ps.Agrees ρ s)
    {len : Nat} {ra : ResolvedAddr} (hval : ps.ResolvedAddrValid len ra) :
    (ra.realEa ρ).toNat + len ≤ Arm64.USER_VA_LIMIT := by
  cases ra with
  | static a => exact hval.2
  | rel id off sa =>
    rcases hval with ⟨_, r, hlu, hact, hbound⟩
    obtain ⟨hmem, hid⟩ := lookupMmapRegion_mem hlu
    subst hid
    have hrb := h.placementOk.2.2.2.2.1 r hmem hact
    have hlim := h.placementOk.2.2.2.1
    dsimp only [ResolvedAddr.realEa]
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by unfold Arm64.USER_VA_LIMIT at hrb; omega)]
    omega

private theorem psWithFs_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {newFs : FastFs} {osFs : AsmCore.FsState}
    (hfs : newFs.Agrees osFs) :
    (psWithFs ps newFs).Agrees ρ (s.setFs osFs) := by
  simp only [psWithFs, Arm64FastState.withFs, FastFs.withForced_eq]
  exact { h with fs := hfs }

private theorem psAppendTrace_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) (evs : List AsmCore.TraceEvent) :
    (psAppendTrace ps evs).Agrees ρ (s.appendTrace evs) := by
  simp only [psAppendTrace, Arm64FastState.appendTrace, forceListSpine_eq]
  exact { h with trace := by dsimp only [Arm64.CpuState.appendTrace, AsmCore.LinuxOsState.appendTrace]; rw [h.trace] }

private theorem psWithBrk_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) (newBrk : BitVec 64)
    (hbounds : ps.fs.brkStart.toNat ≤ newBrk.toNat ∧ newBrk.toNat ≤ ps.staticLoEnd) :
    (psWithBrk ps newBrk).Agrees ρ (s.setBrk newBrk) := by
  simp only [psWithBrk, Arm64FastState.withBrk, forceBv64_eq]
  exact { h with brk := rfl, brkBounds := hbounds }

private theorem psWithPhysMemAvail_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) (n : Nat) :
    (psWithPhysMemAvail ps n).Agrees ρ (s.setPhysMemAvail n) := by
  simp only [psWithPhysMemAvail, Arm64FastState.withPhysMemAvail, forceNat_eq]
  exact { h with physMemAvail := rfl }

private theorem agrees_rlimitAsExceeded_false {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) (n : Nat) :
    s.os.rlimitAsExceeded n = false := by
  unfold AsmCore.LinuxOsState.rlimitAsExceeded
  rw [h.sigInv.2.2]

private theorem agrees_rlimitDataExceeded_false {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) (n : Nat) :
    s.os.rlimitDataExceeded n = false := by
  unfold AsmCore.LinuxOsState.rlimitDataExceeded
  rw [h.sigInv.2.2]

private theorem agrees_checkBrkDataRlimit_false {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) (a : BitVec 64) :
    s.os.checkBrkDataRlimit a = false := by
  unfold AsmCore.LinuxOsState.checkBrkDataRlimit
  rw [h.sigInv.2.2]

private theorem agrees_rlimFsize_none {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) :
    s.os.rlimits.rlimFsize = none := by
  rw [h.sigInv.2.2]

private theorem agrees_setVmAccounting {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) (totalVm dataVm : Nat) :
    ps.Agrees ρ { s with os := s.os.setVmAccounting totalVm dataVm } :=
  { h with }

private theorem agrees_setVmAndClearStack {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) (totalVm dataVm : Nat) (base : BitVec 64) (len : Nat) :
    ps.Agrees ρ { s with os := (s.os.setVmAccounting totalVm dataVm).clearStackRange base len } :=
  { h with }

private theorem applySyscallResult_retVal_eq (s : Arm64.State) (m' : AsmCore.Memory)
    (os' : AsmCore.LinuxOsState) (v : BitVec 64) :
    Arm64.applySyscallResult s (AsmCore.SyscallResult.retVal m' os' v) =
      (({ s with mem := m', os := os' }).writeReg64 .x0 v).advancePC := rfl

private theorem retSyscallConc_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) (v : BitVec 64) :
    (retSyscallConc ps v).Agrees ρ ((s.writeReg64 .x0 v).advancePC) :=
  Arm64PartialFastState.advancePc_agrees (Arm64PartialFastState.setReg64Conc_agrees h .x0 v)

private theorem retSyscallTag_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {sv av : BitVec 64} {tag : RegTag}
    (htag : tag.agrees ρ sv av) (hids : tag.idsLt ps.nextMmapId) :
    (retSyscallTag ps sv tag).Agrees ρ ((s.writeReg64 .x0 av).advancePC) :=
  Arm64PartialFastState.advancePc_agrees
    (Arm64PartialFastState.setReg64_agrees h .x0 htag hids (fun hc => nomatch hc))

private theorem applySyscallResult_retVal_same_eq (s : Arm64.State) (v : BitVec 64) :
    Arm64.applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os v) =
      (s.writeReg64 .x0 v).advancePC := rfl

private theorem applySyscallResult_oom_same_eq (s : Arm64.State) :
    Arm64.applySyscallResult s (AsmCore.SyscallResult.oom s.mem s.os) =
      s.setStatus .OutOfMemory := rfl

private theorem applySyscallResult_halt_exited_eq (s : Arm64.State) (code : BitVec 64) :
    Arm64.applySyscallResult s (AsmCore.SyscallResult.halt s.mem s.os (.Exited code)) =
      s.setStatus (.Exited code) := rfl

/-! ### `Arm64.Syscall.standard` Table-Dispatch Lemmas -/

private theorem standard_dispatch_read {s s' : Arm64.State} (h : s.readReg64 .x8 = Arm64.SYS_READ) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execRead s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.SYS_READ, h, Arm64.SvcRel.ofFn]

private theorem standard_dispatch_write {s s' : Arm64.State} (h : s.readReg64 .x8 = Arm64.SYS_WRITE) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execWrite s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.SYS_READ, Arm64.SYS_WRITE, h, Arm64.SvcRel.ofFn]

private theorem standard_dispatch_writev {s s' : Arm64.State} (h : s.readReg64 .x8 = Arm64.SYS_WRITEV) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execWritev s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV,
    h, Arm64.SvcRel.ofFn]

private theorem standard_dispatch_exit {s s' : Arm64.State} (h : s.readReg64 .x8 = Arm64.SYS_EXIT) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execExit s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV,
    Arm64.SYS_EXIT, h, Arm64.SvcRel.ofFn]

private theorem standard_dispatch_exit_group {s s' : Arm64.State}
    (h : s.readReg64 .x8 = Arm64.SYS_EXIT_GROUP) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execExit s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV,
    Arm64.SYS_EXIT, Arm64.SYS_EXIT_GROUP, h, Arm64.SvcRel.ofFn]

private theorem standard_dispatch_fcntl {s s' : Arm64.State} (h : s.readReg64 .x8 = Arm64.SYS_FCNTL) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execFcntl s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.Syscall.fileIoOnlyTable,
    Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV, Arm64.SYS_EXIT,
    Arm64.SYS_EXIT_GROUP, Arm64.SYS_FCNTL, h, Arm64.SvcRel.ofFn]

private theorem standard_dispatch_ioctl {s s' : Arm64.State} (h : s.readReg64 .x8 = Arm64.SYS_IOCTL) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execIoctl s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.Syscall.fileIoOnlyTable,
    Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV, Arm64.SYS_EXIT,
    Arm64.SYS_EXIT_GROUP, Arm64.SYS_FCNTL, Arm64.SYS_IOCTL, h, Arm64.SvcRel.ofFn]

private theorem standard_dispatch_openat {s s' : Arm64.State} (h : s.readReg64 .x8 = Arm64.SYS_OPENAT) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execOpenat s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.Syscall.fileIoOnlyTable,
    Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV, Arm64.SYS_EXIT,
    Arm64.SYS_EXIT_GROUP, Arm64.SYS_FCNTL, Arm64.SYS_IOCTL, Arm64.SYS_OPENAT, h, Arm64.SvcRel.ofFn]

private theorem standard_dispatch_close {s s' : Arm64.State} (h : s.readReg64 .x8 = Arm64.SYS_CLOSE) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execClose s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.Syscall.fileIoOnlyTable,
    Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV, Arm64.SYS_EXIT,
    Arm64.SYS_EXIT_GROUP, Arm64.SYS_FCNTL, Arm64.SYS_IOCTL, Arm64.SYS_OPENAT, Arm64.SYS_CLOSE,
    h, Arm64.SvcRel.ofFn]

private theorem standard_dispatch_lseek {s s' : Arm64.State} (h : s.readReg64 .x8 = Arm64.SYS_LSEEK) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execLseek s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.Syscall.fileIoOnlyTable,
    Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV, Arm64.SYS_EXIT,
    Arm64.SYS_EXIT_GROUP, Arm64.SYS_FCNTL, Arm64.SYS_IOCTL, Arm64.SYS_OPENAT, Arm64.SYS_CLOSE,
    Arm64.SYS_LSEEK, h, Arm64.SvcRel.ofFn]

private theorem standard_dispatch_fstat {s s' : Arm64.State} (h : s.readReg64 .x8 = Arm64.SYS_FSTAT) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execFstat s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.Syscall.fileIoOnlyTable,
    Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV, Arm64.SYS_EXIT,
    Arm64.SYS_EXIT_GROUP, Arm64.SYS_FCNTL, Arm64.SYS_IOCTL, Arm64.SYS_OPENAT, Arm64.SYS_CLOSE,
    Arm64.SYS_LSEEK, Arm64.SYS_PREAD64, Arm64.SYS_FSTAT, h, Arm64.SvcRel.ofFn]

private theorem standard_dispatch_brk {s s' : Arm64.State} (h : s.readReg64 .x8 = Arm64.SYS_BRK) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execBrk s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.Syscall.fileIoOnlyTable, Arm64.Syscall.pollTable,
    Arm64.Syscall.allocTable, Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV,
    Arm64.SYS_EXIT, Arm64.SYS_EXIT_GROUP, Arm64.SYS_FCNTL, Arm64.SYS_IOCTL, Arm64.SYS_OPENAT,
    Arm64.SYS_CLOSE, Arm64.SYS_LSEEK, Arm64.SYS_PREAD64, Arm64.SYS_FSTAT, Arm64.SYS_PPOLL,
    Arm64.SYS_BRK, h, Arm64.SvcRel.ofFn]

private theorem standard_dispatch_munmap {s s' : Arm64.State} (h : s.readReg64 .x8 = Arm64.SYS_MUNMAP) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execMunmap s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.Syscall.fileIoOnlyTable, Arm64.Syscall.pollTable,
    Arm64.Syscall.allocTable, Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV,
    Arm64.SYS_EXIT, Arm64.SYS_EXIT_GROUP, Arm64.SYS_FCNTL, Arm64.SYS_IOCTL, Arm64.SYS_OPENAT,
    Arm64.SYS_CLOSE, Arm64.SYS_LSEEK, Arm64.SYS_PREAD64, Arm64.SYS_FSTAT, Arm64.SYS_PPOLL,
    Arm64.SYS_BRK, Arm64.SYS_MUNMAP, h, Arm64.SvcRel.ofFn]

private theorem standard_dispatch_mmap {s s' : Arm64.State} (h : s.readReg64 .x8 = Arm64.SYS_MMAP) :
    Arm64.Syscall.standard s s' ↔ Arm64.execMmapRel s s' := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.Syscall.fileIoOnlyTable, Arm64.Syscall.pollTable,
    Arm64.Syscall.allocTable, Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV,
    Arm64.SYS_EXIT, Arm64.SYS_EXIT_GROUP, Arm64.SYS_FCNTL, Arm64.SYS_IOCTL, Arm64.SYS_OPENAT,
    Arm64.SYS_CLOSE, Arm64.SYS_LSEEK, Arm64.SYS_PREAD64, Arm64.SYS_FSTAT, Arm64.SYS_PPOLL,
    Arm64.SYS_BRK, Arm64.SYS_MUNMAP, Arm64.SYS_MREMAP, Arm64.SYS_MMAP, h]

private theorem standard_dispatch_mprotect {s s' : Arm64.State}
    (h : s.readReg64 .x8 = Arm64.SYS_MPROTECT) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execMprotect s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.Syscall.fileIoOnlyTable, Arm64.Syscall.pollTable,
    Arm64.Syscall.allocTable, Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV,
    Arm64.SYS_EXIT, Arm64.SYS_EXIT_GROUP, Arm64.SYS_FCNTL, Arm64.SYS_IOCTL, Arm64.SYS_OPENAT,
    Arm64.SYS_CLOSE, Arm64.SYS_LSEEK, Arm64.SYS_PREAD64, Arm64.SYS_FSTAT, Arm64.SYS_PPOLL,
    Arm64.SYS_BRK, Arm64.SYS_MUNMAP, Arm64.SYS_MREMAP, Arm64.SYS_MMAP, Arm64.SYS_MPROTECT,
    h, Arm64.SvcRel.ofFn]

private theorem standard_dispatch_madvise {s s' : Arm64.State}
    (h : s.readReg64 .x8 = Arm64.SYS_MADVISE) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execMadvise s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.Syscall.fileIoOnlyTable, Arm64.Syscall.pollTable,
    Arm64.Syscall.allocTable, Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV,
    Arm64.SYS_EXIT, Arm64.SYS_EXIT_GROUP, Arm64.SYS_FCNTL, Arm64.SYS_IOCTL, Arm64.SYS_OPENAT,
    Arm64.SYS_CLOSE, Arm64.SYS_LSEEK, Arm64.SYS_PREAD64, Arm64.SYS_FSTAT, Arm64.SYS_PPOLL,
    Arm64.SYS_BRK, Arm64.SYS_MUNMAP, Arm64.SYS_MREMAP, Arm64.SYS_MMAP, Arm64.SYS_MPROTECT,
    Arm64.SYS_MADVISE, h, Arm64.SvcRel.ofFn]

private theorem standard_dispatch_set_tid_address {s s' : Arm64.State}
    (h : s.readReg64 .x8 = Arm64.SYS_SET_TID_ADDRESS) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execSetTidAddress s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.Syscall.fileIoOnlyTable, Arm64.Syscall.pollTable,
    Arm64.Syscall.allocTable, Arm64.Syscall.signalsTable, Arm64.Syscall.timeTable,
    Arm64.Syscall.randomTable, Arm64.Syscall.miscTable,
    Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV, Arm64.SYS_EXIT,
    Arm64.SYS_EXIT_GROUP, Arm64.SYS_FCNTL, Arm64.SYS_IOCTL, Arm64.SYS_OPENAT, Arm64.SYS_CLOSE,
    Arm64.SYS_LSEEK, Arm64.SYS_PREAD64, Arm64.SYS_FSTAT, Arm64.SYS_PPOLL, Arm64.SYS_BRK,
    Arm64.SYS_MUNMAP, Arm64.SYS_MREMAP, Arm64.SYS_MMAP, Arm64.SYS_MPROTECT, Arm64.SYS_MADVISE,
    Arm64.SYS_TKILL, Arm64.SYS_TGKILL, Arm64.SYS_SIGALTSTACK, Arm64.SYS_RT_SIGACTION,
    Arm64.SYS_RT_SIGPROCMASK, Arm64.SYS_CLOCK_GETTIME, Arm64.SYS_GETRANDOM,
    Arm64.SYS_SET_TID_ADDRESS, h, Arm64.SvcRel.ofFn]

private theorem standard_dispatch_getpid {s s' : Arm64.State}
    (h : s.readReg64 .x8 = Arm64.SYS_GETPID) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execGetpid s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.Syscall.fileIoOnlyTable, Arm64.Syscall.pollTable,
    Arm64.Syscall.allocTable, Arm64.Syscall.signalsTable, Arm64.Syscall.timeTable,
    Arm64.Syscall.randomTable, Arm64.Syscall.miscTable,
    Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV, Arm64.SYS_EXIT,
    Arm64.SYS_EXIT_GROUP, Arm64.SYS_FCNTL, Arm64.SYS_IOCTL, Arm64.SYS_OPENAT, Arm64.SYS_CLOSE,
    Arm64.SYS_LSEEK, Arm64.SYS_PREAD64, Arm64.SYS_FSTAT, Arm64.SYS_PPOLL, Arm64.SYS_BRK,
    Arm64.SYS_MUNMAP, Arm64.SYS_MREMAP, Arm64.SYS_MMAP, Arm64.SYS_MPROTECT, Arm64.SYS_MADVISE,
    Arm64.SYS_TKILL, Arm64.SYS_TGKILL, Arm64.SYS_SIGALTSTACK, Arm64.SYS_RT_SIGACTION,
    Arm64.SYS_RT_SIGPROCMASK, Arm64.SYS_CLOCK_GETTIME, Arm64.SYS_GETRANDOM,
    Arm64.SYS_SET_TID_ADDRESS, Arm64.SYS_FUTEX, Arm64.SYS_SCHED_GETAFFINITY, Arm64.SYS_GETPID,
    h, Arm64.SvcRel.ofFn]

private theorem standard_dispatch_gettid {s s' : Arm64.State}
    (h : s.readReg64 .x8 = Arm64.SYS_GETTID) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execGetpid s := by
  simp [Arm64.Syscall.standard, Arm64.Syscall.dispatch, Arm64.Syscall.standardTable,
    Arm64.Syscall.stdioTable, Arm64.Syscall.fileIoOnlyTable, Arm64.Syscall.pollTable,
    Arm64.Syscall.allocTable, Arm64.Syscall.signalsTable, Arm64.Syscall.timeTable,
    Arm64.Syscall.randomTable, Arm64.Syscall.miscTable,
    Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_READV, Arm64.SYS_WRITEV, Arm64.SYS_EXIT,
    Arm64.SYS_EXIT_GROUP, Arm64.SYS_FCNTL, Arm64.SYS_IOCTL, Arm64.SYS_OPENAT, Arm64.SYS_CLOSE,
    Arm64.SYS_LSEEK, Arm64.SYS_PREAD64, Arm64.SYS_FSTAT, Arm64.SYS_PPOLL, Arm64.SYS_BRK,
    Arm64.SYS_MUNMAP, Arm64.SYS_MREMAP, Arm64.SYS_MMAP, Arm64.SYS_MPROTECT, Arm64.SYS_MADVISE,
    Arm64.SYS_TKILL, Arm64.SYS_TGKILL, Arm64.SYS_SIGALTSTACK, Arm64.SYS_RT_SIGACTION,
    Arm64.SYS_RT_SIGPROCMASK, Arm64.SYS_CLOCK_GETTIME, Arm64.SYS_GETRANDOM,
    Arm64.SYS_SET_TID_ADDRESS, Arm64.SYS_FUTEX, Arm64.SYS_SCHED_GETAFFINITY, Arm64.SYS_GETPID,
    Arm64.SYS_GETTID, h, Arm64.SvcRel.ofFn]

/-! ## 6. Virtual Memory Agreement Primitives (Static & Relocatable) -/

private theorem not_inActiveMmap_of_shadow_mapped {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} (h : ps.Agrees ρ s)
    {a : BitVec 64} (hmap : (ps.fs.mem.perm a).mapped = true) :
    ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a := by
  intro r hr ⟨hact, hlo, hhi⟩
  have hnone := h.relDisjointStatic r hr hact (a.toNat - (ρ r.id).toNat) (by omega)
  rw [bv64_add_sub_toNat hlo] at hnone
  rw [hnone] at hmap
  cases hmap

private theorem static_range_not_inActiveMmap {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} (h : ps.Agrees ρ s)
    {addr : BitVec 64} {len : Nat}
    (hsafe : noActiveMmaps ps.mmaps = true ∨ ps.fs.mem.fastAllMapped addr len = true) :
    ∀ k < len, ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r (addr + BitVec.ofNat 64 k) := by
  rcases hsafe with hno | hall
  · intro k _ r hr hin
    have hf := (noActiveMmaps_iff ps.mmaps).mp hno r hr
    exact Bool.noConfusion (hf.symm.trans hin.1)
  · rw [FastMem.fastAllMapped_eq h.permSound, allPerm_iff_forall] at hall
    intro k hk
    apply not_inActiveMmap_of_shadow_mapped h
    rw [FastMem.perm_eq]
    exact hall k hk

private theorem static_range_perm_vmMeta_eq {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} (h : ps.Agrees ρ s)
    {addr : BitVec 64} {len : Nat}
    (hlim : addr.toNat + len ≤ Arm64.USER_VA_LIMIT)
    (hsafe : noActiveMmaps ps.mmaps = true ∨ ps.fs.mem.fastAllMapped addr len = true) :
    ∀ k < len,
      s.mem.perm (addr + BitVec.ofNat 64 k) = ps.fs.mem.toMem.perm (addr + BitVec.ofNat 64 k) ∧
      s.mem.vmMeta (addr + BitVec.ofNat 64 k) = ps.fs.mem.toMem.vmMeta (addr + BitVec.ofNat 64 k) := by
  have hno := static_range_not_inActiveMmap h hsafe
  intro k hk
  have hlt64 : addr.toNat + k < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT at hlim; omega
  have hva : (addr + BitVec.ofNat 64 k).toNat < Arm64.USER_VA_LIMIT := by
    rw [bv64_add_ofNat_toNat hlt64]; omega
  obtain ⟨hp, hv, _⟩ := h.staticMem _ hva (hno k hk)
  rw [FastMem.perm_eq] at hp
  rw [FastMem.vmMeta_eq] at hv
  exact ⟨hp, hv⟩

private theorem static_range_fastQueries_eq {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} (h : ps.Agrees ρ s)
    {addr : BitVec 64} {len : Nat}
    (hlim : addr.toNat + len ≤ Arm64.USER_VA_LIMIT)
    (hsafe : noActiveMmaps ps.mmaps = true ∨ ps.fs.mem.fastAllMapped addr len = true) :
    (∀ p, ps.fs.mem.fastAllPerm p addr len = s.mem.allPerm p addr len) ∧
    ps.fs.mem.fastAllNonFrozen addr len = s.mem.allPerm (fun p => !p.frozen) addr len ∧
    ps.fs.mem.fastAllMapped addr len = s.mem.allPerm (·.mapped) addr len ∧
    ps.fs.mem.fastAllRx addr len = s.mem.allPerm (· == some AsmCore.Perm.rx) addr len ∧
    ps.fs.mem.fastCanMap addr len = s.mem.canMap addr len ∧
    ps.fs.mem.fastCountRw addr len = s.mem.countRw addr len ∧
    ps.fs.mem.fastAllAnon addr len = s.mem.allAnon addr len := by
  have hpt := static_range_perm_vmMeta_eq h hlim hsafe
  have hall : ∀ p, ps.fs.mem.fastAllPerm p addr len = s.mem.allPerm p addr len := fun p => by
    rw [FastMem.fastAllPerm_eq h.permSound]
    exact allPerm_congr fun k hk => (hpt k hk).1.symm
  refine ⟨hall, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [FastMem.fastAllNonFrozen_eq h.permSound]
    exact allPerm_congr fun k hk => (hpt k hk).1.symm
  · rw [FastMem.fastAllMapped_eq h.permSound]
    exact allPerm_congr fun k hk => (hpt k hk).1.symm
  · rw [FastMem.fastAllRx_eq h.permSound]
    exact allPerm_congr fun k hk => (hpt k hk).1.symm
  · rw [FastMem.fastCanMap_eq h.permSound]
    exact allPerm_congr fun k hk => (hpt k hk).1.symm
  · rw [FastMem.fastCountRw_eq h.permSound]
    exact countPerm_congr fun k hk => (hpt k hk).1.symm
  · rw [FastMem.fastAllAnon_eq h.permSound]
    exact allAnon_congr fun k hk => (hpt k hk).2.symm

private theorem rel_subrange_perm_vmMeta_eq {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} (h : ps.Agrees ρ s)
    {r : MmapRegion} (hmem : r ∈ ps.mmaps) (hact : r.active = true)
    {off : BitVec 64} {len : Nat} (hle : off.toNat + len ≤ r.len) :
    ∀ k < len,
      s.mem.perm ((ρ r.id + off) + BitVec.ofNat 64 k) =
        ps.fs.mem.toMem.perm ((r.shadowBase + off) + BitVec.ofNat 64 k) ∧
      s.mem.vmMeta ((ρ r.id + off) + BitVec.ofNat 64 k) =
        ps.fs.mem.toMem.vmMeta ((r.shadowBase + off) + BitVec.ofNat 64 k) := by
  intro k hk
  have hoff : off.toNat + k < r.len := by omega
  obtain ⟨hp, hv, _⟩ := h.mmapMem r hmem hact (off.toNat + k) hoff
  rw [FastMem.perm_eq] at hp
  rw [FastMem.vmMeta_eq] at hv
  simpa only [bv64_add_add_ofNat] using And.intro hp hv

private theorem rel_subrange_fastQueries_eq {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} (h : ps.Agrees ρ s)
    {r : MmapRegion} (hmem : r ∈ ps.mmaps) (hact : r.active = true)
    {off : BitVec 64} {len : Nat} (hle : off.toNat + len ≤ r.len) :
    ps.fs.mem.fastAllNonFrozen (r.shadowBase + off) len =
      s.mem.allPerm (fun p => !p.frozen) (ρ r.id + off) len ∧
    ps.fs.mem.fastAllMapped (r.shadowBase + off) len =
      s.mem.allPerm (·.mapped) (ρ r.id + off) len ∧
    ps.fs.mem.fastAllRx (r.shadowBase + off) len =
      s.mem.allPerm (· == some AsmCore.Perm.rx) (ρ r.id + off) len ∧
    ps.fs.mem.fastCountRw (r.shadowBase + off) len =
      s.mem.countRw (ρ r.id + off) len ∧
    ps.fs.mem.fastAllAnon (r.shadowBase + off) len =
      s.mem.allAnon (ρ r.id + off) len := by
  have hpt := rel_subrange_perm_vmMeta_eq h hmem hact hle
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [FastMem.fastAllNonFrozen_eq h.permSound]
    exact allPerm_congr fun k hk => (hpt k hk).1.symm
  · rw [FastMem.fastAllMapped_eq h.permSound]
    exact allPerm_congr fun k hk => (hpt k hk).1.symm
  · rw [FastMem.fastAllRx_eq h.permSound]
    exact allPerm_congr fun k hk => (hpt k hk).1.symm
  · rw [FastMem.fastCountRw_eq h.permSound]
    exact countPerm_congr fun k hk => (hpt k hk).1.symm
  · rw [FastMem.fastAllAnon_eq h.permSound]
    exact allAnon_congr fun k hk => (hpt k hk).2.symm

private theorem rel_subrange_allMapped_true {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} (h : ps.Agrees ρ s)
    {r : MmapRegion} (hmem : r ∈ ps.mmaps) (hact : r.active = true)
    {off : BitVec 64} {len : Nat} (hle : off.toNat + len ≤ r.len) :
    s.mem.allPerm (·.mapped) (ρ r.id + off) len = true := by
  rw [allPerm_iff_forall]
  intro k hk
  have hoff : off.toNat + k < r.len := by omega
  have hpt := (h.mmapMem r hmem hact (off.toNat + k) hoff).1
  have hmp := h.shadowMapped r hmem hact (off.toNat + k) hoff
  simpa only [bv64_add_add_ofNat, hpt] using hmp

/-! ### Static VMA Operation Agreement (`unmapNonFrozen`, `mapZero`, `setPermNonFrozen`, `zeroNonFrozen`) -/

private theorem shadowBase_add_lt_ge_base {r : MmapRegion} (hv : r.Valid) {off : Nat}
    (hoff : off < r.len) :
    SHADOW_MMAP_BASE ≤ (r.shadowBase + BitVec.ofNat 64 off).toNat := by
  have hmax := hv.2.2.2
  rw [MmapRegion.shadowBase, shadowBaseOfId_add_toNat hv.1 (by omega)]
  have := shadowBaseOfId_ge_base hv.1; omega

private theorem shadowBase_add_disjoint_of_ne {r1 : MmapRegion} {id2 : Nat}
    (hv1 : r1.Valid) (hid2 : id2 < MAX_MMAP_REGIONS) (hne : r1.id ≠ id2)
    {off1 : Nat} (h1 : off1 < r1.len) {off2 : BitVec 64} {sz2 : Nat}
    (h2 : off2.toNat + sz2 ≤ MAX_MMAP_LEN)
    (hshWrap : (shadowBaseOfId id2 + off2).toNat + sz2 ≤ 2 ^ 64) :
    ¬ ((r1.shadowBase + BitVec.ofNat 64 off1 - (shadowBaseOfId id2 + off2)).toNat < sz2) := by
  intro hlt
  have hrng := (sub_lt_iff_bounds hshWrap).mp hlt
  have hm1 := hv1.2.2.2
  dsimp only [MmapRegion.shadowBase] at hrng
  rw [shadowBaseOfId_add_toNat hv1.1 (by omega), shadowBaseOfId_add_bv_toNat hid2 (by omega)] at hrng
  let off2' := (shadowBaseOfId r1.id).toNat + off1 - (shadowBaseOfId id2).toNat
  have hle2 : off2' ≤ MAX_MMAP_LEN := by dsimp only [off2']; omega
  have heq : (shadowBaseOfId r1.id).toNat + off1 = (shadowBaseOfId id2).toNat + off2' := by
    dsimp only [off2']; omega
  exact shadowBaseOfId_disjoint hv1.1 hid2 (by omega) hle2 hne heq

/-- General agreement transfer for a static VMA transformation on `[addr, addr + len) ⊆ [0, USER_VA_LIMIT)`
    that leaves bytes outside `[addr, addr + len)` unchanged and never collides with any active `mmap`. -/
private theorem agrees_static_vma_unmap {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {addr : BitVec 64} {len : Nat}
    (hlim : addr.toNat + len ≤ Arm64.USER_VA_LIMIT)
    (hsafe : noActiveMmaps ps.mmaps = true ∨ ps.fs.mem.fastAllMapped addr len = true)
    (hnfrz : ps.fs.mem.fastAllNonFrozen addr len = true) :
    let fm' := ps.fs.mem.unmapNonFrozen addr len
    let mt' := ps.memTags.clearRange addr len
    let m' := s.mem.unmapNonFrozen addr len
    (psWithMemTags ps fm' mt').Agrees ρ (s.setMem m') ∧ s.mem.KeepsFrozen m' := by
  have hwrap : addr.toNat + len ≤ 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT at hlim; omega
  have hkf : s.mem.KeepsFrozen (s.mem.unmapNonFrozen addr len) :=
    keepsFrozen_unmapNonFrozen s.mem addr len
  have hno_rng := static_range_not_inActiveMmap h hsafe
  have hnfrz_fm : ∀ k < len, (!(ps.fs.mem.perm (addr + BitVec.ofNat 64 k)).frozen) = true := by
    rw [FastMem.fastAllNonFrozen_eq h.permSound, allPerm_iff_forall] at hnfrz
    intro k hk; rw [FastMem.perm_eq]; exact hnfrz k hk
  have hsh_cells : ∀ a : BitVec 64, (ps.fs.mem.unmapNonFrozen addr len).toMem.cells a =
      if (a - addr).toNat < len && !(ps.fs.mem.toMem.perm a).frozen then none
      else ps.fs.mem.toMem.cells a := fun a => by
    rw [FastMem.toMem_unmapNonFrozen]; rfl
  have hin_not_active : ∀ a : BitVec 64, (a - addr).toNat < len →
      ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a := by
    intro a ha
    have hr := (sub_lt_iff_bounds hwrap).mp ha
    have ha_eq : addr + BitVec.ofNat 64 (a.toNat - addr.toNat) = a := bv64_add_sub_toNat hr.1
    rw [← ha_eq]; exact hno_rng (a.toNat - addr.toNat) (by omega)
  have hnot_in_shadow : ∀ a : BitVec 64, SHADOW_MMAP_BASE ≤ a.toNat → ¬ ((a - addr).toNat < len) := by
    intro a ha hlt
    have hr := (sub_lt_iff_bounds hwrap).mp hlt
    have := userVaLimit_le_shadowBase; omega
  refine ⟨?_, hkf⟩
  simp only [psWithMemTags, PartialMemTags.force_eq, Arm64FastState.withMem]
  refine
    { status := h.status, pc := h.pc, sp := h.sp, tpidrEl0 := h.tpidrEl0, dit := h.dit,
      exclFails := h.exclFails, pstate := h.pstate, fpsr := h.fpsr, gprs := h.gprs,
      vregs := h.vregs, fs := h.fs, brkStart := h.brkStart, brk := h.brk,
      physMemAvail := h.physMemAvail, trace := h.trace, sigActions := h.sigActions,
      sigAltStack := h.sigAltStack, sigMask := h.sigMask, sigPending := h.sigPending,
      sigInv := h.sigInv
      userVa := fun a hm => by
        dsimp only [Arm64.CpuState.setMem] at hm
        by_cases hc : ((a - addr).toNat < len && !(s.mem.perm a).frozen) = true
        · have hcn : (s.mem.unmapNonFrozen addr len).cells a = none := by
            rw [unmapNonFrozen_cells_eq]; simp only [hc, ↓reduceIte]
          rw [perm_of_cells_none hcn] at hm; cases hm
        · have hce : (s.mem.unmapNonFrozen addr len).cells a = s.mem.cells a := by
            rw [unmapNonFrozen_cells_eq]; simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
          rw [perm_of_cells_eq hce] at hm; exact h.userVa a hm
      mmapsWf := h.mmapsWf, placementOk := h.placementOk, mmapIdsLt := h.mmapIdsLt,
      nextMmapIdLe := h.nextMmapIdLe, gprTagsIdsLt := h.gprTagsIdsLt,
      vregTagsIdsLt := h.vregTagsIdsLt,
      memTagsIdsLt := PartialMemTags.idsLt_clearRange addr len h.memTagsIdsLt
      staticMem := fun a hva hno => ?_
      mmapMem := fun r hr hact off hoff => ?_
      relDisjointStatic := fun r hr hact off hoff => ?_
      shadowMapped := fun r hr hact off hoff => ?_
      gapUnmapped := fun a hlo hhi hno => by
        dsimp only [Arm64.CpuState.setMem]
        rw [unmapNonFrozen_cells_eq]
        split
        · rfl
        · exact h.gapUnmapped a hlo hhi hno
      shadowGapUnmapped := fun a hlo hhi => by
        dsimp only
        by_cases hc : ((a - addr).toNat < len && !(ps.fs.mem.toMem.perm a).frozen) = true
        · have hcn : (ps.fs.mem.unmapNonFrozen addr len).toMem.cells a = none := by
            rw [hsh_cells a]; simp only [hc, ↓reduceIte]
          rw [FastMem.perm_eq]; exact perm_of_cells_none hcn
        · have hce : (ps.fs.mem.unmapNonFrozen addr len).toMem.cells a = ps.fs.mem.toMem.cells a := by
            rw [hsh_cells a]; simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
          rw [FastMem.perm_eq, perm_of_cells_eq hce, ← FastMem.perm_eq]
          exact h.shadowGapUnmapped a hlo hhi
      shadowFresh := fun a hfr => by
        dsimp only
        have hnot := hnot_in_shadow a (by omega)
        have hce : (ps.fs.mem.unmapNonFrozen addr len).toMem.cells a = ps.fs.mem.toMem.cells a := by
          rw [hsh_cells a]; simp only [decide_eq_false hnot, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [FastMem.perm_eq, perm_of_cells_eq hce, ← FastMem.perm_eq]
        exact h.shadowFresh a hfr
      permSound := FastMem.permSound_unmapNonFrozen h.permSound addr len
      noLazyFree := FastMem.noLazyFree_unmapNonFrozen h.noLazyFree addr len
      decCacheInv := DecCache.inv_of_keepsFrozen hkf h.decCacheInv
      brkBounds := h.brkBounds }
  · obtain ⟨hp0, hv0, hb0⟩ := h.staticMem a hva hno
    dsimp only [Arm64.CpuState.setMem]
    by_cases hin : (a - addr).toNat < len
    · have hr := (sub_lt_iff_bounds hwrap).mp hin
      have hnf : (!(ps.fs.mem.perm a).frozen) = true := by
        have := hnfrz_fm (a.toNat - addr.toNat) (by omega)
        rwa [bv64_add_sub_toNat hr.1] at this
      have hnf_re : (!(s.mem.perm a).frozen) = true := by rw [hp0]; exact hnf
      have hnf_sh : (!(ps.fs.mem.toMem.perm a).frozen) = true := by rw [← FastMem.perm_eq]; exact hnf
      have hc_re : (s.mem.unmapNonFrozen addr len).cells a = none := by
        rw [unmapNonFrozen_cells_eq]; simp only [decide_eq_true hin, hnf_re, Bool.and_self, ↓reduceIte]
      have hc_sh : (ps.fs.mem.unmapNonFrozen addr len).toMem.cells a = none := by
        rw [hsh_cells a]; simp only [decide_eq_true hin, hnf_sh, Bool.and_self, ↓reduceIte]
      have hp_re := perm_of_cells_none hc_re
      have hp_sh : (ps.fs.mem.unmapNonFrozen addr len).perm a = none := by
        rw [FastMem.perm_eq]; exact perm_of_cells_none hc_sh
      have hv_re := vmMeta_of_cells_none hc_re
      have hv_sh : (ps.fs.mem.unmapNonFrozen addr len).vmMeta a = none := by
        rw [FastMem.vmMeta_eq]; exact vmMeta_of_cells_none hc_sh
      exact ⟨by rw [hp_re, hp_sh], by rw [hv_re, hv_sh], fun hmp => by rw [hp_sh] at hmp; cases hmp⟩
    · have hc_re : (s.mem.unmapNonFrozen addr len).cells a = s.mem.cells a := by
        rw [unmapNonFrozen_cells_eq]; simp only [decide_eq_false hin, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hc_sh : (ps.fs.mem.unmapNonFrozen addr len).toMem.cells a = ps.fs.mem.toMem.cells a := by
        rw [hsh_cells a]; simp only [decide_eq_false hin, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hp_re := perm_of_cells_eq hc_re
      have hp_sh : (ps.fs.mem.unmapNonFrozen addr len).perm a = ps.fs.mem.perm a := by
        rw [FastMem.perm_eq, perm_of_cells_eq hc_sh, ← FastMem.perm_eq]
      have hv_re := vmMeta_of_cells_eq hc_re
      have hv_sh : (ps.fs.mem.unmapNonFrozen addr len).vmMeta a = ps.fs.mem.vmMeta a := by
        rw [FastMem.vmMeta_eq, vmMeta_of_cells_eq hc_sh, ← FastMem.vmMeta_eq]
      have hr_re := read8_of_cells_eq hc_re
      have hr_sh : (ps.fs.mem.unmapNonFrozen addr len).read8 a = ps.fs.mem.read8 a := by
        rw [FastMem.read8_eq, read8_of_cells_eq hc_sh, ← FastMem.read8_eq]
      refine ⟨by rw [hp_re, hp_sh, hp0], by rw [hv_re, hv_sh, hv0], fun hmp => ?_⟩
      rw [hp_sh] at hmp
      rw [PartialMemTags.get_clearRange, show inAddrRange addr len a = false from
        Bool.eq_false_iff.mpr fun hc => hin ((inAddrRange_iff ..).mp hc)]
      simp only [Bool.false_eq_true, ↓reduceIte, hr_re, hr_sh]
      exact hb0 hmp
  · dsimp only [Arm64.CpuState.setMem]
    have hrv := h.mmapsWf.1 r hr
    have hnot_re : ¬ ((ρ r.id + BitVec.ofNat 64 off - addr).toNat < len) := fun hlt =>
      hin_not_active _ hlt r hr ⟨hact, by
        rw [MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hr hact hoff]; omega,
        by rw [MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hr hact hoff]; omega⟩
    have hnot_sh : ¬ ((r.shadowBase + BitVec.ofNat 64 off - addr).toNat < len) :=
      hnot_in_shadow _ (shadowBase_add_lt_ge_base hrv hoff)
    have hc_re : (s.mem.unmapNonFrozen addr len).cells (ρ r.id + BitVec.ofNat 64 off) =
        s.mem.cells (ρ r.id + BitVec.ofNat 64 off) := by
      rw [unmapNonFrozen_cells_eq]; simp only [decide_eq_false hnot_re, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hc_sh : (ps.fs.mem.unmapNonFrozen addr len).toMem.cells (r.shadowBase + BitVec.ofNat 64 off) =
        ps.fs.mem.toMem.cells (r.shadowBase + BitVec.ofNat 64 off) := by
      rw [hsh_cells]; simp only [decide_eq_false hnot_sh, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hp0, hv0, hb0⟩ := h.mmapMem r hr hact off hoff
    refine ⟨?_, ?_, ?_⟩
    · rw [perm_of_cells_eq hc_re, FastMem.perm_eq, perm_of_cells_eq hc_sh, ← FastMem.perm_eq]; exact hp0
    · rw [vmMeta_of_cells_eq hc_re, FastMem.vmMeta_eq, vmMeta_of_cells_eq hc_sh, ← FastMem.vmMeta_eq]; exact hv0
    · rw [PartialMemTags.get_clearRange, show inAddrRange addr len (r.shadowBase + BitVec.ofNat 64 off) = false from
        Bool.eq_false_iff.mpr fun hc => hnot_sh ((inAddrRange_iff ..).mp hc)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [read8_of_cells_eq hc_re, FastMem.read8_eq, read8_of_cells_eq hc_sh, ← FastMem.read8_eq]
      exact hb0
  · dsimp only
    by_cases hc : ((ρ r.id + BitVec.ofNat 64 off - addr).toNat < len &&
        !(ps.fs.mem.toMem.perm (ρ r.id + BitVec.ofNat 64 off)).frozen) = true
    · have hcn : (ps.fs.mem.unmapNonFrozen addr len).toMem.cells (ρ r.id + BitVec.ofNat 64 off) = none := by
        rw [hsh_cells]; simp only [hc, ↓reduceIte]
      rw [FastMem.perm_eq]; exact perm_of_cells_none hcn
    · have hce : (ps.fs.mem.unmapNonFrozen addr len).toMem.cells (ρ r.id + BitVec.ofNat 64 off) =
          ps.fs.mem.toMem.cells (ρ r.id + BitVec.ofNat 64 off) := by
        rw [hsh_cells]; simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
      rw [FastMem.perm_eq, perm_of_cells_eq hce, ← FastMem.perm_eq]
      exact h.relDisjointStatic r hr hact off hoff
  · dsimp only
    have hrv := h.mmapsWf.1 r hr
    have hnot_sh : ¬ ((r.shadowBase + BitVec.ofNat 64 off - addr).toNat < len) :=
      hnot_in_shadow _ (shadowBase_add_lt_ge_base hrv hoff)
    have hce : (ps.fs.mem.unmapNonFrozen addr len).toMem.cells (r.shadowBase + BitVec.ofNat 64 off) =
        ps.fs.mem.toMem.cells (r.shadowBase + BitVec.ofNat 64 off) := by
      rw [hsh_cells]; simp only [decide_eq_false hnot_sh, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [FastMem.perm_eq, perm_of_cells_eq hce, ← FastMem.perm_eq]
    exact h.shadowMapped r hr hact off hoff

/-- Static `mapZero` (`Perm.rw` or `Perm.protNone`, when `[addr, addr + len)` is unmapped in `ps.fs.mem`
    and `s.mem` and disjoint from all active `mmap` regions and the updated gap `[lo', hi')`). -/
private theorem agrees_static_vma_mapZero {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {addr : BitVec 64} {len lo' hi' : Nat}
    (perm : AsmCore.Perm) (hperm_ok : perm = AsmCore.Perm.rw ∨ perm = AsmCore.Perm.protNone)
    (hlim : addr.toNat + len ≤ Arm64.USER_VA_LIMIT)
    (hno_rng : ∀ k < len, ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r (addr + BitVec.ofNat 64 k))
    (hunmap_sh : ∀ k < len, (ps.fs.mem.perm (addr + BitVec.ofNat 64 k)).mapped = false)
    (hgapB : AsmCore.MMAP_MIN_ADDR ≤ lo' ∧ lo' ≤ hi' ∧ hi' ≤ Arm64.USER_VA_LIMIT)
    (hlo_mono : ps.staticLoEnd ≤ lo') (hhi_mono : hi' ≤ ps.staticHiStart)
    (hnew_out : ∀ a : BitVec 64, lo' ≤ a.toNat → a.toNat < hi' → ¬ ((a - addr).toNat < len)) :
    let fm' := ps.fs.mem.mapZero addr len perm true
    let mt' := ps.memTags.clearRange addr len
    let m' :=
      if perm == AsmCore.Perm.protNone then
        (s.mem.mapZero addr len).setPermNonFrozen addr len AsmCore.Perm.protNone
      else s.mem.mapZero addr len
    let ps' : Arm64PartialFastState :=
      mt'.force fun mt'' =>
        { ps with fs := ps.fs.withMem fm', memTags := mt'', staticLoEnd := lo', staticHiStart := hi' }
    ps'.Agrees ρ (s.setMem m') ∧ s.mem.KeepsFrozen m' := by
  have hwrap : addr.toNat + len ≤ 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT at hlim; omega
  have hkf : s.mem.KeepsFrozen (if perm == AsmCore.Perm.protNone then
      (s.mem.mapZero addr len).setPermNonFrozen addr len AsmCore.Perm.protNone
      else s.mem.mapZero addr len) := by
    split
    · exact keepsFrozen_trans (keepsFrozen_mapZero s.mem addr len)
        (keepsFrozen_setPermNonFrozen _ addr len AsmCore.Perm.protNone)
    · exact keepsFrozen_mapZero s.mem addr len
  have hin_unmap_sh : ∀ a : BitVec 64, (a - addr).toNat < len → (ps.fs.mem.toMem.perm a).mapped = false := by
    intro a ha
    have hr := (sub_lt_iff_bounds hwrap).mp ha
    rw [← FastMem.perm_eq, ← bv64_add_sub_toNat hr.1]
    exact hunmap_sh (a.toNat - addr.toNat) (by omega)
  have hin_not_active : ∀ a : BitVec 64, (a - addr).toNat < len →
      ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a := by
    intro a ha
    have hr := (sub_lt_iff_bounds hwrap).mp ha
    rw [← bv64_add_sub_toNat hr.1]
    exact hno_rng (a.toNat - addr.toNat) (by omega)
  have hin_unmap_re : ∀ a : BitVec 64, (a - addr).toNat < len → (s.mem.perm a).mapped = false := by
    intro a ha
    have hr := (sub_lt_iff_bounds hwrap).mp ha
    have hva : a.toNat < Arm64.USER_VA_LIMIT := by omega
    rw [(h.staticMem a hva (hin_not_active a ha)).1, FastMem.perm_eq]
    exact hin_unmap_sh a ha
  have hsh_cells : ∀ a : BitVec 64, (ps.fs.mem.mapZero addr len perm true).toMem.cells a =
      if (a - addr).toNat < len then some (some (perm, { lazyFree := false, anon := true }), 0#8)
      else ps.fs.mem.toMem.cells a := by
    intro a
    rw [FastMem.toMem_mapZero]; dsimp only
    by_cases ha : (a - addr).toNat < len
    · simp only [ha, decide_true, hin_unmap_sh a ha, Bool.not_false, Bool.and_self, ↓reduceIte]
    · simp only [ha, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hre_cells : ∀ a : BitVec 64,
      (if perm == AsmCore.Perm.protNone then
        (s.mem.mapZero addr len).setPermNonFrozen addr len AsmCore.Perm.protNone
       else s.mem.mapZero addr len).cells a =
      if (a - addr).toNat < len then some (some (perm, { lazyFree := false, anon := true }), 0#8)
      else s.mem.cells a := by
    intro a
    rcases hperm_ok with rfl | rfl
    · simp only [show (AsmCore.Perm.rw == AsmCore.Perm.protNone) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      rw [mapZero_cells_eq]
      by_cases ha : (a - addr).toNat < len
      · simp only [ha, decide_true, hin_unmap_re a ha, Bool.not_false, Bool.and_self, ↓reduceIte]
      · simp only [ha, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · simp only [beq_self_eq_true, ↓reduceIte]
      by_cases ha : (a - addr).toNat < len
      · have hmz : (s.mem.mapZero addr len).cells a =
            some (some (AsmCore.Perm.rw, { lazyFree := false, anon := true }), 0#8) := by
          rw [mapZero_cells_eq]
          simp only [decide_eq_true ha, hin_unmap_re a ha, Bool.not_false, Bool.and_self, ↓reduceIte]
        rw [setPermNonFrozen_cells_eq, perm_of_cells_some hmz, read8_of_cells_some hmz]
        have hlf : (s.mem.mapZero addr len).isLazyFree a = false := by unfold AsmCore.Mem.isLazyFree; rw [hmz]
        have han : (s.mem.mapZero addr len).isAnon a = true := by unfold AsmCore.Mem.isAnon; rw [hmz]
        simp only [ha, decide_true, hlf, han, ↓reduceIte]
        rfl
      · rw [setPermNonFrozen_cells_eq, mapZero_cells_eq]
        simp only [ha, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hnot_in_shadow : ∀ a : BitVec 64, SHADOW_MMAP_BASE ≤ a.toNat → ¬ ((a - addr).toNat < len) := by
    intro a ha hlt
    have hr := (sub_lt_iff_bounds hwrap).mp hlt
    have := userVaLimit_le_shadowBase; omega
  refine ⟨?_, hkf⟩
  simp only [PartialMemTags.force_eq, Arm64FastState.withMem]
  refine
    { status := h.status, pc := h.pc, sp := h.sp, tpidrEl0 := h.tpidrEl0, dit := h.dit,
      exclFails := h.exclFails, pstate := h.pstate, fpsr := h.fpsr, gprs := h.gprs,
      vregs := h.vregs, fs := h.fs, brkStart := h.brkStart, brk := h.brk,
      physMemAvail := h.physMemAvail, trace := h.trace, sigActions := h.sigActions,
      sigAltStack := h.sigAltStack, sigMask := h.sigMask, sigPending := h.sigPending,
      sigInv := h.sigInv
      userVa := fun a hm => by
        dsimp only [Arm64.CpuState.setMem] at hm
        by_cases hlt : (a - addr).toNat < len
        · have hr := (sub_lt_iff_bounds hwrap).mp hlt; omega
        · have hce : (if perm == AsmCore.Perm.protNone then
              (s.mem.mapZero addr len).setPermNonFrozen addr len AsmCore.Perm.protNone
            else s.mem.mapZero addr len).cells a = s.mem.cells a := by
            rw [hre_cells a]; simp only [hlt, ↓reduceIte]
          rw [perm_of_cells_eq hce] at hm; exact h.userVa a hm
      mmapsWf := h.mmapsWf
      placementOk := ⟨hgapB.1, hgapB.2.1, hgapB.2.2, h.placementOk.2.2.2.1,
        h.placementOk.2.2.2.2.1, h.placementOk.2.2.2.2.2⟩
      mmapIdsLt := h.mmapIdsLt, nextMmapIdLe := h.nextMmapIdLe,
      gprTagsIdsLt := h.gprTagsIdsLt, vregTagsIdsLt := h.vregTagsIdsLt,
      memTagsIdsLt := PartialMemTags.idsLt_clearRange addr len h.memTagsIdsLt
      staticMem := fun a hva hno => ?_
      mmapMem := fun r hr hact off hoff => ?_
      relDisjointStatic := fun r hr hact off hoff => ?_
      shadowMapped := fun r hr hact off hoff => ?_
      gapUnmapped := fun a hlo hhi hno => by
        dsimp only [Arm64.CpuState.setMem] at hlo hhi ⊢
        rw [hre_cells a]
        have hnot : ¬ ((a - addr).toNat < len) := hnew_out a hlo hhi
        simp only [hnot, ↓reduceIte]
        exact h.gapUnmapped a (by omega) (by omega) hno
      shadowGapUnmapped := fun a hlo hhi => by
        dsimp only at hlo hhi ⊢
        have hnot : ¬ ((a - addr).toNat < len) := hnew_out a hlo hhi
        have hce : (ps.fs.mem.mapZero addr len perm true).toMem.cells a = ps.fs.mem.toMem.cells a := by
          rw [hsh_cells a]; simp only [hnot, ↓reduceIte]
        rw [FastMem.perm_eq, perm_of_cells_eq hce, ← FastMem.perm_eq]
        exact h.shadowGapUnmapped a (by omega) (by omega)
      shadowFresh := fun a hfr => by
        dsimp only
        have hnot := hnot_in_shadow a (by omega)
        have hce : (ps.fs.mem.mapZero addr len perm true).toMem.cells a = ps.fs.mem.toMem.cells a := by
          rw [hsh_cells a]; simp only [hnot, ↓reduceIte]
        rw [FastMem.perm_eq, perm_of_cells_eq hce, ← FastMem.perm_eq]
        exact h.shadowFresh a hfr
      permSound := FastMem.permSound_mapZero h.permSound addr len perm true
      noLazyFree := FastMem.noLazyFree_mapZero h.noLazyFree addr len perm true
      decCacheInv := DecCache.inv_of_keepsFrozen hkf h.decCacheInv
      brkBounds := ⟨h.brkBounds.1, Nat.le_trans h.brkBounds.2 hlo_mono⟩ }
  · obtain ⟨hp0, hv0, hb0⟩ := h.staticMem a hva hno
    dsimp only [Arm64.CpuState.setMem]
    by_cases hin : (a - addr).toNat < len
    · have hc_re : (if perm == AsmCore.Perm.protNone then
          (s.mem.mapZero addr len).setPermNonFrozen addr len AsmCore.Perm.protNone
        else s.mem.mapZero addr len).cells a = some (some (perm, { lazyFree := false, anon := true }), 0#8) := by
        rw [hre_cells a]; simp only [hin, ↓reduceIte]
      have hc_sh : (ps.fs.mem.mapZero addr len perm true).toMem.cells a =
          some (some (perm, { lazyFree := false, anon := true }), 0#8) := by
        rw [hsh_cells a]; simp only [hin, ↓reduceIte]
      refine ⟨?_, ?_, fun _ => ?_⟩
      · rw [perm_of_cells_some hc_re, FastMem.perm_eq, perm_of_cells_some hc_sh]
      · rw [vmMeta_of_cells_some hc_re, FastMem.vmMeta_eq, vmMeta_of_cells_some hc_sh]
      · rw [PartialMemTags.get_clearRange, show inAddrRange addr len a = true from (inAddrRange_iff ..).mpr hin]
        simp only [↓reduceIte, ByteTag.agrees]
        rw [read8_of_cells_some hc_re, FastMem.read8_eq, read8_of_cells_some hc_sh]
    · have hc_re : (if perm == AsmCore.Perm.protNone then
          (s.mem.mapZero addr len).setPermNonFrozen addr len AsmCore.Perm.protNone
        else s.mem.mapZero addr len).cells a = s.mem.cells a := by
        rw [hre_cells a]; simp only [hin, ↓reduceIte]
      have hc_sh : (ps.fs.mem.mapZero addr len perm true).toMem.cells a = ps.fs.mem.toMem.cells a := by
        rw [hsh_cells a]; simp only [hin, ↓reduceIte]
      refine ⟨?_, ?_, fun hmp => ?_⟩
      · rw [perm_of_cells_eq hc_re, FastMem.perm_eq, perm_of_cells_eq hc_sh, ← FastMem.perm_eq]; exact hp0
      · rw [vmMeta_of_cells_eq hc_re, FastMem.vmMeta_eq, vmMeta_of_cells_eq hc_sh, ← FastMem.vmMeta_eq]; exact hv0
      · rw [FastMem.perm_eq, perm_of_cells_eq hc_sh, ← FastMem.perm_eq] at hmp
        rw [PartialMemTags.get_clearRange, show inAddrRange addr len a = false from
          Bool.eq_false_iff.mpr fun hc => hin ((inAddrRange_iff ..).mp hc)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [read8_of_cells_eq hc_re, FastMem.read8_eq, read8_of_cells_eq hc_sh, ← FastMem.read8_eq]
        exact hb0 hmp
  · dsimp only [Arm64.CpuState.setMem]
    have hrv := h.mmapsWf.1 r hr
    have hnot_re : ¬ ((ρ r.id + BitVec.ofNat 64 off - addr).toNat < len) := fun hlt =>
      hin_not_active _ hlt r hr ⟨hact, by
        rw [MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hr hact hoff]; omega,
        by rw [MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hr hact hoff]; omega⟩
    have hnot_sh : ¬ ((r.shadowBase + BitVec.ofNat 64 off - addr).toNat < len) :=
      hnot_in_shadow _ (shadowBase_add_lt_ge_base hrv hoff)
    have hc_re : (if perm == AsmCore.Perm.protNone then
        (s.mem.mapZero addr len).setPermNonFrozen addr len AsmCore.Perm.protNone
      else s.mem.mapZero addr len).cells (ρ r.id + BitVec.ofNat 64 off) =
        s.mem.cells (ρ r.id + BitVec.ofNat 64 off) := by
      rw [hre_cells]; simp only [hnot_re, ↓reduceIte]
    have hc_sh : (ps.fs.mem.mapZero addr len perm true).toMem.cells (r.shadowBase + BitVec.ofNat 64 off) =
        ps.fs.mem.toMem.cells (r.shadowBase + BitVec.ofNat 64 off) := by
      rw [hsh_cells]; simp only [hnot_sh, ↓reduceIte]
    obtain ⟨hp0, hv0, hb0⟩ := h.mmapMem r hr hact off hoff
    refine ⟨?_, ?_, ?_⟩
    · rw [perm_of_cells_eq hc_re, FastMem.perm_eq, perm_of_cells_eq hc_sh, ← FastMem.perm_eq]; exact hp0
    · rw [vmMeta_of_cells_eq hc_re, FastMem.vmMeta_eq, vmMeta_of_cells_eq hc_sh, ← FastMem.vmMeta_eq]; exact hv0
    · rw [PartialMemTags.get_clearRange, show inAddrRange addr len (r.shadowBase + BitVec.ofNat 64 off) = false from
        Bool.eq_false_iff.mpr fun hc => hnot_sh ((inAddrRange_iff ..).mp hc)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [read8_of_cells_eq hc_re, FastMem.read8_eq, read8_of_cells_eq hc_sh, ← FastMem.read8_eq]; exact hb0
  · dsimp only
    have hnot_re : ¬ ((ρ r.id + BitVec.ofNat 64 off - addr).toNat < len) := fun hlt =>
      hin_not_active _ hlt r hr ⟨hact, by
        rw [MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hr hact hoff]; omega,
        by rw [MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hr hact hoff]; omega⟩
    have hc_sh : (ps.fs.mem.mapZero addr len perm true).toMem.cells (ρ r.id + BitVec.ofNat 64 off) =
        ps.fs.mem.toMem.cells (ρ r.id + BitVec.ofNat 64 off) := by
      rw [hsh_cells]; simp only [hnot_re, ↓reduceIte]
    rw [FastMem.perm_eq, perm_of_cells_eq hc_sh, ← FastMem.perm_eq]
    exact h.relDisjointStatic r hr hact off hoff
  · dsimp only
    have hrv := h.mmapsWf.1 r hr
    have hnot_sh : ¬ ((r.shadowBase + BitVec.ofNat 64 off - addr).toNat < len) :=
      hnot_in_shadow _ (shadowBase_add_lt_ge_base hrv hoff)
    have hc_sh : (ps.fs.mem.mapZero addr len perm true).toMem.cells (r.shadowBase + BitVec.ofNat 64 off) =
        ps.fs.mem.toMem.cells (r.shadowBase + BitVec.ofNat 64 off) := by
      rw [hsh_cells]; simp only [hnot_sh, ↓reduceIte]
    rw [FastMem.perm_eq, perm_of_cells_eq hc_sh, ← FastMem.perm_eq]
    exact h.shadowMapped r hr hact off hoff

/-- Static `setPermNonFrozen` agreement. -/
private theorem agrees_static_vma_setPerm {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {addr : BitVec 64} {len : Nat} (p : AsmCore.Perm)
    (hlim : addr.toNat + len ≤ Arm64.USER_VA_LIMIT)
    (hsafe : noActiveMmaps ps.mmaps = true ∨ ps.fs.mem.fastAllMapped addr len = true) :
    let fm' := ps.fs.mem.setPermNonFrozen addr len p
    let m' := s.mem.setPermNonFrozen addr len p
    ({ ps with fs := ps.fs.withMem fm' }).Agrees ρ (s.setMem m') ∧ s.mem.KeepsFrozen m' := by
  have hwrap : addr.toNat + len ≤ 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT at hlim; omega
  have hkf := keepsFrozen_setPermNonFrozen s.mem addr len p
  have hno_rng := static_range_not_inActiveMmap h hsafe
  have hin_not_active : ∀ a : BitVec 64, (a - addr).toNat < len →
      ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a := by
    intro a ha
    have hr := (sub_lt_iff_bounds hwrap).mp ha
    rw [← bv64_add_sub_toNat hr.1]
    exact hno_rng (a.toNat - addr.toNat) (by omega)
  have hnot_in_shadow : ∀ a : BitVec 64, SHADOW_MMAP_BASE ≤ a.toNat → ¬ ((a - addr).toNat < len) := by
    intro a ha hlt
    have hr := (sub_lt_iff_bounds hwrap).mp hlt
    have := userVaLimit_le_shadowBase; omega
  have hsh_cells : ∀ a : BitVec 64, (ps.fs.mem.setPermNonFrozen addr len p).toMem.cells a =
      if (a - addr).toNat < len && (ps.fs.mem.toMem.perm a).mapped && !(ps.fs.mem.toMem.perm a).frozen then
        some (some (p, { lazyFree := ps.fs.mem.toMem.isLazyFree a, anon := ps.fs.mem.toMem.isAnon a }),
          ps.fs.mem.toMem.read8 a)
      else ps.fs.mem.toMem.cells a := fun a => by
    rw [FastMem.toMem_setPermNonFrozen]; rfl
  have hsh_mapped : ∀ a : BitVec 64,
      ((ps.fs.mem.setPermNonFrozen addr len p).perm a).mapped = (ps.fs.mem.perm a).mapped := fun a => by
    rw [FastMem.perm_eq, FastMem.toMem_setPermNonFrozen, perm_setPermNonFrozen_mapped, ← FastMem.perm_eq]
  refine ⟨?_, hkf⟩
  simp only [Arm64FastState.withMem]
  refine
    { status := h.status, pc := h.pc, sp := h.sp, tpidrEl0 := h.tpidrEl0, dit := h.dit,
      exclFails := h.exclFails, pstate := h.pstate, fpsr := h.fpsr, gprs := h.gprs,
      vregs := h.vregs, fs := h.fs, brkStart := h.brkStart, brk := h.brk,
      physMemAvail := h.physMemAvail, trace := h.trace, sigActions := h.sigActions,
      sigAltStack := h.sigAltStack, sigMask := h.sigMask, sigPending := h.sigPending,
      sigInv := h.sigInv
      userVa := fun a hm => by
        dsimp only [Arm64.CpuState.setMem] at hm
        rw [perm_setPermNonFrozen_mapped] at hm
        exact h.userVa a hm
      mmapsWf := h.mmapsWf, placementOk := h.placementOk, mmapIdsLt := h.mmapIdsLt,
      nextMmapIdLe := h.nextMmapIdLe, gprTagsIdsLt := h.gprTagsIdsLt,
      vregTagsIdsLt := h.vregTagsIdsLt, memTagsIdsLt := h.memTagsIdsLt
      staticMem := fun a hva hno => ?_
      mmapMem := fun r hr hact off hoff => ?_
      relDisjointStatic := fun r hr hact off hoff => ?_
      shadowMapped := fun r hr hact off hoff => by
        dsimp only; rw [hsh_mapped]; exact h.shadowMapped r hr hact off hoff
      gapUnmapped := fun a hlo hhi hno => by
        dsimp only [Arm64.CpuState.setMem]
        have hnone := h.gapUnmapped a hlo hhi hno
        have hmp : (s.mem.perm a).mapped = false := by rw [perm_of_cells_none hnone]; rfl
        rw [setPermNonFrozen_cells_eq]; simp only [hmp, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact hnone
      shadowGapUnmapped := fun a hlo hhi => by
        dsimp only
        have hnone := h.shadowGapUnmapped a hlo hhi
        rw [FastMem.perm_eq] at hnone
        have hce : (ps.fs.mem.setPermNonFrozen addr len p).toMem.cells a = ps.fs.mem.toMem.cells a := by
          rw [hsh_cells a, hnone]; simp only [Option.mapped, Option.isSome_none, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [FastMem.perm_eq, perm_of_cells_eq hce]; exact hnone
      shadowFresh := fun a hfr => by
        dsimp only
        have hnot := hnot_in_shadow a (by omega)
        have hce : (ps.fs.mem.setPermNonFrozen addr len p).toMem.cells a = ps.fs.mem.toMem.cells a := by
          rw [hsh_cells a]; simp only [decide_eq_false hnot, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [FastMem.perm_eq, perm_of_cells_eq hce, ← FastMem.perm_eq]; exact h.shadowFresh a hfr
      permSound := FastMem.permSound_setPermNonFrozen h.permSound addr len p
      noLazyFree := FastMem.noLazyFree_setPermNonFrozen h.noLazyFree addr len p
      decCacheInv := DecCache.inv_of_keepsFrozen hkf h.decCacheInv
      brkBounds := h.brkBounds }
  · obtain ⟨hp0, hv0, hb0⟩ := h.staticMem a hva hno
    dsimp only [Arm64.CpuState.setMem]
    have hp0' : s.mem.perm a = ps.fs.mem.toMem.perm a := by rwa [FastMem.perm_eq] at hp0
    have hv0' : s.mem.vmMeta a = ps.fs.mem.toMem.vmMeta a := by rwa [FastMem.vmMeta_eq] at hv0
    have hcond : ((a - addr).toNat < len && (s.mem.perm a).mapped && !(s.mem.perm a).frozen) =
        ((a - addr).toNat < len && (ps.fs.mem.toMem.perm a).mapped && !(ps.fs.mem.toMem.perm a).frozen) := by
      rw [hp0']
    by_cases hc : ((a - addr).toNat < len && (ps.fs.mem.toMem.perm a).mapped &&
        !(ps.fs.mem.toMem.perm a).frozen) = true
    · have hcR : ((a - addr).toNat < len && (s.mem.perm a).mapped && !(s.mem.perm a).frozen) = true := by
        rw [hcond]; exact hc
      have hc_re : (s.mem.setPermNonFrozen addr len p).cells a =
          some (some (p, { lazyFree := s.mem.isLazyFree a, anon := s.mem.isAnon a }), s.mem.read8 a) := by
        rw [setPermNonFrozen_cells_eq]; simp only [hcR, ↓reduceIte]
      have hc_sh : (ps.fs.mem.setPermNonFrozen addr len p).toMem.cells a =
          some (some (p, { lazyFree := ps.fs.mem.toMem.isLazyFree a, anon := ps.fs.mem.toMem.isAnon a }),
            ps.fs.mem.toMem.read8 a) := by
        rw [hsh_cells a]; simp only [hc, ↓reduceIte]
      have hlf_re := h.actual_isLazyFree_false a
      have hlf_sh := h.noLazyFree a
      have han_eq := isAnon_eq_of_vmMeta_eq hv0'
      refine ⟨?_, ?_, fun _ => ?_⟩
      · rw [perm_of_cells_some hc_re, FastMem.perm_eq, perm_of_cells_some hc_sh]
      · rw [vmMeta_of_cells_some hc_re, FastMem.vmMeta_eq, vmMeta_of_cells_some hc_sh, hlf_re, hlf_sh, han_eq]
      · rw [read8_of_cells_some hc_re, FastMem.read8_eq, read8_of_cells_some hc_sh, ← FastMem.read8_eq]
        simp only [Bool.and_eq_true] at hc
        exact hb0 (by rw [FastMem.perm_eq]; exact hc.1.2)
    · have hcF := Bool.eq_false_iff.mpr hc
      have hcR : ((a - addr).toNat < len && (s.mem.perm a).mapped && !(s.mem.perm a).frozen) = false := by
        rw [hcond]; exact hcF
      have hc_re : (s.mem.setPermNonFrozen addr len p).cells a = s.mem.cells a := by
        rw [setPermNonFrozen_cells_eq]; simp only [hcR, Bool.false_eq_true, ↓reduceIte]
      have hc_sh : (ps.fs.mem.setPermNonFrozen addr len p).toMem.cells a = ps.fs.mem.toMem.cells a := by
        rw [hsh_cells a]; simp only [hcF, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, fun hmp => ?_⟩
      · rw [perm_of_cells_eq hc_re, FastMem.perm_eq, perm_of_cells_eq hc_sh, ← FastMem.perm_eq]; exact hp0
      · rw [vmMeta_of_cells_eq hc_re, FastMem.vmMeta_eq, vmMeta_of_cells_eq hc_sh, ← FastMem.vmMeta_eq]; exact hv0
      · rw [hsh_mapped] at hmp
        rw [read8_of_cells_eq hc_re, FastMem.read8_eq, read8_of_cells_eq hc_sh, ← FastMem.read8_eq]
        exact hb0 hmp
  · dsimp only [Arm64.CpuState.setMem]
    have hrv := h.mmapsWf.1 r hr
    have hnot_re : ¬ ((ρ r.id + BitVec.ofNat 64 off - addr).toNat < len) := fun hlt =>
      hin_not_active _ hlt r hr ⟨hact, by
        rw [MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hr hact hoff]; omega,
        by rw [MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hr hact hoff]; omega⟩
    have hnot_sh : ¬ ((r.shadowBase + BitVec.ofNat 64 off - addr).toNat < len) :=
      hnot_in_shadow _ (shadowBase_add_lt_ge_base hrv hoff)
    obtain ⟨hp0, hv0, hb0⟩ := h.mmapMem r hr hact off hoff
    have hc_re : (s.mem.setPermNonFrozen addr len p).cells (ρ r.id + BitVec.ofNat 64 off) =
        s.mem.cells (ρ r.id + BitVec.ofNat 64 off) := by
      rw [setPermNonFrozen_cells_eq]; simp only [decide_eq_false hnot_re, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hc_sh : (ps.fs.mem.setPermNonFrozen addr len p).toMem.cells (r.shadowBase + BitVec.ofNat 64 off) =
        ps.fs.mem.toMem.cells (r.shadowBase + BitVec.ofNat 64 off) := by
      rw [hsh_cells]; simp only [decide_eq_false hnot_sh, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [perm_of_cells_eq hc_re, FastMem.perm_eq, perm_of_cells_eq hc_sh, ← FastMem.perm_eq]; exact hp0
    · rw [vmMeta_of_cells_eq hc_re, FastMem.vmMeta_eq, vmMeta_of_cells_eq hc_sh, ← FastMem.vmMeta_eq]; exact hv0
    · rw [read8_of_cells_eq hc_re, FastMem.read8_eq, read8_of_cells_eq hc_sh, ← FastMem.read8_eq]; exact hb0
  · dsimp only
    have hnone := h.relDisjointStatic r hr hact off hoff
    rw [FastMem.perm_eq] at hnone
    have hce : (ps.fs.mem.setPermNonFrozen addr len p).toMem.cells (ρ r.id + BitVec.ofNat 64 off) =
        ps.fs.mem.toMem.cells (ρ r.id + BitVec.ofNat 64 off) := by
      rw [hsh_cells, hnone]; simp only [Option.mapped, Option.isSome_none, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [FastMem.perm_eq, perm_of_cells_eq hce]; exact hnone

/-- Static `zeroNonFrozen` (`MADV_DONTNEED`) agreement. -/
private theorem agrees_static_vma_zero {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {addr : BitVec 64} {len : Nat}
    (hlim : addr.toNat + len ≤ Arm64.USER_VA_LIMIT)
    (hsafe : noActiveMmaps ps.mmaps = true ∨ ps.fs.mem.fastAllMapped addr len = true)
    (hnfrz : ps.fs.mem.fastAllNonFrozen addr len = true)
    (hmapped : ps.fs.mem.fastAllMapped addr len = true) :
    let fm' := ps.fs.mem.zeroNonFrozen addr len
    let mt' := ps.memTags.clearRange addr len
    let m' := s.mem.zeroNonFrozen addr len
    (psWithMemTags ps fm' mt').Agrees ρ (s.setMem m') ∧ s.mem.KeepsFrozen m' := by
  have hwrap : addr.toNat + len ≤ 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT at hlim; omega
  have hkf := keepsFrozen_zeroNonFrozen s.mem addr len
  have hno_rng := static_range_not_inActiveMmap h hsafe
  have hnfrz_fm : ∀ k < len, (!(ps.fs.mem.perm (addr + BitVec.ofNat 64 k)).frozen) = true := by
    rw [FastMem.fastAllNonFrozen_eq h.permSound, allPerm_iff_forall] at hnfrz
    intro k hk; rw [FastMem.perm_eq]; exact hnfrz k hk
  have hmap_fm : ∀ k < len, (ps.fs.mem.perm (addr + BitVec.ofNat 64 k)).mapped = true := by
    rw [FastMem.fastAllMapped_eq h.permSound, allPerm_iff_forall] at hmapped
    intro k hk; rw [FastMem.perm_eq]; exact hmapped k hk
  have hin_not_active : ∀ a : BitVec 64, (a - addr).toNat < len →
      ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a := by
    intro a ha
    have hr := (sub_lt_iff_bounds hwrap).mp ha
    rw [← bv64_add_sub_toNat hr.1]
    exact hno_rng (a.toNat - addr.toNat) (by omega)
  have hnot_in_shadow : ∀ a : BitVec 64, SHADOW_MMAP_BASE ≤ a.toNat → ¬ ((a - addr).toNat < len) := by
    intro a ha hlt
    have hr := (sub_lt_iff_bounds hwrap).mp hlt
    have := userVaLimit_le_shadowBase; omega
  have hsh_cells : ∀ a : BitVec 64, (ps.fs.mem.zeroNonFrozen addr len).toMem.cells a =
      if (a - addr).toNat < len && (ps.fs.mem.toMem.perm a).mapped && !(ps.fs.mem.toMem.perm a).frozen then
        some ((ps.fs.mem.toMem.perm a).map fun p => (p, { lazyFree := false, anon := ps.fs.mem.toMem.isAnon a }), 0#8)
      else ps.fs.mem.toMem.cells a := fun a => by
    rw [FastMem.toMem_zeroNonFrozen]; rfl
  have hsh_perm : ∀ a : BitVec 64, (ps.fs.mem.zeroNonFrozen addr len).perm a = ps.fs.mem.perm a := fun a => by
    rw [FastMem.perm_eq, FastMem.toMem_zeroNonFrozen, perm_zeroNonFrozen, ← FastMem.perm_eq]
  have hre_perm : ∀ a : BitVec 64, (s.mem.zeroNonFrozen addr len).perm a = s.mem.perm a := fun a =>
    perm_zeroNonFrozen s.mem addr len a
  refine ⟨?_, hkf⟩
  simp only [psWithMemTags, PartialMemTags.force_eq, Arm64FastState.withMem]
  refine
    { status := h.status, pc := h.pc, sp := h.sp, tpidrEl0 := h.tpidrEl0, dit := h.dit,
      exclFails := h.exclFails, pstate := h.pstate, fpsr := h.fpsr, gprs := h.gprs,
      vregs := h.vregs, fs := h.fs, brkStart := h.brkStart, brk := h.brk,
      physMemAvail := h.physMemAvail, trace := h.trace, sigActions := h.sigActions,
      sigAltStack := h.sigAltStack, sigMask := h.sigMask, sigPending := h.sigPending,
      sigInv := h.sigInv
      userVa := fun a hm => h.userVa a (by dsimp only [Arm64.CpuState.setMem] at hm; rwa [hre_perm a] at hm)
      mmapsWf := h.mmapsWf, placementOk := h.placementOk, mmapIdsLt := h.mmapIdsLt,
      nextMmapIdLe := h.nextMmapIdLe, gprTagsIdsLt := h.gprTagsIdsLt,
      vregTagsIdsLt := h.vregTagsIdsLt,
      memTagsIdsLt := PartialMemTags.idsLt_clearRange addr len h.memTagsIdsLt
      staticMem := fun a hva hno => ?_
      mmapMem := fun r hr hact off hoff => ?_
      relDisjointStatic := fun r hr hact off hoff => by
        dsimp only; rw [hsh_perm]; exact h.relDisjointStatic r hr hact off hoff
      shadowMapped := fun r hr hact off hoff => by
        dsimp only; rw [hsh_perm]; exact h.shadowMapped r hr hact off hoff
      gapUnmapped := fun a hlo hhi hno => by
        dsimp only [Arm64.CpuState.setMem]
        have hnone := h.gapUnmapped a hlo hhi hno
        have hmp : (s.mem.perm a).mapped = false := by rw [perm_of_cells_none hnone]; rfl
        rw [zeroNonFrozen_cells_eq]; simp only [hmp, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact hnone
      shadowGapUnmapped := fun a hlo hhi => by
        dsimp only; rw [hsh_perm]; exact h.shadowGapUnmapped a hlo hhi
      shadowFresh := fun a hfr => by
        dsimp only; rw [hsh_perm]; exact h.shadowFresh a hfr
      permSound := FastMem.permSound_zeroNonFrozen h.permSound addr len
      noLazyFree := FastMem.noLazyFree_zeroNonFrozen h.noLazyFree addr len
      decCacheInv := DecCache.inv_of_keepsFrozen hkf h.decCacheInv
      brkBounds := h.brkBounds }
  · obtain ⟨hp0, hv0, hb0⟩ := h.staticMem a hva hno
    dsimp only [Arm64.CpuState.setMem]
    have hp0' : s.mem.perm a = ps.fs.mem.toMem.perm a := by rwa [FastMem.perm_eq] at hp0
    have hv0' : s.mem.vmMeta a = ps.fs.mem.toMem.vmMeta a := by rwa [FastMem.vmMeta_eq] at hv0
    by_cases hin : (a - addr).toNat < len
    · have hr := (sub_lt_iff_bounds hwrap).mp hin
      have hm_sh : (ps.fs.mem.toMem.perm a).mapped = true := by
        rw [← FastMem.perm_eq, ← bv64_add_sub_toNat hr.1]; exact hmap_fm (a.toNat - addr.toNat) (by omega)
      have hnf_sh : (!(ps.fs.mem.toMem.perm a).frozen) = true := by
        rw [← FastMem.perm_eq, ← bv64_add_sub_toNat hr.1]; exact hnfrz_fm (a.toNat - addr.toNat) (by omega)
      have hc_sh_b : ((a - addr).toNat < len && (ps.fs.mem.toMem.perm a).mapped &&
          !(ps.fs.mem.toMem.perm a).frozen) = true := by
        simp only [decide_eq_true hin, hm_sh, hnf_sh, Bool.and_self]
      have hc_re_b : ((a - addr).toNat < len && (s.mem.perm a).mapped &&
          !(s.mem.perm a).frozen) = true := by rw [hp0']; exact hc_sh_b
      have han_eq := isAnon_eq_of_vmMeta_eq hv0'
      have hc_re : (s.mem.zeroNonFrozen addr len).cells a =
          some ((s.mem.perm a).map fun p => (p, { lazyFree := false, anon := s.mem.isAnon a }), 0#8) := by
        rw [zeroNonFrozen_cells_eq]; simp only [hc_re_b, ↓reduceIte]
      have hc_sh : (ps.fs.mem.zeroNonFrozen addr len).toMem.cells a =
          some ((ps.fs.mem.toMem.perm a).map fun p => (p, { lazyFree := false, anon := ps.fs.mem.toMem.isAnon a }), 0#8) := by
        rw [hsh_cells a]; simp only [hc_sh_b, ↓reduceIte]
      refine ⟨by rw [hre_perm, hsh_perm, hp0], ?_, fun _ => ?_⟩
      · rw [FastMem.vmMeta_eq]; unfold AsmCore.Mem.vmMeta; rw [hc_re, hc_sh, hp0', han_eq]
      · rw [PartialMemTags.get_clearRange, show inAddrRange addr len a = true from (inAddrRange_iff ..).mpr hin]
        simp only [↓reduceIte, ByteTag.agrees]
        rw [FastMem.read8_eq]; unfold AsmCore.Mem.read8; rw [hc_re, hc_sh]
    · have hc_re : (s.mem.zeroNonFrozen addr len).cells a = s.mem.cells a := by
        rw [zeroNonFrozen_cells_eq]; simp only [decide_eq_false hin, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hc_sh : (ps.fs.mem.zeroNonFrozen addr len).toMem.cells a = ps.fs.mem.toMem.cells a := by
        rw [hsh_cells a]; simp only [decide_eq_false hin, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by rw [hre_perm, hsh_perm, hp0], ?_, fun hmp => ?_⟩
      · rw [vmMeta_of_cells_eq hc_re, FastMem.vmMeta_eq, vmMeta_of_cells_eq hc_sh, ← FastMem.vmMeta_eq]; exact hv0
      · rw [hsh_perm] at hmp
        rw [PartialMemTags.get_clearRange, show inAddrRange addr len a = false from
          Bool.eq_false_iff.mpr fun hc => hin ((inAddrRange_iff ..).mp hc)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [read8_of_cells_eq hc_re, FastMem.read8_eq, read8_of_cells_eq hc_sh, ← FastMem.read8_eq]
        exact hb0 hmp
  · dsimp only [Arm64.CpuState.setMem]
    have hrv := h.mmapsWf.1 r hr
    have hnot_re : ¬ ((ρ r.id + BitVec.ofNat 64 off - addr).toNat < len) := fun hlt =>
      hin_not_active _ hlt r hr ⟨hact, by
        rw [MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hr hact hoff]; omega,
        by rw [MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hr hact hoff]; omega⟩
    have hnot_sh : ¬ ((r.shadowBase + BitVec.ofNat 64 off - addr).toNat < len) :=
      hnot_in_shadow _ (shadowBase_add_lt_ge_base hrv hoff)
    obtain ⟨hp0, hv0, hb0⟩ := h.mmapMem r hr hact off hoff
    have hc_re : (s.mem.zeroNonFrozen addr len).cells (ρ r.id + BitVec.ofNat 64 off) =
        s.mem.cells (ρ r.id + BitVec.ofNat 64 off) := by
      rw [zeroNonFrozen_cells_eq]; simp only [decide_eq_false hnot_re, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hc_sh : (ps.fs.mem.zeroNonFrozen addr len).toMem.cells (r.shadowBase + BitVec.ofNat 64 off) =
        ps.fs.mem.toMem.cells (r.shadowBase + BitVec.ofNat 64 off) := by
      rw [hsh_cells]; simp only [decide_eq_false hnot_sh, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [perm_of_cells_eq hc_re, FastMem.perm_eq, perm_of_cells_eq hc_sh, ← FastMem.perm_eq]; exact hp0
    · rw [vmMeta_of_cells_eq hc_re, FastMem.vmMeta_eq, vmMeta_of_cells_eq hc_sh, ← FastMem.vmMeta_eq]; exact hv0
    · rw [PartialMemTags.get_clearRange, show inAddrRange addr len (r.shadowBase + BitVec.ofNat 64 off) = false from
        Bool.eq_false_iff.mpr fun hc => hnot_sh ((inAddrRange_iff ..).mp hc)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [read8_of_cells_eq hc_re, FastMem.read8_eq, read8_of_cells_eq hc_sh, ← FastMem.read8_eq]; exact hb0

/-! ### Relocatable VMA Operations (`mmap` alloc, `MAP_FIXED`, `munmap`, `mprotect`, `madvise`) -/

/-- Relocatable `SYS_mmap` allocation agreement: holds universally for EVERY `base` satisfying
    `Arm64.ValidMmapAddr s.mem base size` under extended placement `ρ' := fun k => if k == id then base else ρ k`. -/
private theorem agrees_rel_mmap_alloc {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s)
    {size : Nat} {perm : AsmCore.Perm} {base : BitVec 64}
    (hperm_ok : perm = AsmCore.Perm.rw ∨ perm = AsmCore.Perm.protNone)
    (hsz_max : size ≤ MAX_MMAP_LEN)
    (hid_lt : ps.nextMmapId < MAX_MMAP_REGIONS)
    (hval : Arm64.ValidMmapAddr s.mem base size) :
    let id := ps.nextMmapId
    let sBase := shadowBaseOfId id
    let ρ' : Nat → BitVec 64 := fun k => if k == id then base else ρ k
    let reg : MmapRegion := { id := id, len := size, active := true, perm := perm }
    let fm' := ps.fs.mem.mapZero sBase size perm true
    let mt' := ps.memTags.clearRange sBase size
    let m' :=
      if perm == AsmCore.Perm.protNone then
        (s.mem.mapZero base size).setPermNonFrozen base size AsmCore.Perm.protNone
      else s.mem.mapZero base size
    let ps' : Arm64PartialFastState :=
      mt'.force fun mt'' =>
        { ps with fs := ps.fs.withMem fm', memTags := mt'',
                  mmaps := reg :: ps.mmaps, nextMmapId := id + 1 }
    ps'.Agrees ρ' (s.setMem m') ∧ s.mem.KeepsFrozen m' := by
  obtain ⟨hszPos, hszAlign, hbaseMin, hbaseAlign, hbaseHi, hcm⟩ := hval
  have hshWrap : (shadowBaseOfId ps.nextMmapId).toNat + size ≤ 2 ^ 64 := by
    rw [shadowBaseOfId_toNat hid_lt]
    unfold SHADOW_MMAP_BASE SHADOW_MMAP_STRIDE
    unfold MAX_MMAP_REGIONS at hid_lt; unfold MAX_MMAP_LEN at hsz_max; omega
  have hreWrap : base.toNat + size ≤ 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT at hbaseHi; omega
  have hkf : s.mem.KeepsFrozen (if perm == AsmCore.Perm.protNone then
      (s.mem.mapZero base size).setPermNonFrozen base size AsmCore.Perm.protNone
      else s.mem.mapZero base size) := by
    split
    · exact keepsFrozen_trans (keepsFrozen_mapZero s.mem base size)
        (keepsFrozen_setPermNonFrozen _ base size AsmCore.Perm.protNone)
    · exact keepsFrozen_mapZero s.mem base size
  have hcm_byte : ∀ k < size, (s.mem.perm (base + BitVec.ofNat 64 k)).mapped = false := by
    rw [AsmCore.Mem.canMap, allPerm_iff_forall] at hcm
    intro k hk; simpa using hcm k hk
  have hin_unmap_re : ∀ a : BitVec 64, (a - base).toNat < size → (s.mem.perm a).mapped = false := by
    intro a ha
    have hr := (sub_lt_iff_bounds hreWrap).mp ha
    rw [← bv64_add_sub_toNat hr.1]; exact hcm_byte (a.toNat - base.toNat) (by omega)
  have hin_unmap_sh : ∀ a : BitVec 64, (a - shadowBaseOfId ps.nextMmapId).toNat < size →
      (ps.fs.mem.toMem.perm a).mapped = false := by
    intro a ha
    have hr := (sub_lt_iff_bounds hshWrap).mp ha
    have hge : SHADOW_MMAP_BASE + ps.nextMmapId * SHADOW_MMAP_STRIDE ≤ a.toNat := by
      rw [shadowBaseOfId_toNat hid_lt] at hr; omega
    rw [← FastMem.perm_eq, h.shadowFresh a hge]; rfl
  have hsh_cells : ∀ a : BitVec 64, (ps.fs.mem.mapZero (shadowBaseOfId ps.nextMmapId) size perm true).toMem.cells a =
      if (a - shadowBaseOfId ps.nextMmapId).toNat < size then some (some (perm, { lazyFree := false, anon := true }), 0#8)
      else ps.fs.mem.toMem.cells a := by
    intro a; rw [FastMem.toMem_mapZero]; dsimp only
    by_cases ha : (a - shadowBaseOfId ps.nextMmapId).toNat < size
    · simp only [ha, decide_true, hin_unmap_sh a ha, Bool.not_false, Bool.and_self, ↓reduceIte]
    · simp only [ha, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hre_cells : ∀ a : BitVec 64,
      (if perm == AsmCore.Perm.protNone then
        (s.mem.mapZero base size).setPermNonFrozen base size AsmCore.Perm.protNone
       else s.mem.mapZero base size).cells a =
      if (a - base).toNat < size then some (some (perm, { lazyFree := false, anon := true }), 0#8)
      else s.mem.cells a := by
    intro a
    rcases hperm_ok with rfl | rfl
    · simp only [show (AsmCore.Perm.rw == AsmCore.Perm.protNone) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      rw [mapZero_cells_eq]
      by_cases ha : (a - base).toNat < size
      · simp only [ha, decide_true, hin_unmap_re a ha, Bool.not_false, Bool.and_self, ↓reduceIte]
      · simp only [ha, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · simp only [beq_self_eq_true, ↓reduceIte]
      by_cases ha : (a - base).toNat < size
      · have hmz : (s.mem.mapZero base size).cells a =
            some (some (AsmCore.Perm.rw, { lazyFree := false, anon := true }), 0#8) := by
          rw [mapZero_cells_eq]
          simp only [decide_eq_true ha, hin_unmap_re a ha, Bool.not_false, Bool.and_self, ↓reduceIte]
        rw [setPermNonFrozen_cells_eq, perm_of_cells_some hmz, read8_of_cells_some hmz]
        have hlf : (s.mem.mapZero base size).isLazyFree a = false := by unfold AsmCore.Mem.isLazyFree; rw [hmz]
        have han : (s.mem.mapZero base size).isAnon a = true := by unfold AsmCore.Mem.isAnon; rw [hmz]
        simp only [ha, decide_true, hlf, han, ↓reduceIte]; rfl
      · rw [setPermNonFrozen_cells_eq, mapZero_cells_eq]
        simp only [ha, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  -- Disjointness of `base` from every existing active `r ∈ ps.mmaps` (via `shadowMapped` + `canMap`)
  have hdisj_old : ∀ r ∈ ps.mmaps, r.active = true →
      base.toNat + size ≤ (ρ r.id).toNat ∨ (ρ r.id).toNat + r.len ≤ base.toNat := by
    intro r hr hact
    by_cases hL : base.toNat + size ≤ (ρ r.id).toNat
    · exact Or.inl hL
    by_cases hR : (ρ r.id).toNat + r.len ≤ base.toNat
    · exact Or.inr hR
    exfalso
    have hov : (ρ r.id).toNat < base.toNat + size ∧ base.toNat < (ρ r.id).toNat + r.len := by omega
    let x := max (ρ r.id).toNat base.toNat
    have hrb := h.placementOk.2.2.2.2.1 r hr hact
    have hx_lt : x < Arm64.USER_VA_LIMIT := by dsimp only [x]; omega
    have hx_lt64 : x < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT at hx_lt; omega
    let ax : BitVec 64 := BitVec.ofNat 64 x
    have hax_toNat : ax.toNat = x := by
      dsimp only [ax]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx_lt64]
    have hax_r : ax = ρ r.id + BitVec.ofNat 64 (x - (ρ r.id).toNat) := by
      have hle : (ρ r.id).toNat ≤ ax.toNat := by rw [hax_toNat]; exact Nat.le_max_left _ _
      rw [← hax_toNat]; exact (bv64_add_sub_toNat hle).symm
    have hax_b : ax = base + BitVec.ofNat 64 (x - base.toNat) := by
      have hle : base.toNat ≤ ax.toNat := by rw [hax_toNat]; exact Nat.le_max_right _ _
      rw [← hax_toNat]; exact (bv64_add_sub_toNat hle).symm
    have hoff_r : x - (ρ r.id).toNat < r.len := by dsimp only [x]; omega
    have hoff_b : x - base.toNat < size := by dsimp only [x]; omega
    have hmp_r := h.shadowMapped r hr hact (x - (ρ r.id).toNat) hoff_r
    have hp_r := (h.mmapMem r hr hact (x - (ρ r.id).toNat) hoff_r).1
    have hunm_b := hcm_byte (x - base.toNat) hoff_b
    rw [← hax_r] at hp_r; rw [← hax_b] at hunm_b
    rw [hp_r, hmp_r] at hunm_b; cases hunm_b
  -- Disjointness of `base` from static mapped bytes in `ps.fs.mem`
  have hbase_disj_static : ∀ off < size, ps.fs.mem.perm (base + BitVec.ofNat 64 off) = none := by
    intro off hoff
    have hva : (base + BitVec.ofNat 64 off).toNat < Arm64.USER_VA_LIMIT := by
      rw [bv64_add_ofNat_toNat (by omega)]; omega
    have hnot_in : ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r (base + BitVec.ofNat 64 off) := by
      intro r hr ⟨hact, hlo, hhi⟩
      rw [bv64_add_ofNat_toNat (by omega)] at hlo hhi
      rcases hdisj_old r hr hact with hL | hR <;> omega
    have hp_eq := (h.staticMem _ hva hnot_in).1
    have hunm := hcm_byte off hoff
    rw [hp_eq] at hunm
    cases hp : ps.fs.mem.perm (base + BitVec.ofNat 64 off) with
    | none => rfl
    | some _ => rw [hp] at hunm; cases hunm
  have henv : ∀ k < ps.nextMmapId, (fun k => if k == ps.nextMmapId then base else ρ k) k = ρ k := fun k hk => by
    dsimp only
    have hne : (k == ps.nextMmapId) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hnot_sh_user : ∀ a : BitVec 64, a.toNat < Arm64.USER_VA_LIMIT →
      ¬ ((a - shadowBaseOfId ps.nextMmapId).toNat < size) := by
    intro a ha hlt
    have hr := (sub_lt_iff_bounds hshWrap).mp hlt
    have hge := shadowBaseOfId_ge_userVaLimit userVaLimit_le_shadowBase hid_lt
    omega
  have hfresh_id : ∀ r ∈ ps.mmaps, r.id ≠ ps.nextMmapId := fun r hr => by
    have := h.mmapIdsLt r hr; omega
  refine ⟨?_, hkf⟩
  simp only [PartialMemTags.force_eq, Arm64FastState.withMem]
  refine
    { status := h.status, pc := h.pc, sp := h.sp, tpidrEl0 := h.tpidrEl0, dit := h.dit,
      exclFails := h.exclFails, pstate := h.pstate, fpsr := h.fpsr
      gprs := fun i hi => RegTag.agrees_of_env_eq (h.gprTagsIdsLt i hi) henv (h.gprs i hi)
      vregs := fun i => VRegTag.agrees_of_env_eq (h.vregTagsIdsLt i) henv (h.vregs i)
      fs := h.fs, brkStart := h.brkStart, brk := h.brk,
      physMemAvail := h.physMemAvail, trace := h.trace, sigActions := h.sigActions,
      sigAltStack := h.sigAltStack, sigMask := h.sigMask, sigPending := h.sigPending,
      sigInv := h.sigInv
      userVa := fun a hm => by
        dsimp only [Arm64.CpuState.setMem] at hm
        by_cases hlt : (a - base).toNat < size
        · have hr := (sub_lt_iff_bounds hreWrap).mp hlt; omega
        · have hce : (if perm == AsmCore.Perm.protNone then
              (s.mem.mapZero base size).setPermNonFrozen base size AsmCore.Perm.protNone
            else s.mem.mapZero base size).cells a = s.mem.cells a := by
            rw [hre_cells a]; simp only [hlt, ↓reduceIte]
          rw [perm_of_cells_eq hce] at hm; exact h.userVa a hm
      mmapsWf := ⟨fun r hr => by
          rcases List.mem_cons.mp hr with rfl | hold
          · exact ⟨hid_lt, hszPos, hszAlign, hsz_max⟩
          · exact h.mmapsWf.1 r hold,
        List.pairwise_cons.mpr ⟨fun r hr => (hfresh_id r hr).symm, h.mmapsWf.2⟩⟩
      placementOk := MmapPlacementOk.alloc h.placementOk hfresh_id hszPos hszAlign hsz_max
        hbaseAlign hbaseMin hbaseHi hdisj_old
      mmapIdsLt := fun r hr => by
        dsimp only at hr ⊢
        rcases List.mem_cons.mp hr with rfl | hold
        · dsimp only; omega
        · have := h.mmapIdsLt r hold; omega
      nextMmapIdLe := by dsimp only; omega
      gprTagsIdsLt := fun i hi => RegTag.idsLt_mono (by dsimp only; omega) (h.gprTagsIdsLt i hi)
      vregTagsIdsLt := fun i => VRegTag.idsLt_mono (by dsimp only; omega) (h.vregTagsIdsLt i)
      memTagsIdsLt := PartialMemTags.idsLt_clearRange (shadowBaseOfId ps.nextMmapId) size
        (fun a => ByteTag.idsLt_mono (by dsimp only; omega) (h.memTagsIdsLt a))
      staticMem := fun a hva hno => ?_
      mmapMem := fun r hr hact off hoff => ?_
      relDisjointStatic := fun r hr hact off hoff => ?_
      shadowMapped := fun r hr hact off hoff => ?_
      gapUnmapped := fun a hlo hhi hno => by
        dsimp only [Arm64.CpuState.setMem] at hlo hhi ⊢
        rw [hre_cells a]
        have hnot_new : ¬ ((a - base).toNat < size) := fun hlt => by
          have hr := (sub_lt_iff_bounds hreWrap).mp hlt
          apply hno { id := ps.nextMmapId, len := size, active := true, perm := perm } List.mem_cons_self
          exact ⟨rfl, by simp [hr.1], by simp [hr.2]⟩
        simp only [hnot_new, ↓reduceIte]
        apply h.gapUnmapped a hlo hhi
        intro r hr hin
        apply hno r (List.mem_cons_of_mem _ hr)
        have heq := henv r.id (h.mmapIdsLt r hr)
        dsimp only at heq
        exact ⟨hin.1, by dsimp only; rw [heq]; exact hin.2.1, by dsimp only; rw [heq]; exact hin.2.2⟩
      shadowGapUnmapped := fun a hlo hhi => by
        dsimp only at hlo hhi ⊢
        have hva : a.toNat < Arm64.USER_VA_LIMIT := Nat.lt_of_lt_of_le hhi h.placementOk.2.2.1
        have hce : (ps.fs.mem.mapZero (shadowBaseOfId ps.nextMmapId) size perm true).toMem.cells a =
            ps.fs.mem.toMem.cells a := by
          rw [hsh_cells a]; simp only [hnot_sh_user a hva, ↓reduceIte]
        rw [FastMem.perm_eq, perm_of_cells_eq hce, ← FastMem.perm_eq]
        exact h.shadowGapUnmapped a hlo hhi
      shadowFresh := fun a hfr => by
        dsimp only at hfr ⊢
        have hnot : ¬ ((a - shadowBaseOfId ps.nextMmapId).toNat < size) := fun hlt => by
          have hr := (sub_lt_iff_bounds hshWrap).mp hlt
          rw [shadowBaseOfId_toNat hid_lt] at hr
          have hmul : (ps.nextMmapId + 1) * SHADOW_MMAP_STRIDE =
              ps.nextMmapId * SHADOW_MMAP_STRIDE + SHADOW_MMAP_STRIDE := by
            rw [Nat.add_mul, Nat.one_mul]
          unfold SHADOW_MMAP_STRIDE at hmul hfr hr; unfold MAX_MMAP_LEN at hsz_max; omega
        have hce : (ps.fs.mem.mapZero (shadowBaseOfId ps.nextMmapId) size perm true).toMem.cells a =
            ps.fs.mem.toMem.cells a := by
          rw [hsh_cells a]; simp only [hnot, ↓reduceIte]
        rw [FastMem.perm_eq, perm_of_cells_eq hce, ← FastMem.perm_eq]
        apply h.shadowFresh a
        have hmul : (ps.nextMmapId + 1) * SHADOW_MMAP_STRIDE =
            ps.nextMmapId * SHADOW_MMAP_STRIDE + SHADOW_MMAP_STRIDE := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      permSound := FastMem.permSound_mapZero h.permSound (shadowBaseOfId ps.nextMmapId) size perm true
      noLazyFree := FastMem.noLazyFree_mapZero h.noLazyFree (shadowBaseOfId ps.nextMmapId) size perm true
      decCacheInv := DecCache.inv_of_keepsFrozen hkf h.decCacheInv
      brkBounds := h.brkBounds }
  · dsimp only [Arm64.CpuState.setMem]
    have hnot_new : ¬ ((a - base).toNat < size) := fun hlt => by
      have hr := (sub_lt_iff_bounds hreWrap).mp hlt
      apply hno { id := ps.nextMmapId, len := size, active := true, perm := perm } List.mem_cons_self
      exact ⟨rfl, by simp [hr.1], by simp [hr.2]⟩
    have hnot_old : ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a := fun r hr hin => by
      apply hno r (List.mem_cons_of_mem _ hr)
      have heq := henv r.id (h.mmapIdsLt r hr)
      dsimp only at heq
      exact ⟨hin.1, by dsimp only; rw [heq]; exact hin.2.1, by dsimp only; rw [heq]; exact hin.2.2⟩
    have hnot_sh := hnot_sh_user a hva
    have hc_re : (if perm == AsmCore.Perm.protNone then
        (s.mem.mapZero base size).setPermNonFrozen base size AsmCore.Perm.protNone
      else s.mem.mapZero base size).cells a = s.mem.cells a := by
      rw [hre_cells a]; simp only [hnot_new, ↓reduceIte]
    have hc_sh : (ps.fs.mem.mapZero (shadowBaseOfId ps.nextMmapId) size perm true).toMem.cells a =
        ps.fs.mem.toMem.cells a := by
      rw [hsh_cells a]; simp only [hnot_sh, ↓reduceIte]
    obtain ⟨hp0, hv0, hb0⟩ := h.staticMem a hva hnot_old
    refine ⟨?_, ?_, fun hmp => ?_⟩
    · rw [perm_of_cells_eq hc_re, FastMem.perm_eq, perm_of_cells_eq hc_sh, ← FastMem.perm_eq]; exact hp0
    · rw [vmMeta_of_cells_eq hc_re, FastMem.vmMeta_eq, vmMeta_of_cells_eq hc_sh, ← FastMem.vmMeta_eq]; exact hv0
    · rw [FastMem.perm_eq, perm_of_cells_eq hc_sh, ← FastMem.perm_eq] at hmp
      rw [PartialMemTags.get_clearRange, show inAddrRange (shadowBaseOfId ps.nextMmapId) size a = false from
        Bool.eq_false_iff.mpr fun hc => hnot_sh ((inAddrRange_iff ..).mp hc)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [read8_of_cells_eq hc_re, FastMem.read8_eq, read8_of_cells_eq hc_sh, ← FastMem.read8_eq]
      exact ByteTag.agrees_of_env_eq (h.memTagsIdsLt a) henv (hb0 hmp)
  · dsimp only [Arm64.CpuState.setMem] at hr hoff ⊢
    rcases List.mem_cons.mp hr with rfl | hold
    · dsimp only at hoff ⊢
      simp only [beq_self_eq_true, ↓reduceIte]
      have hin_re : (base + BitVec.ofNat 64 off - base).toNat < size := by
        rw [bv64_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold MAX_MMAP_LEN at hsz_max; omega)]
        exact hoff
      have hin_sh : (shadowBaseOfId ps.nextMmapId + BitVec.ofNat 64 off - shadowBaseOfId ps.nextMmapId).toNat < size := by
        rw [bv64_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold MAX_MMAP_LEN at hsz_max; omega)]
        exact hoff
      have hc_re : (if perm == AsmCore.Perm.protNone then
          (s.mem.mapZero base size).setPermNonFrozen base size AsmCore.Perm.protNone
        else s.mem.mapZero base size).cells (base + BitVec.ofNat 64 off) =
          some (some (perm, { lazyFree := false, anon := true }), 0#8) := by
        rw [hre_cells]; simp only [hin_re, ↓reduceIte]
      have hc_sh : (ps.fs.mem.mapZero (shadowBaseOfId ps.nextMmapId) size perm true).toMem.cells
          (shadowBaseOfId ps.nextMmapId + BitVec.ofNat 64 off) =
          some (some (perm, { lazyFree := false, anon := true }), 0#8) := by
        rw [hsh_cells]; simp only [hin_sh, ↓reduceIte]
      dsimp only [MmapRegion.shadowBase]
      refine ⟨?_, ?_, ?_⟩
      · rw [perm_of_cells_some hc_re, FastMem.perm_eq, perm_of_cells_some hc_sh]
      · rw [vmMeta_of_cells_some hc_re, FastMem.vmMeta_eq, vmMeta_of_cells_some hc_sh]
      · rw [PartialMemTags.get_clearRange, show inAddrRange (shadowBaseOfId ps.nextMmapId) size
            (shadowBaseOfId ps.nextMmapId + BitVec.ofNat 64 off) = true from
          (inAddrRange_iff ..).mpr hin_sh]
        simp only [↓reduceIte, ByteTag.agrees]
        rw [read8_of_cells_some hc_re, FastMem.read8_eq, read8_of_cells_some hc_sh]
    · have heq := henv r.id (h.mmapIdsLt r hold)
      dsimp only at heq
      rw [heq]
      have hrv := h.mmapsWf.1 r hold
      have hnot_re : ¬ ((ρ r.id + BitVec.ofNat 64 off - base).toNat < size) := fun hlt => by
        have hrng := (sub_lt_iff_bounds hreWrap).mp hlt
        rw [MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hold hact hoff] at hrng
        rcases hdisj_old r hold hact with hL | hR <;> omega
      have hnot_sh : ¬ ((r.shadowBase + BitVec.ofNat 64 off - shadowBaseOfId ps.nextMmapId).toNat < size) := by
        have hs0 : shadowBaseOfId ps.nextMmapId = shadowBaseOfId ps.nextMmapId + 0#64 := by simp
        rw [hs0]
        exact shadowBase_add_disjoint_of_ne hrv hid_lt (hfresh_id r hold) hoff
          (by simpa using hsz_max) (by rwa [← hs0])
      have hc_re : (if perm == AsmCore.Perm.protNone then
          (s.mem.mapZero base size).setPermNonFrozen base size AsmCore.Perm.protNone
        else s.mem.mapZero base size).cells (ρ r.id + BitVec.ofNat 64 off) =
          s.mem.cells (ρ r.id + BitVec.ofNat 64 off) := by
        rw [hre_cells]; simp only [hnot_re, ↓reduceIte]
      have hc_sh : (ps.fs.mem.mapZero (shadowBaseOfId ps.nextMmapId) size perm true).toMem.cells
          (r.shadowBase + BitVec.ofNat 64 off) =
          ps.fs.mem.toMem.cells (r.shadowBase + BitVec.ofNat 64 off) := by
        rw [hsh_cells]; simp only [hnot_sh, ↓reduceIte]
      obtain ⟨hp0, hv0, hb0⟩ := h.mmapMem r hold hact off hoff
      refine ⟨?_, ?_, ?_⟩
      · rw [perm_of_cells_eq hc_re, FastMem.perm_eq, perm_of_cells_eq hc_sh, ← FastMem.perm_eq]; exact hp0
      · rw [vmMeta_of_cells_eq hc_re, FastMem.vmMeta_eq, vmMeta_of_cells_eq hc_sh, ← FastMem.vmMeta_eq]; exact hv0
      · rw [PartialMemTags.get_clearRange, show inAddrRange (shadowBaseOfId ps.nextMmapId) size
            (r.shadowBase + BitVec.ofNat 64 off) = false from
          Bool.eq_false_iff.mpr fun hc => hnot_sh ((inAddrRange_iff ..).mp hc)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [read8_of_cells_eq hc_re, FastMem.read8_eq, read8_of_cells_eq hc_sh, ← FastMem.read8_eq]
        exact ByteTag.agrees_of_env_eq (h.memTagsIdsLt _) henv hb0
  · dsimp only at hr hoff ⊢
    rcases List.mem_cons.mp hr with rfl | hold
    · dsimp only at hoff ⊢
      simp only [beq_self_eq_true, ↓reduceIte]
      have hva : (base + BitVec.ofNat 64 off).toNat < Arm64.USER_VA_LIMIT := by
        rw [bv64_add_ofNat_toNat (by omega)]; omega
      have hce : (ps.fs.mem.mapZero (shadowBaseOfId ps.nextMmapId) size perm true).toMem.cells
          (base + BitVec.ofNat 64 off) = ps.fs.mem.toMem.cells (base + BitVec.ofNat 64 off) := by
        rw [hsh_cells]; simp only [hnot_sh_user _ hva, ↓reduceIte]
      rw [FastMem.perm_eq, perm_of_cells_eq hce, ← FastMem.perm_eq]
      exact hbase_disj_static off hoff
    · have heq := henv r.id (h.mmapIdsLt r hold)
      dsimp only at heq
      rw [heq]
      have hrb := h.placementOk.2.2.2.2.1 r hold hact
      have hva : (ρ r.id + BitVec.ofNat 64 off).toNat < Arm64.USER_VA_LIMIT := by
        rw [MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hold hact hoff]; omega
      have hce : (ps.fs.mem.mapZero (shadowBaseOfId ps.nextMmapId) size perm true).toMem.cells
          (ρ r.id + BitVec.ofNat 64 off) = ps.fs.mem.toMem.cells (ρ r.id + BitVec.ofNat 64 off) := by
        rw [hsh_cells]; simp only [hnot_sh_user _ hva, ↓reduceIte]
      rw [FastMem.perm_eq, perm_of_cells_eq hce, ← FastMem.perm_eq]
      exact h.relDisjointStatic r hold hact off hoff
  · dsimp only at hr hoff ⊢
    rcases List.mem_cons.mp hr with rfl | hold
    · dsimp only [MmapRegion.shadowBase] at hoff ⊢
      have hin_sh : (shadowBaseOfId ps.nextMmapId + BitVec.ofNat 64 off - shadowBaseOfId ps.nextMmapId).toNat < size := by
        rw [bv64_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold MAX_MMAP_LEN at hsz_max; omega)]
        exact hoff
      have hcs : (ps.fs.mem.mapZero (shadowBaseOfId ps.nextMmapId) size perm true).toMem.cells
          (shadowBaseOfId ps.nextMmapId + BitVec.ofNat 64 off) =
          some (some (perm, { lazyFree := false, anon := true }), 0#8) := by
        rw [hsh_cells]; simp only [hin_sh, ↓reduceIte]
      rw [FastMem.perm_eq, perm_of_cells_some hcs]; rfl
    · have hrv := h.mmapsWf.1 r hold
      have hnot_sh : ¬ ((r.shadowBase + BitVec.ofNat 64 off - shadowBaseOfId ps.nextMmapId).toNat < size) := by
        have hs0 : shadowBaseOfId ps.nextMmapId = shadowBaseOfId ps.nextMmapId + 0#64 := by simp
        rw [hs0]
        exact shadowBase_add_disjoint_of_ne hrv hid_lt (hfresh_id r hold) hoff
          (by simpa using hsz_max) (by rwa [← hs0])
      have hce : (ps.fs.mem.mapZero (shadowBaseOfId ps.nextMmapId) size perm true).toMem.cells
          (r.shadowBase + BitVec.ofNat 64 off) = ps.fs.mem.toMem.cells (r.shadowBase + BitVec.ofNat 64 off) := by
        rw [hsh_cells]; simp only [hnot_sh, ↓reduceIte]
      rw [FastMem.perm_eq, perm_of_cells_eq hce, ← FastMem.perm_eq]
      exact h.shadowMapped r hold hact off hoff

/-- Full-region relocatable `SYS_munmap` agreement. -/
private theorem agrees_rel_munmap_full {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s)
    {r0 : MmapRegion} (hlu : lookupMmapRegion ps.mmaps r0.id = some r0)
    (hact0 : r0.active = true)
    (hnfrz : ps.fs.mem.fastAllNonFrozen r0.shadowBase r0.len = true) :
    let fm' := ps.fs.mem.unmapNonFrozen r0.shadowBase r0.len
    let mt' := ps.memTags.clearRange r0.shadowBase r0.len
    let m' := s.mem.unmapNonFrozen (ρ r0.id) r0.len
    let ps' : Arm64PartialFastState :=
      mt'.force fun mt'' =>
        { ps with fs := ps.fs.withMem fm', memTags := mt'',
                  mmaps := deactivateMmapRegion ps.mmaps r0.id }
    ps'.Agrees ρ (s.setMem m') ∧ s.mem.KeepsFrozen m' := by
  obtain ⟨hr0_mem, _⟩ := lookupMmapRegion_mem hlu
  have hr0_v := h.mmapsWf.1 r0 hr0_mem
  have hr0_b := h.placementOk.2.2.2.2.1 r0 hr0_mem hact0
  have hshWrap : r0.shadowBase.toNat + r0.len ≤ 2 ^ 64 := by
    dsimp only [MmapRegion.shadowBase]; rw [shadowBaseOfId_toNat hr0_v.1]
    have h1 := hr0_v.1; have h2 := hr0_v.2.2.2
    unfold SHADOW_MMAP_BASE SHADOW_MMAP_STRIDE MAX_MMAP_REGIONS MAX_MMAP_LEN at *; omega
  have hreWrap : (ρ r0.id).toNat + r0.len ≤ 2 ^ 64 := by
    have hlim := h.placementOk.2.2.2.1; unfold Arm64.USER_VA_LIMIT at hr0_b; omega
  have hkf := keepsFrozen_unmapNonFrozen s.mem (ρ r0.id) r0.len
  have hnfrz_sh : ∀ k < r0.len, (!(ps.fs.mem.perm (r0.shadowBase + BitVec.ofNat 64 k)).frozen) = true := by
    rw [FastMem.fastAllNonFrozen_eq h.permSound, allPerm_iff_forall] at hnfrz
    intro k hk; rw [FastMem.perm_eq]; exact hnfrz k hk
  have hnfrz_re : ∀ k < r0.len, (!(s.mem.perm (ρ r0.id + BitVec.ofNat 64 k)).frozen) = true := fun k hk => by
    rw [(h.mmapMem r0 hr0_mem hact0 k hk).1]; exact hnfrz_sh k hk
  have hsh_cells : ∀ a : BitVec 64, (ps.fs.mem.unmapNonFrozen r0.shadowBase r0.len).toMem.cells a =
      if (a - r0.shadowBase).toNat < r0.len && !(ps.fs.mem.toMem.perm a).frozen then none
      else ps.fs.mem.toMem.cells a := fun a => by
    rw [FastMem.toMem_unmapNonFrozen]; rfl
  have hnot_sh_user : ∀ a : BitVec 64, a.toNat < Arm64.USER_VA_LIMIT →
      ¬ ((a - r0.shadowBase).toNat < r0.len) := fun a ha hlt => by
    have hr := (sub_lt_iff_bounds hshWrap).mp hlt
    have hge := shadowBaseOfId_ge_userVaLimit userVaLimit_le_shadowBase hr0_v.1
    dsimp only [MmapRegion.shadowBase] at hr; omega
  have hdeact_active : ∀ r' ∈ deactivateMmapRegion ps.mmaps r0.id, r'.active = true →
      r' ∈ ps.mmaps ∧ r'.id ≠ r0.id := by
    intro r' hr' hact'
    obtain ⟨r, hr, hreq⟩ := mem_deactivateMmapRegion_iff.mp hr'
    cases heq : (r.id == r0.id)
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hreq; subst hreq
      exact ⟨hr, fun h => by rw [beq_iff_eq.mpr h] at heq; cases heq⟩
    · simp only [heq, ↓reduceIte] at hreq; subst hreq; simp at hact'
  have hdeact_pw : ∀ l : List MmapRegion,
      List.Pairwise (fun r1 r2 => r1.id ≠ r2.id) l →
      List.Pairwise (fun r1 r2 => r1.id ≠ r2.id) (deactivateMmapRegion l r0.id) := by
    intro l hpw
    induction l with
    | nil => exact List.Pairwise.nil
    | cons hd tl ih =>
      obtain ⟨hneq, htl⟩ := List.pairwise_cons.mp hpw
      simp only [deactivateMmapRegion]
      have hbody : ∀ r' ∈ deactivateMmapRegion tl r0.id, hd.id ≠ r'.id := by
        intro r' hr'
        obtain ⟨r, hr, hreq⟩ := mem_deactivateMmapRegion_iff.mp hr'
        have hid : r'.id = r.id := by cases h1 : (r.id == r0.id) <;> simp [h1] at hreq <;> simp [hreq]
        rw [hid]; exact hneq r hr
      split
      · exact List.pairwise_cons.mpr ⟨hbody, ih htl⟩
      · exact List.pairwise_cons.mpr ⟨hbody, ih htl⟩
  refine ⟨?_, hkf⟩
  simp only [PartialMemTags.force_eq, Arm64FastState.withMem]
  refine
    { status := h.status, pc := h.pc, sp := h.sp, tpidrEl0 := h.tpidrEl0, dit := h.dit,
      exclFails := h.exclFails, pstate := h.pstate, fpsr := h.fpsr, gprs := h.gprs,
      vregs := h.vregs, fs := h.fs, brkStart := h.brkStart, brk := h.brk,
      physMemAvail := h.physMemAvail, trace := h.trace, sigActions := h.sigActions,
      sigAltStack := h.sigAltStack, sigMask := h.sigMask, sigPending := h.sigPending,
      sigInv := h.sigInv
      userVa := fun a hm => by
        dsimp only [Arm64.CpuState.setMem] at hm
        by_cases hc : ((a - ρ r0.id).toNat < r0.len && !(s.mem.perm a).frozen) = true
        · have hcn : (s.mem.unmapNonFrozen (ρ r0.id) r0.len).cells a = none := by
            rw [unmapNonFrozen_cells_eq]; simp only [hc, ↓reduceIte]
          rw [perm_of_cells_none hcn] at hm; cases hm
        · have hce : (s.mem.unmapNonFrozen (ρ r0.id) r0.len).cells a = s.mem.cells a := by
            rw [unmapNonFrozen_cells_eq]; simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
          rw [perm_of_cells_eq hce] at hm; exact h.userVa a hm
      mmapsWf := ⟨fun r' hr' => by
          obtain ⟨r, hr, hreq⟩ := mem_deactivateMmapRegion_iff.mp hr'
          cases heq : (r.id == r0.id)
          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hreq; rw [hreq]; exact h.mmapsWf.1 r hr
          · simp only [heq, ↓reduceIte] at hreq; rw [hreq]; exact h.mmapsWf.1 r hr,
        hdeact_pw ps.mmaps h.mmapsWf.2⟩
      placementOk := MmapPlacementOk.deactivate h.placementOk r0.id
      mmapIdsLt := fun r' hr' => by
        obtain ⟨r, hr, hreq⟩ := mem_deactivateMmapRegion_iff.mp hr'
        cases heq : (r.id == r0.id)
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hreq; rw [hreq]; exact h.mmapIdsLt r hr
        · simp only [heq, ↓reduceIte] at hreq; rw [hreq]; exact h.mmapIdsLt r hr
      nextMmapIdLe := h.nextMmapIdLe, gprTagsIdsLt := h.gprTagsIdsLt,
      vregTagsIdsLt := h.vregTagsIdsLt,
      memTagsIdsLt := PartialMemTags.idsLt_clearRange r0.shadowBase r0.len h.memTagsIdsLt
      staticMem := fun a hva hno => ?_
      mmapMem := fun r hr hact off hoff => ?_
      relDisjointStatic := fun r hr hact off hoff => ?_
      shadowMapped := fun r hr hact off hoff => ?_
      gapUnmapped := fun a hlo hhi hno => by
        dsimp only [Arm64.CpuState.setMem]
        by_cases hin0 : (a - ρ r0.id).toNat < r0.len
        · have hr := (sub_lt_iff_bounds hreWrap).mp hin0
          have hnf := hnfrz_re (a.toNat - (ρ r0.id).toNat) (by omega)
          rw [bv64_add_sub_toNat hr.1] at hnf
          rw [unmapNonFrozen_cells_eq]; simp only [decide_eq_true hin0, hnf, Bool.and_self, ↓reduceIte]
        · rw [unmapNonFrozen_cells_eq]
          simp only [decide_eq_false hin0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          apply h.gapUnmapped a hlo hhi
          intro r hr hin
          by_cases hid : r.id = r0.id
          · have hr_eq : r = r0 := by
              have hlu1 := lookupMmapRegion_of_mem_pairwise h.mmapsWf.2 hr
              rw [hid, hlu] at hlu1; exact Option.some.inj hlu1.symm
            subst hr_eq
            exact hin0 ((sub_lt_iff_bounds hreWrap).mpr ⟨hin.2.1, hin.2.2⟩)
          · apply hno r (mem_deactivateMmapRegion_iff.mpr ⟨r, hr, by simp [beq_eq_false_iff_ne.mpr hid]⟩)
            exact hin
      shadowGapUnmapped := fun a hlo hhi => by
        dsimp only
        have hva : a.toNat < Arm64.USER_VA_LIMIT := Nat.lt_of_lt_of_le hhi h.placementOk.2.2.1
        have hce : (ps.fs.mem.unmapNonFrozen r0.shadowBase r0.len).toMem.cells a = ps.fs.mem.toMem.cells a := by
          rw [hsh_cells a]; simp only [decide_eq_false (hnot_sh_user a hva), Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [FastMem.perm_eq, perm_of_cells_eq hce, ← FastMem.perm_eq]
        exact h.shadowGapUnmapped a hlo hhi
      shadowFresh := fun a hfr => by
        dsimp only
        by_cases hc : ((a - r0.shadowBase).toNat < r0.len && !(ps.fs.mem.toMem.perm a).frozen) = true
        · have hcn : (ps.fs.mem.unmapNonFrozen r0.shadowBase r0.len).toMem.cells a = none := by
            rw [hsh_cells a]; simp only [hc, ↓reduceIte]
          rw [FastMem.perm_eq]; exact perm_of_cells_none hcn
        · have hce : (ps.fs.mem.unmapNonFrozen r0.shadowBase r0.len).toMem.cells a = ps.fs.mem.toMem.cells a := by
            rw [hsh_cells a]; simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
          rw [FastMem.perm_eq, perm_of_cells_eq hce, ← FastMem.perm_eq]
          exact h.shadowFresh a hfr
      permSound := FastMem.permSound_unmapNonFrozen h.permSound r0.shadowBase r0.len
      noLazyFree := FastMem.noLazyFree_unmapNonFrozen h.noLazyFree r0.shadowBase r0.len
      decCacheInv := DecCache.inv_of_keepsFrozen hkf h.decCacheInv
      brkBounds := h.brkBounds }
  · dsimp only [Arm64.CpuState.setMem]
    have hnot_sh := hnot_sh_user a hva
    by_cases hin0 : (a - ρ r0.id).toNat < r0.len
    · have hr := (sub_lt_iff_bounds hreWrap).mp hin0
      have hnf := hnfrz_re (a.toNat - (ρ r0.id).toNat) (by omega)
      rw [bv64_add_sub_toNat hr.1] at hnf
      have hc_re : (s.mem.unmapNonFrozen (ρ r0.id) r0.len).cells a = none := by
        rw [unmapNonFrozen_cells_eq]; simp only [decide_eq_true hin0, hnf, Bool.and_self, ↓reduceIte]
      have hp_re := perm_of_cells_none hc_re
      have hv_re := vmMeta_of_cells_none hc_re
      have hp_old_sh : ps.fs.mem.perm a = none := by
        have hds := h.relDisjointStatic r0 hr0_mem hact0 (a.toNat - (ρ r0.id).toNat) (by omega)
        rwa [bv64_add_sub_toNat hr.1] at hds
      have hc_sh : (ps.fs.mem.unmapNonFrozen r0.shadowBase r0.len).toMem.cells a = ps.fs.mem.toMem.cells a := by
        rw [hsh_cells a]; simp only [decide_eq_false hnot_sh, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hp_sh : (ps.fs.mem.unmapNonFrozen r0.shadowBase r0.len).perm a = none := by
        rw [FastMem.perm_eq, perm_of_cells_eq hc_sh, ← FastMem.perm_eq]; exact hp_old_sh
      have hv_sh := fastMem_vmMeta_eq_none_of_perm_eq_none hp_sh
      exact ⟨by rw [hp_re, hp_sh], by rw [hv_re, hv_sh], fun hmp => by rw [hp_sh] at hmp; cases hmp⟩
    · have hnot_old : ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a := by
        intro r hr hin
        by_cases hid : r.id = r0.id
        · have hr_eq : r = r0 := by
            have hlu1 := lookupMmapRegion_of_mem_pairwise h.mmapsWf.2 hr
            rw [hid, hlu] at hlu1; exact Option.some.inj hlu1.symm
          subst hr_eq
          exact hin0 ((sub_lt_iff_bounds hreWrap).mpr ⟨hin.2.1, hin.2.2⟩)
        · exact hno r (mem_deactivateMmapRegion_iff.mpr ⟨r, hr, by simp [beq_eq_false_iff_ne.mpr hid]⟩) hin
      obtain ⟨hp0, hv0, hb0⟩ := h.staticMem a hva hnot_old
      have hc_re : (s.mem.unmapNonFrozen (ρ r0.id) r0.len).cells a = s.mem.cells a := by
        rw [unmapNonFrozen_cells_eq]; simp only [decide_eq_false hin0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hc_sh : (ps.fs.mem.unmapNonFrozen r0.shadowBase r0.len).toMem.cells a = ps.fs.mem.toMem.cells a := by
        rw [hsh_cells a]; simp only [decide_eq_false hnot_sh, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, fun hmp => ?_⟩
      · rw [perm_of_cells_eq hc_re, FastMem.perm_eq, perm_of_cells_eq hc_sh, ← FastMem.perm_eq]; exact hp0
      · rw [vmMeta_of_cells_eq hc_re, FastMem.vmMeta_eq, vmMeta_of_cells_eq hc_sh, ← FastMem.vmMeta_eq]; exact hv0
      · rw [FastMem.perm_eq, perm_of_cells_eq hc_sh, ← FastMem.perm_eq] at hmp
        rw [PartialMemTags.get_clearRange, show inAddrRange r0.shadowBase r0.len a = false from
          Bool.eq_false_iff.mpr fun hc => hnot_sh ((inAddrRange_iff ..).mp hc)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [read8_of_cells_eq hc_re, FastMem.read8_eq, read8_of_cells_eq hc_sh, ← FastMem.read8_eq]
        exact hb0 hmp
  · dsimp only [Arm64.CpuState.setMem]
    obtain ⟨hr_old, hne⟩ := hdeact_active r hr hact
    have hrv := h.mmapsWf.1 r hr_old
    have hnot_re : ¬ ((ρ r.id + BitVec.ofNat 64 off - ρ r0.id).toNat < r0.len) := fun hlt => by
      have hrng := (sub_lt_iff_bounds hreWrap).mp hlt
      rw [MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hr_old hact hoff] at hrng
      rcases h.placementOk.2.2.2.2.2 r hr_old r0 hr0_mem hact hact0 hne with hL | hR <;> omega
    have hnot_sh : ¬ ((r.shadowBase + BitVec.ofNat 64 off - r0.shadowBase).toNat < r0.len) := by
      have hs0 : r0.shadowBase = shadowBaseOfId r0.id + 0#64 := by dsimp only [MmapRegion.shadowBase]; simp
      rw [hs0]
      exact shadowBase_add_disjoint_of_ne hrv hr0_v.1 hne hoff
        (by simpa using hr0_v.2.2.2) (by rwa [← hs0])
    obtain ⟨hp0, hv0, hb0⟩ := h.mmapMem r hr_old hact off hoff
    have hc_re : (s.mem.unmapNonFrozen (ρ r0.id) r0.len).cells (ρ r.id + BitVec.ofNat 64 off) =
        s.mem.cells (ρ r.id + BitVec.ofNat 64 off) := by
      rw [unmapNonFrozen_cells_eq]; simp only [decide_eq_false hnot_re, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hc_sh : (ps.fs.mem.unmapNonFrozen r0.shadowBase r0.len).toMem.cells (r.shadowBase + BitVec.ofNat 64 off) =
        ps.fs.mem.toMem.cells (r.shadowBase + BitVec.ofNat 64 off) := by
      rw [hsh_cells]; simp only [decide_eq_false hnot_sh, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [perm_of_cells_eq hc_re, FastMem.perm_eq, perm_of_cells_eq hc_sh, ← FastMem.perm_eq]; exact hp0
    · rw [vmMeta_of_cells_eq hc_re, FastMem.vmMeta_eq, vmMeta_of_cells_eq hc_sh, ← FastMem.vmMeta_eq]; exact hv0
    · rw [PartialMemTags.get_clearRange, show inAddrRange r0.shadowBase r0.len (r.shadowBase + BitVec.ofNat 64 off) = false from
        Bool.eq_false_iff.mpr fun hc => hnot_sh ((inAddrRange_iff ..).mp hc)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [read8_of_cells_eq hc_re, FastMem.read8_eq, read8_of_cells_eq hc_sh, ← FastMem.read8_eq]; exact hb0
  · dsimp only
    obtain ⟨hr_old, _⟩ := hdeact_active r hr hact
    by_cases hc : ((ρ r.id + BitVec.ofNat 64 off - r0.shadowBase).toNat < r0.len &&
        !(ps.fs.mem.toMem.perm (ρ r.id + BitVec.ofNat 64 off)).frozen) = true
    · have hcn : (ps.fs.mem.unmapNonFrozen r0.shadowBase r0.len).toMem.cells (ρ r.id + BitVec.ofNat 64 off) = none := by
        rw [hsh_cells]; simp only [hc, ↓reduceIte]
      rw [FastMem.perm_eq]; exact perm_of_cells_none hcn
    · have hce : (ps.fs.mem.unmapNonFrozen r0.shadowBase r0.len).toMem.cells (ρ r.id + BitVec.ofNat 64 off) =
          ps.fs.mem.toMem.cells (ρ r.id + BitVec.ofNat 64 off) := by
        rw [hsh_cells]; simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
      rw [FastMem.perm_eq, perm_of_cells_eq hce, ← FastMem.perm_eq]
      exact h.relDisjointStatic r hr_old hact off hoff
  · dsimp only
    obtain ⟨hr_old, hne⟩ := hdeact_active r hr hact
    have hrv := h.mmapsWf.1 r hr_old
    have hnot_sh : ¬ ((r.shadowBase + BitVec.ofNat 64 off - r0.shadowBase).toNat < r0.len) := by
      have hs0 : r0.shadowBase = shadowBaseOfId r0.id + 0#64 := by dsimp only [MmapRegion.shadowBase]; simp
      rw [hs0]
      exact shadowBase_add_disjoint_of_ne hrv hr0_v.1 hne hoff
        (by simpa using hr0_v.2.2.2) (by rwa [← hs0])
    have hce : (ps.fs.mem.unmapNonFrozen r0.shadowBase r0.len).toMem.cells (r.shadowBase + BitVec.ofNat 64 off) =
        ps.fs.mem.toMem.cells (r.shadowBase + BitVec.ofNat 64 off) := by
      rw [hsh_cells]; simp only [decide_eq_false hnot_sh, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [FastMem.perm_eq, perm_of_cells_eq hce, ← FastMem.perm_eq]
    exact h.shadowMapped r hr_old hact off hoff

/-- Subrange relocatable `MAP_FIXED` (`unmapNonFrozen` + `mapZero` on `[off, off + size)` inside
    active region `r0`) agreement. -/
private theorem agrees_rel_subrange_mapFixed {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s)
    {r0 : MmapRegion} (hlu : lookupMmapRegion ps.mmaps r0.id = some r0)
    (hact0 : r0.active = true) {off : BitVec 64} {size : Nat}
    (hle : off.toNat + size ≤ r0.len)
    {perm : AsmCore.Perm} (hperm_ok : perm = AsmCore.Perm.rw ∨ perm = AsmCore.Perm.protNone)
    (hnfrz : ps.fs.mem.fastAllNonFrozen (r0.shadowBase + off) size = true) :
    let sa := r0.shadowBase + off
    let ra := ρ r0.id + off
    let fm' := (ps.fs.mem.unmapNonFrozen sa size).mapZero sa size perm true
    let mt' := ps.memTags.clearRange sa size
    let m' :=
      if perm == AsmCore.Perm.protNone then
        ((s.mem.unmapNonFrozen ra size).mapZero ra size).setPermNonFrozen ra size AsmCore.Perm.protNone
      else (s.mem.unmapNonFrozen ra size).mapZero ra size
    (psWithMemTags ps fm' mt').Agrees ρ (s.setMem m') ∧ s.mem.KeepsFrozen m' := by
  obtain ⟨hr0_mem, _⟩ := lookupMmapRegion_mem hlu
  have hr0_v := h.mmapsWf.1 r0 hr0_mem
  have hr0_b := h.placementOk.2.2.2.2.1 r0 hr0_mem hact0
  let sa := r0.shadowBase + off
  let ra := ρ r0.id + off
  have hr0_max := hr0_v.2.2.2
  have hshWrap : sa.toNat + size ≤ 2 ^ 64 := by
    dsimp only [sa, MmapRegion.shadowBase]
    rw [shadowBaseOfId_add_bv_toNat hr0_v.1 (by omega), shadowBaseOfId_toNat hr0_v.1]
    have h1 := hr0_v.1
    unfold SHADOW_MMAP_BASE SHADOW_MMAP_STRIDE MAX_MMAP_REGIONS MAX_MMAP_LEN at *; omega
  have hreWrap : ra.toNat + size ≤ 2 ^ 64 := by
    dsimp only [ra]
    have hlim := h.placementOk.2.2.2.1
    unfold Arm64.USER_VA_LIMIT at hr0_b
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  have hkf : s.mem.KeepsFrozen (if perm == AsmCore.Perm.protNone then
      ((s.mem.unmapNonFrozen ra size).mapZero ra size).setPermNonFrozen ra size AsmCore.Perm.protNone
      else (s.mem.unmapNonFrozen ra size).mapZero ra size) := by
    split
    · exact keepsFrozen_trans (keepsFrozen_trans (keepsFrozen_unmapNonFrozen s.mem ra size)
        (keepsFrozen_mapZero _ ra size)) (keepsFrozen_setPermNonFrozen _ ra size AsmCore.Perm.protNone)
    · exact keepsFrozen_trans (keepsFrozen_unmapNonFrozen s.mem ra size) (keepsFrozen_mapZero _ ra size)
  have hnfrz_sh : ∀ k < size, (!(ps.fs.mem.perm (sa + BitVec.ofNat 64 k)).frozen) = true := by
    rw [FastMem.fastAllNonFrozen_eq h.permSound, allPerm_iff_forall] at hnfrz
    intro k hk; rw [FastMem.perm_eq]; exact hnfrz k hk
  have hnfrz_re : ∀ k < size, (!(s.mem.perm (ra + BitVec.ofNat 64 k)).frozen) = true := fun k hk => by
    have hpt := (rel_subrange_perm_vmMeta_eq h hr0_mem hact0 hle k hk).1
    rw [hpt, ← FastMem.perm_eq]; exact hnfrz_sh k hk
  have hsh_cells : ∀ a : BitVec 64,
      ((ps.fs.mem.unmapNonFrozen sa size).mapZero sa size perm true).toMem.cells a =
      if (a - sa).toNat < size then some (some (perm, { lazyFree := false, anon := true }), 0#8)
      else ps.fs.mem.toMem.cells a := by
    intro a
    rw [FastMem.toMem_mapZero, FastMem.toMem_unmapNonFrozen]; dsimp only
    by_cases ha : (a - sa).toNat < size
    · have hr := (sub_lt_iff_bounds hshWrap).mp ha
      have hnf := hnfrz_sh (a.toNat - sa.toNat) (by omega)
      rw [bv64_add_sub_toNat hr.1, FastMem.perm_eq] at hnf
      have hunm : (ps.fs.mem.toMem.unmapNonFrozen sa size).cells a = none := by
        rw [unmapNonFrozen_cells_eq]; simp only [decide_eq_true ha, hnf, Bool.and_self, ↓reduceIte]
      rw [perm_of_cells_none hunm]
      simp only [ha, decide_true, Option.mapped, Option.isSome_none, Bool.not_false, Bool.and_self, ↓reduceIte]
    · simp only [ha, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [unmapNonFrozen_cells_eq]; simp only [decide_eq_false ha, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hre_cells : ∀ a : BitVec 64,
      (if perm == AsmCore.Perm.protNone then
        ((s.mem.unmapNonFrozen ra size).mapZero ra size).setPermNonFrozen ra size AsmCore.Perm.protNone
       else (s.mem.unmapNonFrozen ra size).mapZero ra size).cells a =
      if (a - ra).toNat < size then some (some (perm, { lazyFree := false, anon := true }), 0#8)
      else s.mem.cells a := by
    intro a
    by_cases ha : (a - ra).toNat < size
    · have hr := (sub_lt_iff_bounds hreWrap).mp ha
      have hnf := hnfrz_re (a.toNat - ra.toNat) (by omega)
      rw [bv64_add_sub_toNat hr.1] at hnf
      have hunm : (s.mem.unmapNonFrozen ra size).cells a = none := by
        rw [unmapNonFrozen_cells_eq]; simp only [decide_eq_true ha, hnf, Bool.and_self, ↓reduceIte]
      have hmz : ((s.mem.unmapNonFrozen ra size).mapZero ra size).cells a =
          some (some (AsmCore.Perm.rw, { lazyFree := false, anon := true }), 0#8) := by
        rw [mapZero_cells_eq, perm_of_cells_none hunm]
        simp only [decide_eq_true ha, Option.mapped, Option.isSome_none, Bool.not_false, Bool.and_self, ↓reduceIte]
      rcases hperm_ok with rfl | rfl
      · simp only [show (AsmCore.Perm.rw == AsmCore.Perm.protNone) = false by decide,
          Bool.false_eq_true, ha, ↓reduceIte, hmz]
      · simp only [beq_self_eq_true, ha, ↓reduceIte]
        rw [setPermNonFrozen_cells_eq, perm_of_cells_some hmz, read8_of_cells_some hmz]
        have hlf : ((s.mem.unmapNonFrozen ra size).mapZero ra size).isLazyFree a = false := by
          unfold AsmCore.Mem.isLazyFree; rw [hmz]
        have han : ((s.mem.unmapNonFrozen ra size).mapZero ra size).isAnon a = true := by
          unfold AsmCore.Mem.isAnon; rw [hmz]
        simp only [decide_eq_true ha, hlf, han]; rfl
    · rcases hperm_ok with rfl | rfl
      · simp only [show (AsmCore.Perm.rw == AsmCore.Perm.protNone) = false by decide,
          Bool.false_eq_true, ha, ↓reduceIte]
        rw [mapZero_cells_eq]; simp only [decide_eq_false ha, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [unmapNonFrozen_cells_eq]; simp only [decide_eq_false ha, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · simp only [beq_self_eq_true, ha, ↓reduceIte]
        rw [setPermNonFrozen_cells_eq]; simp only [decide_eq_false ha, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [mapZero_cells_eq]; simp only [decide_eq_false ha, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [unmapNonFrozen_cells_eq]; simp only [decide_eq_false ha, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hnot_sh_user : ∀ a : BitVec 64, a.toNat < Arm64.USER_VA_LIMIT → ¬ ((a - sa).toNat < size) := by
    intro a ha hlt
    have hr := (sub_lt_iff_bounds hshWrap).mp hlt
    have hge := shadowBaseOfId_ge_userVaLimit userVaLimit_le_shadowBase hr0_v.1
    dsimp only [sa, MmapRegion.shadowBase] at hr
    rw [shadowBaseOfId_add_bv_toNat hr0_v.1 (by omega)] at hr; omega
  have hra_nat : ra.toNat = (ρ r0.id).toNat + off.toNat := by
    dsimp only [ra]; unfold Arm64.USER_VA_LIMIT at hr0_b
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hra_in_r0 : ∀ a : BitVec 64, (a - ra).toNat < size → InActiveMmap ρ r0 a := by
    intro a ha
    have hr := (sub_lt_iff_bounds hreWrap).mp ha
    exact ⟨hact0, by omega, by omega⟩
  refine ⟨?_, hkf⟩
  simp only [psWithMemTags, PartialMemTags.force_eq, Arm64FastState.withMem]
  refine
    { status := h.status, pc := h.pc, sp := h.sp, tpidrEl0 := h.tpidrEl0, dit := h.dit,
      exclFails := h.exclFails, pstate := h.pstate, fpsr := h.fpsr, gprs := h.gprs,
      vregs := h.vregs, fs := h.fs, brkStart := h.brkStart, brk := h.brk,
      physMemAvail := h.physMemAvail, trace := h.trace, sigActions := h.sigActions,
      sigAltStack := h.sigAltStack, sigMask := h.sigMask, sigPending := h.sigPending,
      sigInv := h.sigInv
      userVa := fun a hm => by
        dsimp only [Arm64.CpuState.setMem] at hm
        by_cases hlt : (a - ra).toNat < size
        · obtain ⟨_, _, hhi⟩ := hra_in_r0 a hlt; omega
        · have hce : (if perm == AsmCore.Perm.protNone then
              ((s.mem.unmapNonFrozen ra size).mapZero ra size).setPermNonFrozen ra size AsmCore.Perm.protNone
            else (s.mem.unmapNonFrozen ra size).mapZero ra size).cells a = s.mem.cells a := by
            rw [hre_cells a]; simp only [hlt, ↓reduceIte]
          rw [perm_of_cells_eq hce] at hm; exact h.userVa a hm
      mmapsWf := h.mmapsWf, placementOk := h.placementOk, mmapIdsLt := h.mmapIdsLt,
      nextMmapIdLe := h.nextMmapIdLe, gprTagsIdsLt := h.gprTagsIdsLt,
      vregTagsIdsLt := h.vregTagsIdsLt,
      memTagsIdsLt := PartialMemTags.idsLt_clearRange sa size h.memTagsIdsLt
      staticMem := fun a hva hno => ?_
      mmapMem := fun r hr hact off' hoff' => ?_
      relDisjointStatic := fun r hr hact off' hoff' => by
        dsimp only
        have hrb := h.placementOk.2.2.2.2.1 r hr hact
        have hva : (ρ r.id + BitVec.ofNat 64 off').toNat < Arm64.USER_VA_LIMIT := by
          rw [MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hr hact hoff']; omega
        have hce : ((ps.fs.mem.unmapNonFrozen sa size).mapZero sa size perm true).toMem.cells
            (ρ r.id + BitVec.ofNat 64 off') = ps.fs.mem.toMem.cells (ρ r.id + BitVec.ofNat 64 off') := by
          rw [hsh_cells]; simp only [hnot_sh_user _ hva, ↓reduceIte]
        rw [FastMem.perm_eq, perm_of_cells_eq hce, ← FastMem.perm_eq]
        exact h.relDisjointStatic r hr hact off' hoff'
      shadowMapped := fun r hr hact off' hoff' => by
        dsimp only
        by_cases hin : (r.shadowBase + BitVec.ofNat 64 off' - sa).toNat < size
        · have hcs : ((ps.fs.mem.unmapNonFrozen sa size).mapZero sa size perm true).toMem.cells
              (r.shadowBase + BitVec.ofNat 64 off') =
              some (some (perm, { lazyFree := false, anon := true }), 0#8) := by
            rw [hsh_cells]; simp only [hin, ↓reduceIte]
          rw [FastMem.perm_eq, perm_of_cells_some hcs]; rfl
        · have hce : ((ps.fs.mem.unmapNonFrozen sa size).mapZero sa size perm true).toMem.cells
              (r.shadowBase + BitVec.ofNat 64 off') =
              ps.fs.mem.toMem.cells (r.shadowBase + BitVec.ofNat 64 off') := by
            rw [hsh_cells]; simp only [hin, ↓reduceIte]
          rw [FastMem.perm_eq, perm_of_cells_eq hce, ← FastMem.perm_eq]
          exact h.shadowMapped r hr hact off' hoff'
      gapUnmapped := fun a hlo hhi hno => by
        dsimp only [Arm64.CpuState.setMem]
        rw [hre_cells a]
        have hnot : ¬ ((a - ra).toNat < size) := fun hlt => hno r0 hr0_mem (hra_in_r0 a hlt)
        simp only [hnot, ↓reduceIte]; exact h.gapUnmapped a hlo hhi hno
      shadowGapUnmapped := fun a hlo hhi => by
        dsimp only
        have hva : a.toNat < Arm64.USER_VA_LIMIT := Nat.lt_of_lt_of_le hhi h.placementOk.2.2.1
        have hce : ((ps.fs.mem.unmapNonFrozen sa size).mapZero sa size perm true).toMem.cells a =
            ps.fs.mem.toMem.cells a := by
          rw [hsh_cells a]; simp only [hnot_sh_user a hva, ↓reduceIte]
        rw [FastMem.perm_eq, perm_of_cells_eq hce, ← FastMem.perm_eq]
        exact h.shadowGapUnmapped a hlo hhi
      shadowFresh := fun a hfr => by
        dsimp only at hfr ⊢
        have hnot : ¬ ((a - sa).toNat < size) := fun hlt => by
          have hrng := (sub_lt_iff_bounds hshWrap).mp hlt
          dsimp only [sa, MmapRegion.shadowBase] at hrng
          rw [shadowBaseOfId_add_bv_toNat hr0_v.1 (by omega), shadowBaseOfId_toNat hr0_v.1] at hrng
          have hid_lt := h.mmapIdsLt r0 hr0_mem
          have hmul : (r0.id + 1) * SHADOW_MMAP_STRIDE ≤ ps.nextMmapId * SHADOW_MMAP_STRIDE :=
            Nat.mul_le_mul_right _ hid_lt
          have hadd : (r0.id + 1) * SHADOW_MMAP_STRIDE = r0.id * SHADOW_MMAP_STRIDE + SHADOW_MMAP_STRIDE := by
            rw [Nat.add_mul, Nat.one_mul]
          unfold SHADOW_MMAP_STRIDE MAX_MMAP_LEN at *; omega
        have hce : ((ps.fs.mem.unmapNonFrozen sa size).mapZero sa size perm true).toMem.cells a =
            ps.fs.mem.toMem.cells a := by
          rw [hsh_cells a]; simp only [hnot, ↓reduceIte]
        rw [FastMem.perm_eq, perm_of_cells_eq hce, ← FastMem.perm_eq]; exact h.shadowFresh a hfr
      permSound := FastMem.permSound_mapZero (FastMem.permSound_unmapNonFrozen h.permSound sa size) sa size perm true
      noLazyFree := FastMem.noLazyFree_mapZero (FastMem.noLazyFree_unmapNonFrozen h.noLazyFree sa size) sa size perm true
      decCacheInv := DecCache.inv_of_keepsFrozen hkf h.decCacheInv
      brkBounds := h.brkBounds }
  · dsimp only [Arm64.CpuState.setMem]
    have hnot_re : ¬ ((a - ra).toNat < size) := fun hlt => hno r0 hr0_mem (hra_in_r0 a hlt)
    have hnot_sh := hnot_sh_user a hva
    have hc_re : (if perm == AsmCore.Perm.protNone then
        ((s.mem.unmapNonFrozen ra size).mapZero ra size).setPermNonFrozen ra size AsmCore.Perm.protNone
      else (s.mem.unmapNonFrozen ra size).mapZero ra size).cells a = s.mem.cells a := by
      rw [hre_cells a]; simp only [hnot_re, ↓reduceIte]
    have hc_sh : ((ps.fs.mem.unmapNonFrozen sa size).mapZero sa size perm true).toMem.cells a =
        ps.fs.mem.toMem.cells a := by
      rw [hsh_cells a]; simp only [hnot_sh, ↓reduceIte]
    obtain ⟨hp0, hv0, hb0⟩ := h.staticMem a hva hno
    refine ⟨?_, ?_, fun hmp => ?_⟩
    · rw [perm_of_cells_eq hc_re, FastMem.perm_eq, perm_of_cells_eq hc_sh, ← FastMem.perm_eq]; exact hp0
    · rw [vmMeta_of_cells_eq hc_re, FastMem.vmMeta_eq, vmMeta_of_cells_eq hc_sh, ← FastMem.vmMeta_eq]; exact hv0
    · rw [FastMem.perm_eq, perm_of_cells_eq hc_sh, ← FastMem.perm_eq] at hmp
      rw [PartialMemTags.get_clearRange, show inAddrRange sa size a = false from
        Bool.eq_false_iff.mpr fun hc => hnot_sh ((inAddrRange_iff ..).mp hc)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [read8_of_cells_eq hc_re, FastMem.read8_eq, read8_of_cells_eq hc_sh, ← FastMem.read8_eq]; exact hb0 hmp
  · dsimp only [Arm64.CpuState.setMem]
    have hrv := h.mmapsWf.1 r hr
    by_cases hid : r.id = r0.id
    · have hr_eq : r = r0 := by
        have hlu1 := lookupMmapRegion_of_mem_pairwise h.mmapsWf.2 hr
        rw [hid, hlu] at hlu1; exact Option.some.inj hlu1.symm
      subst hr_eq
      have hre_iff : ((ρ r.id + BitVec.ofNat 64 off' - ra).toNat < size) ↔
          (off.toNat ≤ off' ∧ off' < off.toNat + size) := by
        rw [sub_lt_iff_bounds hreWrap, MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hr hact hoff', hra_nat]
        omega
      have hsh_iff : ((r.shadowBase + BitVec.ofNat 64 off' - sa).toNat < size) ↔
          (off.toNat ≤ off' ∧ off' < off.toNat + size) := by
        rw [sub_lt_iff_bounds hshWrap]
        dsimp only [sa, MmapRegion.shadowBase]
        rw [shadowBaseOfId_add_toNat hr0_v.1 (by omega), shadowBaseOfId_add_bv_toNat hr0_v.1 (by omega)]
        omega
      by_cases hin : off.toNat ≤ off' ∧ off' < off.toNat + size
      · have hre_t := hre_iff.mpr hin
        have hsh_t := hsh_iff.mpr hin
        have hc_re : (if perm == AsmCore.Perm.protNone then
            ((s.mem.unmapNonFrozen ra size).mapZero ra size).setPermNonFrozen ra size AsmCore.Perm.protNone
          else (s.mem.unmapNonFrozen ra size).mapZero ra size).cells (ρ r.id + BitVec.ofNat 64 off') =
            some (some (perm, { lazyFree := false, anon := true }), 0#8) := by
          rw [hre_cells]; simp only [hre_t, ↓reduceIte]
        have hc_sh : ((ps.fs.mem.unmapNonFrozen sa size).mapZero sa size perm true).toMem.cells
            (r.shadowBase + BitVec.ofNat 64 off') =
            some (some (perm, { lazyFree := false, anon := true }), 0#8) := by
          rw [hsh_cells]; simp only [hsh_t, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · rw [perm_of_cells_some hc_re, FastMem.perm_eq, perm_of_cells_some hc_sh]
        · rw [vmMeta_of_cells_some hc_re, FastMem.vmMeta_eq, vmMeta_of_cells_some hc_sh]
        · rw [PartialMemTags.get_clearRange, show inAddrRange sa size (r.shadowBase + BitVec.ofNat 64 off') = true from
            (inAddrRange_iff ..).mpr hsh_t]
          simp only [↓reduceIte, ByteTag.agrees]
          rw [read8_of_cells_some hc_re, FastMem.read8_eq, read8_of_cells_some hc_sh]
      · have hre_f : ¬ ((ρ r.id + BitVec.ofNat 64 off' - ra).toNat < size) := mt hre_iff.mp hin
        have hsh_f : ¬ ((r.shadowBase + BitVec.ofNat 64 off' - sa).toNat < size) := mt hsh_iff.mp hin
        have hc_re : (if perm == AsmCore.Perm.protNone then
            ((s.mem.unmapNonFrozen ra size).mapZero ra size).setPermNonFrozen ra size AsmCore.Perm.protNone
          else (s.mem.unmapNonFrozen ra size).mapZero ra size).cells (ρ r.id + BitVec.ofNat 64 off') =
            s.mem.cells (ρ r.id + BitVec.ofNat 64 off') := by
          rw [hre_cells]; simp only [hre_f, ↓reduceIte]
        have hc_sh : ((ps.fs.mem.unmapNonFrozen sa size).mapZero sa size perm true).toMem.cells
            (r.shadowBase + BitVec.ofNat 64 off') = ps.fs.mem.toMem.cells (r.shadowBase + BitVec.ofNat 64 off') := by
          rw [hsh_cells]; simp only [hsh_f, ↓reduceIte]
        obtain ⟨hp0, hv0, hb0⟩ := h.mmapMem r hr hact off' hoff'
        refine ⟨?_, ?_, ?_⟩
        · rw [perm_of_cells_eq hc_re, FastMem.perm_eq, perm_of_cells_eq hc_sh, ← FastMem.perm_eq]; exact hp0
        · rw [vmMeta_of_cells_eq hc_re, FastMem.vmMeta_eq, vmMeta_of_cells_eq hc_sh, ← FastMem.vmMeta_eq]; exact hv0
        · rw [PartialMemTags.get_clearRange, show inAddrRange sa size (r.shadowBase + BitVec.ofNat 64 off') = false from
            Bool.eq_false_iff.mpr fun hc => hsh_f ((inAddrRange_iff ..).mp hc)]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [read8_of_cells_eq hc_re, FastMem.read8_eq, read8_of_cells_eq hc_sh, ← FastMem.read8_eq]; exact hb0
    · have hnot_re : ¬ ((ρ r.id + BitVec.ofNat 64 off' - ra).toNat < size) := fun hlt => by
        obtain ⟨_, hlo0, hhi0⟩ := hra_in_r0 _ hlt
        rw [MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hr hact hoff'] at hlo0 hhi0
        rcases h.placementOk.2.2.2.2.2 r hr r0 hr0_mem hact hact0 hid with hL | hR <;> omega
      have hnot_sh : ¬ ((r.shadowBase + BitVec.ofNat 64 off' - sa).toNat < size) :=
        shadowBase_add_disjoint_of_ne hrv hr0_v.1 hid hoff' (by omega) hshWrap
      have hc_re : (if perm == AsmCore.Perm.protNone then
          ((s.mem.unmapNonFrozen ra size).mapZero ra size).setPermNonFrozen ra size AsmCore.Perm.protNone
        else (s.mem.unmapNonFrozen ra size).mapZero ra size).cells (ρ r.id + BitVec.ofNat 64 off') =
          s.mem.cells (ρ r.id + BitVec.ofNat 64 off') := by
        rw [hre_cells]; simp only [hnot_re, ↓reduceIte]
      have hc_sh : ((ps.fs.mem.unmapNonFrozen sa size).mapZero sa size perm true).toMem.cells
          (r.shadowBase + BitVec.ofNat 64 off') = ps.fs.mem.toMem.cells (r.shadowBase + BitVec.ofNat 64 off') := by
        rw [hsh_cells]; simp only [hnot_sh, ↓reduceIte]
      obtain ⟨hp0, hv0, hb0⟩ := h.mmapMem r hr hact off' hoff'
      refine ⟨?_, ?_, ?_⟩
      · rw [perm_of_cells_eq hc_re, FastMem.perm_eq, perm_of_cells_eq hc_sh, ← FastMem.perm_eq]; exact hp0
      · rw [vmMeta_of_cells_eq hc_re, FastMem.vmMeta_eq, vmMeta_of_cells_eq hc_sh, ← FastMem.vmMeta_eq]; exact hv0
      · rw [PartialMemTags.get_clearRange, show inAddrRange sa size (r.shadowBase + BitVec.ofNat 64 off') = false from
          Bool.eq_false_iff.mpr fun hc => hnot_sh ((inAddrRange_iff ..).mp hc)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [read8_of_cells_eq hc_re, FastMem.read8_eq, read8_of_cells_eq hc_sh, ← FastMem.read8_eq]; exact hb0

/-- Subrange relocatable `setPermNonFrozen` (`SYS_mprotect` on `.relPtr id off`) agreement. -/
private theorem agrees_rel_subrange_setPerm {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s)
    {r0 : MmapRegion} (hlu : lookupMmapRegion ps.mmaps r0.id = some r0)
    (hact0 : r0.active = true) {off : BitVec 64} {size : Nat}
    (hle : off.toNat + size ≤ r0.len) (p : AsmCore.Perm) :
    let sa := r0.shadowBase + off
    let ra := ρ r0.id + off
    let fm' := ps.fs.mem.setPermNonFrozen sa size p
    let m' := s.mem.setPermNonFrozen ra size p
    ({ ps with fs := ps.fs.withMem fm' }).Agrees ρ (s.setMem m') ∧ s.mem.KeepsFrozen m' := by
  obtain ⟨hr0_mem, _⟩ := lookupMmapRegion_mem hlu
  have hr0_v := h.mmapsWf.1 r0 hr0_mem
  have hr0_b := h.placementOk.2.2.2.2.1 r0 hr0_mem hact0
  let sa := r0.shadowBase + off
  let ra := ρ r0.id + off
  have hr0_max := hr0_v.2.2.2
  have hshWrap : sa.toNat + size ≤ 2 ^ 64 := by
    dsimp only [sa, MmapRegion.shadowBase]
    rw [shadowBaseOfId_add_bv_toNat hr0_v.1 (by omega), shadowBaseOfId_toNat hr0_v.1]
    have h1 := hr0_v.1
    unfold SHADOW_MMAP_BASE SHADOW_MMAP_STRIDE MAX_MMAP_REGIONS MAX_MMAP_LEN at *; omega
  have hreWrap : ra.toNat + size ≤ 2 ^ 64 := by
    dsimp only [ra]; unfold Arm64.USER_VA_LIMIT at hr0_b
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  have hkf := keepsFrozen_setPermNonFrozen s.mem ra size p
  have hsh_cells : ∀ a : BitVec 64, (ps.fs.mem.setPermNonFrozen sa size p).toMem.cells a =
      if (a - sa).toNat < size && (ps.fs.mem.toMem.perm a).mapped && !(ps.fs.mem.toMem.perm a).frozen then
        some (some (p, { lazyFree := ps.fs.mem.toMem.isLazyFree a, anon := ps.fs.mem.toMem.isAnon a }),
          ps.fs.mem.toMem.read8 a)
      else ps.fs.mem.toMem.cells a := fun a => by
    rw [FastMem.toMem_setPermNonFrozen]; rfl
  have hsh_mapped : ∀ a : BitVec 64,
      ((ps.fs.mem.setPermNonFrozen sa size p).perm a).mapped = (ps.fs.mem.perm a).mapped := fun a => by
    rw [FastMem.perm_eq, FastMem.toMem_setPermNonFrozen, perm_setPermNonFrozen_mapped, ← FastMem.perm_eq]
  have hnot_sh_user : ∀ a : BitVec 64, a.toNat < Arm64.USER_VA_LIMIT → ¬ ((a - sa).toNat < size) := by
    intro a ha hlt
    have hr := (sub_lt_iff_bounds hshWrap).mp hlt
    have hge := shadowBaseOfId_ge_userVaLimit userVaLimit_le_shadowBase hr0_v.1
    dsimp only [sa, MmapRegion.shadowBase] at hr
    rw [shadowBaseOfId_add_bv_toNat hr0_v.1 (by omega)] at hr; omega
  have hra_nat : ra.toNat = (ρ r0.id).toNat + off.toNat := by
    dsimp only [ra]; unfold Arm64.USER_VA_LIMIT at hr0_b
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hra_in_r0 : ∀ a : BitVec 64, (a - ra).toNat < size → InActiveMmap ρ r0 a := by
    intro a ha
    have hr := (sub_lt_iff_bounds hreWrap).mp ha
    exact ⟨hact0, by omega, by omega⟩
  refine ⟨?_, hkf⟩
  simp only [Arm64FastState.withMem]
  refine
    { status := h.status, pc := h.pc, sp := h.sp, tpidrEl0 := h.tpidrEl0, dit := h.dit,
      exclFails := h.exclFails, pstate := h.pstate, fpsr := h.fpsr, gprs := h.gprs,
      vregs := h.vregs, fs := h.fs, brkStart := h.brkStart, brk := h.brk,
      physMemAvail := h.physMemAvail, trace := h.trace, sigActions := h.sigActions,
      sigAltStack := h.sigAltStack, sigMask := h.sigMask, sigPending := h.sigPending,
      sigInv := h.sigInv
      userVa := fun a hm => by
        dsimp only [Arm64.CpuState.setMem] at hm
        rw [perm_setPermNonFrozen_mapped] at hm
        exact h.userVa a hm
      mmapsWf := h.mmapsWf, placementOk := h.placementOk, mmapIdsLt := h.mmapIdsLt,
      nextMmapIdLe := h.nextMmapIdLe, gprTagsIdsLt := h.gprTagsIdsLt,
      vregTagsIdsLt := h.vregTagsIdsLt, memTagsIdsLt := h.memTagsIdsLt
      staticMem := fun a hva hno => ?_
      mmapMem := fun r hr hact off' hoff' => ?_
      relDisjointStatic := fun r hr hact off' hoff' => by
        dsimp only
        have hnone := h.relDisjointStatic r hr hact off' hoff'
        rw [FastMem.perm_eq] at hnone
        have hce : (ps.fs.mem.setPermNonFrozen sa size p).toMem.cells (ρ r.id + BitVec.ofNat 64 off') =
            ps.fs.mem.toMem.cells (ρ r.id + BitVec.ofNat 64 off') := by
          rw [hsh_cells, hnone]; simp only [Option.mapped, Option.isSome_none, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [FastMem.perm_eq, perm_of_cells_eq hce]; exact hnone
      shadowMapped := fun r hr hact off' hoff' => by
        dsimp only; rw [hsh_mapped]; exact h.shadowMapped r hr hact off' hoff'
      gapUnmapped := fun a hlo hhi hno => by
        dsimp only [Arm64.CpuState.setMem]
        have hnone := h.gapUnmapped a hlo hhi hno
        have hmp : (s.mem.perm a).mapped = false := by rw [perm_of_cells_none hnone]; rfl
        rw [setPermNonFrozen_cells_eq]; simp only [hmp, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact hnone
      shadowGapUnmapped := fun a hlo hhi => by
        dsimp only
        have hnone := h.shadowGapUnmapped a hlo hhi
        rw [FastMem.perm_eq] at hnone
        have hce : (ps.fs.mem.setPermNonFrozen sa size p).toMem.cells a = ps.fs.mem.toMem.cells a := by
          rw [hsh_cells a, hnone]; simp only [Option.mapped, Option.isSome_none, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [FastMem.perm_eq, perm_of_cells_eq hce]; exact hnone
      shadowFresh := fun a hfr => by
        dsimp only
        have hnone := h.shadowFresh a hfr
        rw [FastMem.perm_eq] at hnone
        have hce : (ps.fs.mem.setPermNonFrozen sa size p).toMem.cells a = ps.fs.mem.toMem.cells a := by
          rw [hsh_cells a, hnone]; simp only [Option.mapped, Option.isSome_none, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [FastMem.perm_eq, perm_of_cells_eq hce]; exact hnone
      permSound := FastMem.permSound_setPermNonFrozen h.permSound sa size p
      noLazyFree := FastMem.noLazyFree_setPermNonFrozen h.noLazyFree sa size p
      decCacheInv := DecCache.inv_of_keepsFrozen hkf h.decCacheInv
      brkBounds := h.brkBounds }
  · dsimp only [Arm64.CpuState.setMem]
    have hnot_re : ¬ ((a - ra).toNat < size) := fun hlt => hno r0 hr0_mem (hra_in_r0 a hlt)
    have hnot_sh := hnot_sh_user a hva
    obtain ⟨hp0, hv0, hb0⟩ := h.staticMem a hva hno
    have hc_re : (s.mem.setPermNonFrozen ra size p).cells a = s.mem.cells a := by
      rw [setPermNonFrozen_cells_eq]; simp only [decide_eq_false hnot_re, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hc_sh : (ps.fs.mem.setPermNonFrozen sa size p).toMem.cells a = ps.fs.mem.toMem.cells a := by
      rw [hsh_cells a]; simp only [decide_eq_false hnot_sh, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, fun hmp => ?_⟩
    · rw [perm_of_cells_eq hc_re, FastMem.perm_eq, perm_of_cells_eq hc_sh, ← FastMem.perm_eq]; exact hp0
    · rw [vmMeta_of_cells_eq hc_re, FastMem.vmMeta_eq, vmMeta_of_cells_eq hc_sh, ← FastMem.vmMeta_eq]; exact hv0
    · rw [hsh_mapped] at hmp
      rw [read8_of_cells_eq hc_re, FastMem.read8_eq, read8_of_cells_eq hc_sh, ← FastMem.read8_eq]
      exact hb0 hmp
  · dsimp only [Arm64.CpuState.setMem]
    have hrv := h.mmapsWf.1 r hr
    obtain ⟨hp0, hv0, hb0⟩ := h.mmapMem r hr hact off' hoff'
    have hp0' : s.mem.perm (ρ r.id + BitVec.ofNat 64 off') =
        ps.fs.mem.toMem.perm (r.shadowBase + BitVec.ofNat 64 off') := by rwa [FastMem.perm_eq] at hp0
    have hv0' : s.mem.vmMeta (ρ r.id + BitVec.ofNat 64 off') =
        ps.fs.mem.toMem.vmMeta (r.shadowBase + BitVec.ofNat 64 off') := by rwa [FastMem.vmMeta_eq] at hv0
    have hcond_in : ((ρ r.id + BitVec.ofNat 64 off' - ra).toNat < size) ↔
        ((r.shadowBase + BitVec.ofNat 64 off' - sa).toNat < size) := by
      by_cases hid : r.id = r0.id
      · have hr_eq : r = r0 := by
          have hlu1 := lookupMmapRegion_of_mem_pairwise h.mmapsWf.2 hr
          rw [hid, hlu] at hlu1; exact Option.some.inj hlu1.symm
        subst hr_eq
        rw [sub_lt_iff_bounds hreWrap, sub_lt_iff_bounds hshWrap,
          MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hr hact hoff', hra_nat]
        dsimp only [sa, MmapRegion.shadowBase]
        rw [shadowBaseOfId_add_toNat hr0_v.1 (by omega), shadowBaseOfId_add_bv_toNat hr0_v.1 (by omega)]
        omega
      · constructor
        · intro hlt
          obtain ⟨_, hlo0, hhi0⟩ := hra_in_r0 _ hlt
          rw [MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hr hact hoff'] at hlo0 hhi0
          rcases h.placementOk.2.2.2.2.2 r hr r0 hr0_mem hact hact0 hid with hL | hR <;> omega
        · intro hlt
          exact absurd hlt (shadowBase_add_disjoint_of_ne hrv hr0_v.1 hid hoff' (by omega) hshWrap)
    have hcond_eq :
        ((ρ r.id + BitVec.ofNat 64 off' - ra).toNat < size &&
          (s.mem.perm (ρ r.id + BitVec.ofNat 64 off')).mapped &&
          !(s.mem.perm (ρ r.id + BitVec.ofNat 64 off')).frozen) =
        ((r.shadowBase + BitVec.ofNat 64 off' - sa).toNat < size &&
          (ps.fs.mem.toMem.perm (r.shadowBase + BitVec.ofNat 64 off')).mapped &&
          !(ps.fs.mem.toMem.perm (r.shadowBase + BitVec.ofNat 64 off')).frozen) := by
      rw [hp0', decide_eq_decide.mpr hcond_in]
    by_cases hc : ((r.shadowBase + BitVec.ofNat 64 off' - sa).toNat < size &&
        (ps.fs.mem.toMem.perm (r.shadowBase + BitVec.ofNat 64 off')).mapped &&
        !(ps.fs.mem.toMem.perm (r.shadowBase + BitVec.ofNat 64 off')).frozen) = true
    · have hcR : ((ρ r.id + BitVec.ofNat 64 off' - ra).toNat < size &&
          (s.mem.perm (ρ r.id + BitVec.ofNat 64 off')).mapped &&
          !(s.mem.perm (ρ r.id + BitVec.ofNat 64 off')).frozen) = true := by rw [hcond_eq]; exact hc
      have hc_re : (s.mem.setPermNonFrozen ra size p).cells (ρ r.id + BitVec.ofNat 64 off') =
          some (some (p, { lazyFree := s.mem.isLazyFree (ρ r.id + BitVec.ofNat 64 off'),
                           anon := s.mem.isAnon (ρ r.id + BitVec.ofNat 64 off') }),
                s.mem.read8 (ρ r.id + BitVec.ofNat 64 off')) := by
        rw [setPermNonFrozen_cells_eq]; simp only [hcR, ↓reduceIte]
      have hc_sh : (ps.fs.mem.setPermNonFrozen sa size p).toMem.cells (r.shadowBase + BitVec.ofNat 64 off') =
          some (some (p, { lazyFree := ps.fs.mem.toMem.isLazyFree (r.shadowBase + BitVec.ofNat 64 off'),
                           anon := ps.fs.mem.toMem.isAnon (r.shadowBase + BitVec.ofNat 64 off') }),
                ps.fs.mem.toMem.read8 (r.shadowBase + BitVec.ofNat 64 off')) := by
        rw [hsh_cells]; simp only [hc, ↓reduceIte]
      have hlf_re := h.actual_isLazyFree_false (ρ r.id + BitVec.ofNat 64 off')
      have hlf_sh := h.noLazyFree (r.shadowBase + BitVec.ofNat 64 off')
      have han_eq := isAnon_eq_of_vmMeta_eq hv0'
      refine ⟨?_, ?_, ?_⟩
      · rw [perm_of_cells_some hc_re, FastMem.perm_eq, perm_of_cells_some hc_sh]
      · rw [vmMeta_of_cells_some hc_re, FastMem.vmMeta_eq, vmMeta_of_cells_some hc_sh, hlf_re, hlf_sh, han_eq]
      · rw [read8_of_cells_some hc_re, FastMem.read8_eq, read8_of_cells_some hc_sh, ← FastMem.read8_eq]; exact hb0
    · have hcF := Bool.eq_false_iff.mpr hc
      have hcR : ((ρ r.id + BitVec.ofNat 64 off' - ra).toNat < size &&
          (s.mem.perm (ρ r.id + BitVec.ofNat 64 off')).mapped &&
          !(s.mem.perm (ρ r.id + BitVec.ofNat 64 off')).frozen) = false := by
        rw [hcond_eq]; exact hcF
      have hc_re : (s.mem.setPermNonFrozen ra size p).cells (ρ r.id + BitVec.ofNat 64 off') =
          s.mem.cells (ρ r.id + BitVec.ofNat 64 off') := by
        rw [setPermNonFrozen_cells_eq]; simp only [hcR, Bool.false_eq_true, ↓reduceIte]
      have hc_sh : (ps.fs.mem.setPermNonFrozen sa size p).toMem.cells (r.shadowBase + BitVec.ofNat 64 off') =
          ps.fs.mem.toMem.cells (r.shadowBase + BitVec.ofNat 64 off') := by
        rw [hsh_cells]; simp only [hcF, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · rw [perm_of_cells_eq hc_re, FastMem.perm_eq, perm_of_cells_eq hc_sh, ← FastMem.perm_eq]; exact hp0
      · rw [vmMeta_of_cells_eq hc_re, FastMem.vmMeta_eq, vmMeta_of_cells_eq hc_sh, ← FastMem.vmMeta_eq]; exact hv0
      · rw [read8_of_cells_eq hc_re, FastMem.read8_eq, read8_of_cells_eq hc_sh, ← FastMem.read8_eq]; exact hb0

/-- Subrange relocatable `zeroNonFrozen` (`SYS_madvise MADV_DONTNEED` on `.relPtr id off`) agreement. -/
private theorem agrees_rel_subrange_zero {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s)
    {r0 : MmapRegion} (hlu : lookupMmapRegion ps.mmaps r0.id = some r0)
    (hact0 : r0.active = true) {off : BitVec 64} {size : Nat}
    (hle : off.toNat + size ≤ r0.len)
    (hnfrz : ps.fs.mem.fastAllNonFrozen (r0.shadowBase + off) size = true) :
    let sa := r0.shadowBase + off
    let ra := ρ r0.id + off
    let fm' := ps.fs.mem.zeroNonFrozen sa size
    let mt' := ps.memTags.clearRange sa size
    let m' := s.mem.zeroNonFrozen ra size
    (psWithMemTags ps fm' mt').Agrees ρ (s.setMem m') ∧ s.mem.KeepsFrozen m' := by
  obtain ⟨hr0_mem, _⟩ := lookupMmapRegion_mem hlu
  have hr0_v := h.mmapsWf.1 r0 hr0_mem
  have hr0_b := h.placementOk.2.2.2.2.1 r0 hr0_mem hact0
  let sa := r0.shadowBase + off
  let ra := ρ r0.id + off
  have hr0_max := hr0_v.2.2.2
  have hshWrap : sa.toNat + size ≤ 2 ^ 64 := by
    dsimp only [sa, MmapRegion.shadowBase]
    rw [shadowBaseOfId_add_bv_toNat hr0_v.1 (by omega), shadowBaseOfId_toNat hr0_v.1]
    have h1 := hr0_v.1
    unfold SHADOW_MMAP_BASE SHADOW_MMAP_STRIDE MAX_MMAP_REGIONS MAX_MMAP_LEN at *; omega
  have hreWrap : ra.toNat + size ≤ 2 ^ 64 := by
    dsimp only [ra]; unfold Arm64.USER_VA_LIMIT at hr0_b
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  have hkf := keepsFrozen_zeroNonFrozen s.mem ra size
  have hnfrz_sh : ∀ k < size, (!(ps.fs.mem.perm (sa + BitVec.ofNat 64 k)).frozen) = true := by
    rw [FastMem.fastAllNonFrozen_eq h.permSound, allPerm_iff_forall] at hnfrz
    intro k hk; rw [FastMem.perm_eq]; exact hnfrz k hk
  have hsh_cells : ∀ a : BitVec 64, (ps.fs.mem.zeroNonFrozen sa size).toMem.cells a =
      if (a - sa).toNat < size && (ps.fs.mem.toMem.perm a).mapped && !(ps.fs.mem.toMem.perm a).frozen then
        some ((ps.fs.mem.toMem.perm a).map fun p => (p, { lazyFree := false, anon := ps.fs.mem.toMem.isAnon a }), 0#8)
      else ps.fs.mem.toMem.cells a := fun a => by
    rw [FastMem.toMem_zeroNonFrozen]; rfl
  have hsh_perm : ∀ a : BitVec 64, (ps.fs.mem.zeroNonFrozen sa size).perm a = ps.fs.mem.perm a := fun a => by
    rw [FastMem.perm_eq, FastMem.toMem_zeroNonFrozen, perm_zeroNonFrozen, ← FastMem.perm_eq]
  have hre_perm : ∀ a : BitVec 64, (s.mem.zeroNonFrozen ra size).perm a = s.mem.perm a := fun a =>
    perm_zeroNonFrozen s.mem ra size a
  have hnot_sh_user : ∀ a : BitVec 64, a.toNat < Arm64.USER_VA_LIMIT → ¬ ((a - sa).toNat < size) := by
    intro a ha hlt
    have hr := (sub_lt_iff_bounds hshWrap).mp hlt
    have hge := shadowBaseOfId_ge_userVaLimit userVaLimit_le_shadowBase hr0_v.1
    dsimp only [sa, MmapRegion.shadowBase] at hr
    rw [shadowBaseOfId_add_bv_toNat hr0_v.1 (by omega)] at hr; omega
  have hra_nat : ra.toNat = (ρ r0.id).toNat + off.toNat := by
    dsimp only [ra]; unfold Arm64.USER_VA_LIMIT at hr0_b
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hra_in_r0 : ∀ a : BitVec 64, (a - ra).toNat < size → InActiveMmap ρ r0 a := by
    intro a ha
    have hr := (sub_lt_iff_bounds hreWrap).mp ha
    exact ⟨hact0, by omega, by omega⟩
  refine ⟨?_, hkf⟩
  simp only [psWithMemTags, PartialMemTags.force_eq, Arm64FastState.withMem]
  refine
    { status := h.status, pc := h.pc, sp := h.sp, tpidrEl0 := h.tpidrEl0, dit := h.dit,
      exclFails := h.exclFails, pstate := h.pstate, fpsr := h.fpsr, gprs := h.gprs,
      vregs := h.vregs, fs := h.fs, brkStart := h.brkStart, brk := h.brk,
      physMemAvail := h.physMemAvail, trace := h.trace, sigActions := h.sigActions,
      sigAltStack := h.sigAltStack, sigMask := h.sigMask, sigPending := h.sigPending,
      sigInv := h.sigInv
      userVa := fun a hm => h.userVa a (by dsimp only [Arm64.CpuState.setMem] at hm; rwa [hre_perm a] at hm)
      mmapsWf := h.mmapsWf, placementOk := h.placementOk, mmapIdsLt := h.mmapIdsLt,
      nextMmapIdLe := h.nextMmapIdLe, gprTagsIdsLt := h.gprTagsIdsLt,
      vregTagsIdsLt := h.vregTagsIdsLt,
      memTagsIdsLt := PartialMemTags.idsLt_clearRange sa size h.memTagsIdsLt
      staticMem := fun a hva hno => ?_
      mmapMem := fun r hr hact off' hoff' => ?_
      relDisjointStatic := fun r hr hact off' hoff' => by
        dsimp only; rw [hsh_perm]; exact h.relDisjointStatic r hr hact off' hoff'
      shadowMapped := fun r hr hact off' hoff' => by
        dsimp only; rw [hsh_perm]; exact h.shadowMapped r hr hact off' hoff'
      gapUnmapped := fun a hlo hhi hno => by
        dsimp only [Arm64.CpuState.setMem]
        have hnone := h.gapUnmapped a hlo hhi hno
        have hmp : (s.mem.perm a).mapped = false := by rw [perm_of_cells_none hnone]; rfl
        rw [zeroNonFrozen_cells_eq]; simp only [hmp, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact hnone
      shadowGapUnmapped := fun a hlo hhi => by
        dsimp only; rw [hsh_perm]; exact h.shadowGapUnmapped a hlo hhi
      shadowFresh := fun a hfr => by
        dsimp only; rw [hsh_perm]; exact h.shadowFresh a hfr
      permSound := FastMem.permSound_zeroNonFrozen h.permSound sa size
      noLazyFree := FastMem.noLazyFree_zeroNonFrozen h.noLazyFree sa size
      decCacheInv := DecCache.inv_of_keepsFrozen hkf h.decCacheInv
      brkBounds := h.brkBounds }
  · dsimp only [Arm64.CpuState.setMem]
    have hnot_re : ¬ ((a - ra).toNat < size) := fun hlt => hno r0 hr0_mem (hra_in_r0 a hlt)
    have hnot_sh := hnot_sh_user a hva
    obtain ⟨hp0, hv0, hb0⟩ := h.staticMem a hva hno
    have hc_re : (s.mem.zeroNonFrozen ra size).cells a = s.mem.cells a := by
      rw [zeroNonFrozen_cells_eq]; simp only [decide_eq_false hnot_re, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hc_sh : (ps.fs.mem.zeroNonFrozen sa size).toMem.cells a = ps.fs.mem.toMem.cells a := by
      rw [hsh_cells a]; simp only [decide_eq_false hnot_sh, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by rw [hre_perm, hsh_perm, hp0], ?_, fun hmp => ?_⟩
    · rw [vmMeta_of_cells_eq hc_re, FastMem.vmMeta_eq, vmMeta_of_cells_eq hc_sh, ← FastMem.vmMeta_eq]; exact hv0
    · rw [hsh_perm] at hmp
      rw [PartialMemTags.get_clearRange, show inAddrRange sa size a = false from
        Bool.eq_false_iff.mpr fun hc => hnot_sh ((inAddrRange_iff ..).mp hc)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [read8_of_cells_eq hc_re, FastMem.read8_eq, read8_of_cells_eq hc_sh, ← FastMem.read8_eq]
      exact hb0 hmp
  · dsimp only [Arm64.CpuState.setMem]
    have hrv := h.mmapsWf.1 r hr
    obtain ⟨hp0, hv0, hb0⟩ := h.mmapMem r hr hact off' hoff'
    have hp0' : s.mem.perm (ρ r.id + BitVec.ofNat 64 off') =
        ps.fs.mem.toMem.perm (r.shadowBase + BitVec.ofNat 64 off') := by rwa [FastMem.perm_eq] at hp0
    have hv0' : s.mem.vmMeta (ρ r.id + BitVec.ofNat 64 off') =
        ps.fs.mem.toMem.vmMeta (r.shadowBase + BitVec.ofNat 64 off') := by rwa [FastMem.vmMeta_eq] at hv0
    by_cases hid : r.id = r0.id
    · have hr_eq : r = r0 := by
        have hlu1 := lookupMmapRegion_of_mem_pairwise h.mmapsWf.2 hr
        rw [hid, hlu] at hlu1; exact Option.some.inj hlu1.symm
      subst hr_eq
      have hre_iff : ((ρ r.id + BitVec.ofNat 64 off' - ra).toNat < size) ↔
          (off.toNat ≤ off' ∧ off' < off.toNat + size) := by
        rw [sub_lt_iff_bounds hreWrap, MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hr hact hoff', hra_nat]
        omega
      have hsh_iff : ((r.shadowBase + BitVec.ofNat 64 off' - sa).toNat < size) ↔
          (off.toNat ≤ off' ∧ off' < off.toNat + size) := by
        rw [sub_lt_iff_bounds hshWrap]
        dsimp only [sa, MmapRegion.shadowBase]
        rw [shadowBaseOfId_add_toNat hr0_v.1 (by omega), shadowBaseOfId_add_bv_toNat hr0_v.1 (by omega)]
        omega
      by_cases hin : off.toNat ≤ off' ∧ off' < off.toNat + size
      · have hre_t := hre_iff.mpr hin
        have hsh_t := hsh_iff.mpr hin
        have hm_sh : (ps.fs.mem.toMem.perm (r.shadowBase + BitVec.ofNat 64 off')).mapped = true := by
          rw [← FastMem.perm_eq]; exact h.shadowMapped r hr hact off' hoff'
        have hnf_sh : (!(ps.fs.mem.toMem.perm (r.shadowBase + BitVec.ofNat 64 off')).frozen) = true := by
          have hk := hnfrz_sh (off' - off.toNat) (by omega)
          have hsa_eq : sa + BitVec.ofNat 64 (off' - off.toNat) = r.shadowBase + BitVec.ofNat 64 off' := by
            dsimp only [sa]; rw [bv64_add_add_ofNat, Nat.add_sub_of_le hin.1]
          rwa [hsa_eq, FastMem.perm_eq] at hk
        have hc_sh_b : ((r.shadowBase + BitVec.ofNat 64 off' - sa).toNat < size &&
            (ps.fs.mem.toMem.perm (r.shadowBase + BitVec.ofNat 64 off')).mapped &&
            !(ps.fs.mem.toMem.perm (r.shadowBase + BitVec.ofNat 64 off')).frozen) = true := by
          simp only [decide_eq_true hsh_t, hm_sh, hnf_sh, Bool.and_self]
        have hc_re_b : ((ρ r.id + BitVec.ofNat 64 off' - ra).toNat < size &&
            (s.mem.perm (ρ r.id + BitVec.ofNat 64 off')).mapped &&
            !(s.mem.perm (ρ r.id + BitVec.ofNat 64 off')).frozen) = true := by
          rw [hp0']; simp only [decide_eq_true hre_t, hm_sh, hnf_sh, Bool.and_self]
        have hc_re : (s.mem.zeroNonFrozen ra size).cells (ρ r.id + BitVec.ofNat 64 off') =
            some ((s.mem.perm (ρ r.id + BitVec.ofNat 64 off')).map fun p =>
              (p, { lazyFree := false, anon := s.mem.isAnon (ρ r.id + BitVec.ofNat 64 off') }), 0#8) := by
          rw [zeroNonFrozen_cells_eq]; simp only [hc_re_b, ↓reduceIte]
        have hc_sh : (ps.fs.mem.zeroNonFrozen sa size).toMem.cells (r.shadowBase + BitVec.ofNat 64 off') =
            some ((ps.fs.mem.toMem.perm (r.shadowBase + BitVec.ofNat 64 off')).map fun p =>
              (p, { lazyFree := false, anon := ps.fs.mem.toMem.isAnon (r.shadowBase + BitVec.ofNat 64 off') }), 0#8) := by
          rw [hsh_cells]; simp only [hc_sh_b, ↓reduceIte]
        have han_eq := isAnon_eq_of_vmMeta_eq hv0'
        refine ⟨by rw [hre_perm, hsh_perm, hp0], ?_, ?_⟩
        · rw [FastMem.vmMeta_eq]; unfold AsmCore.Mem.vmMeta; rw [hc_re, hc_sh, hp0', han_eq]
        · rw [PartialMemTags.get_clearRange, show inAddrRange sa size (r.shadowBase + BitVec.ofNat 64 off') = true from
            (inAddrRange_iff ..).mpr hsh_t]
          simp only [↓reduceIte, ByteTag.agrees]
          rw [FastMem.read8_eq]; unfold AsmCore.Mem.read8; rw [hc_re, hc_sh]
      · have hre_f : ¬ ((ρ r.id + BitVec.ofNat 64 off' - ra).toNat < size) := mt hre_iff.mp hin
        have hsh_f : ¬ ((r.shadowBase + BitVec.ofNat 64 off' - sa).toNat < size) := mt hsh_iff.mp hin
        have hc_re : (s.mem.zeroNonFrozen ra size).cells (ρ r.id + BitVec.ofNat 64 off') =
            s.mem.cells (ρ r.id + BitVec.ofNat 64 off') := by
          rw [zeroNonFrozen_cells_eq]; simp only [decide_eq_false hre_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have hc_sh : (ps.fs.mem.zeroNonFrozen sa size).toMem.cells (r.shadowBase + BitVec.ofNat 64 off') =
            ps.fs.mem.toMem.cells (r.shadowBase + BitVec.ofNat 64 off') := by
          rw [hsh_cells]; simp only [decide_eq_false hsh_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by rw [hre_perm, hsh_perm, hp0], ?_, ?_⟩
        · rw [vmMeta_of_cells_eq hc_re, FastMem.vmMeta_eq, vmMeta_of_cells_eq hc_sh, ← FastMem.vmMeta_eq]; exact hv0
        · rw [PartialMemTags.get_clearRange, show inAddrRange sa size (r.shadowBase + BitVec.ofNat 64 off') = false from
            Bool.eq_false_iff.mpr fun hc => hsh_f ((inAddrRange_iff ..).mp hc)]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [read8_of_cells_eq hc_re, FastMem.read8_eq, read8_of_cells_eq hc_sh, ← FastMem.read8_eq]; exact hb0
    · have hnot_re : ¬ ((ρ r.id + BitVec.ofNat 64 off' - ra).toNat < size) := fun hlt => by
        obtain ⟨_, hlo0, hhi0⟩ := hra_in_r0 _ hlt
        rw [MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hr hact hoff'] at hlo0 hhi0
        rcases h.placementOk.2.2.2.2.2 r hr r0 hr0_mem hact hact0 hid with hL | hR <;> omega
      have hnot_sh : ¬ ((r.shadowBase + BitVec.ofNat 64 off' - sa).toNat < size) :=
        shadowBase_add_disjoint_of_ne hrv hr0_v.1 hid hoff' (by omega) hshWrap
      have hc_re : (s.mem.zeroNonFrozen ra size).cells (ρ r.id + BitVec.ofNat 64 off') =
          s.mem.cells (ρ r.id + BitVec.ofNat 64 off') := by
        rw [zeroNonFrozen_cells_eq]; simp only [decide_eq_false hnot_re, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hc_sh : (ps.fs.mem.zeroNonFrozen sa size).toMem.cells (r.shadowBase + BitVec.ofNat 64 off') =
          ps.fs.mem.toMem.cells (r.shadowBase + BitVec.ofNat 64 off') := by
        rw [hsh_cells]; simp only [decide_eq_false hnot_sh, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by rw [hre_perm, hsh_perm, hp0], ?_, ?_⟩
      · rw [vmMeta_of_cells_eq hc_re, FastMem.vmMeta_eq, vmMeta_of_cells_eq hc_sh, ← FastMem.vmMeta_eq]; exact hv0
      · rw [PartialMemTags.get_clearRange, show inAddrRange sa size (r.shadowBase + BitVec.ofNat 64 off') = false from
          Bool.eq_false_iff.mpr fun hc => hnot_sh ((inAddrRange_iff ..).mp hc)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [read8_of_cells_eq hc_re, FastMem.read8_eq, read8_of_cells_eq hc_sh, ← FastMem.read8_eq]; exact hb0

private theorem agrees_of_memTags_get_eq {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {mt : PartialMemTags}
    (hget : ∀ a, mt.get a = ps.memTags.get a)
    (hids : mt.idsLt ps.nextMmapId) :
    ({ ps with memTags := mt }).Agrees ρ s :=
  { h with
    memTagsIdsLt := hids
    staticMem := fun a hva hno => by
      obtain ⟨hp, hv, hb⟩ := h.staticMem a hva hno
      exact ⟨hp, hv, fun hm => by dsimp only; rw [hget a]; exact hb hm⟩
    mmapMem := fun r hr hact off hoff => by
      obtain ⟨hp, hv, hb⟩ := h.mmapMem r hr hact off hoff
      exact ⟨hp, hv, by dsimp only; rw [hget _]; exact hb⟩ }

/-! ## 7. Per-Syscall Soundness Proofs -/

/-! ### 7.1 Virtual Memory Syscalls (`mmap`, `munmap`, `brk`, `mprotect`, `madvise`) -/

private theorem applySyscallResult_tpidrEl0 (s : Arm64.State) (r : AsmCore.SyscallResult) :
    (Arm64.applySyscallResult s r).tpidrEl0 = s.tpidrEl0 := by
  cases r <;> rfl

/-! ### `guardedStatic` & `GuardedPreserved` Syscall Helpers -/

@[simp] private theorem psWithFs_guardedStatic (ps : Arm64PartialFastState) (ff : FastFs) :
    (psWithFs ps ff).guardedStatic = ps.guardedStatic := rfl

@[simp] private theorem psWithFs_fs_mem (ps : Arm64PartialFastState) (ff : FastFs) :
    (psWithFs ps ff).fs.mem = ps.fs.mem := by
  simp only [psWithFs, Arm64FastState.withFs, FastFs.withForced_eq]

@[simp] private theorem psAppendTrace_guardedStatic (ps : Arm64PartialFastState)
    (evs : List AsmCore.TraceEvent) :
    (psAppendTrace ps evs).guardedStatic = ps.guardedStatic := rfl

@[simp] private theorem psAppendTrace_fs_mem (ps : Arm64PartialFastState)
    (evs : List AsmCore.TraceEvent) :
    (psAppendTrace ps evs).fs.mem = ps.fs.mem := by
  simp only [psAppendTrace, Arm64FastState.appendTrace, forceListSpine_eq]

@[simp] private theorem psWithBrk_guardedStatic (ps : Arm64PartialFastState) (b : BitVec 64) :
    (psWithBrk ps b).guardedStatic = ps.guardedStatic := rfl

@[simp] private theorem psWithBrk_fs_mem (ps : Arm64PartialFastState) (b : BitVec 64) :
    (psWithBrk ps b).fs.mem = ps.fs.mem := by
  simp [psWithBrk, Arm64FastState.withBrk, forceBv64_eq]

@[simp] private theorem psWithPhysMemAvail_guardedStatic (ps : Arm64PartialFastState) (n : Nat) :
    (psWithPhysMemAvail ps n).guardedStatic = ps.guardedStatic := rfl

@[simp] private theorem psWithPhysMemAvail_fs_mem (ps : Arm64PartialFastState) (n : Nat) :
    (psWithPhysMemAvail ps n).fs.mem = ps.fs.mem := by
  simp [psWithPhysMemAvail, Arm64FastState.withPhysMemAvail, forceNat_eq]

@[simp] private theorem psWithMemTags_guardedStatic (ps : Arm64PartialFastState) (fm : FastMem)
    (mt : PartialMemTags) :
    (psWithMemTags ps fm mt).guardedStatic = ps.guardedStatic := by
  simp [psWithMemTags, PartialMemTags.force_eq]

@[simp] private theorem psWithMemTags_fs_mem (ps : Arm64PartialFastState) (fm : FastMem)
    (mt : PartialMemTags) :
    (psWithMemTags ps fm mt).fs.mem = fm := by
  simp [psWithMemTags, PartialMemTags.force_eq, Arm64FastState.withMem]

@[simp] private theorem retSyscallConc_guardedStatic (ps : Arm64PartialFastState) (v : BitVec 64) :
    (retSyscallConc ps v).guardedStatic = ps.guardedStatic := by
  simp [retSyscallConc]

@[simp] private theorem retSyscallConc_fs_mem (ps : Arm64PartialFastState) (v : BitVec 64) :
    (retSyscallConc ps v).fs.mem = ps.fs.mem := by
  simp [retSyscallConc]

@[simp] private theorem retSyscallTag_guardedStatic (ps : Arm64PartialFastState) (v : BitVec 64)
    (tag : RegTag) :
    (retSyscallTag ps v tag).guardedStatic = ps.guardedStatic := by
  simp [retSyscallTag]

@[simp] private theorem retSyscallTag_fs_mem (ps : Arm64PartialFastState) (v : BitVec 64)
    (tag : RegTag) :
    (retSyscallTag ps v tag).fs.mem = ps.fs.mem := by
  simp [retSyscallTag]

private theorem sys_guarded_same {ps ps' : Arm64PartialFastState} {m : AsmCore.Memory}
    (hgs : ps'.guardedStatic = ps.guardedStatic)
    (hfm : ps'.fs.mem = ps.fs.mem) :
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps → GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic m m) :=
  ⟨hgs, fun hgm =>
    ⟨guardedStaticMapped_of_same_perm hgs (fun _ _ hm => by rw [hfm]; exact hm) hgm,
     GuardedPreserved.refl _ _⟩⟩

private theorem sys_guarded_same_retConc (ps : Arm64PartialFastState) (v : BitVec 64)
    {m : AsmCore.Memory} :
    (retSyscallConc ps v).guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped (retSyscallConc ps v) ∧ GuardedPreserved ps.guardedStatic m m) :=
  sys_guarded_same (retSyscallConc_guardedStatic ps v) (retSyscallConc_fs_mem ps v)

private theorem sys_guarded_same_setStatus (ps : Arm64PartialFastState) (st : AsmCore.ExecStatus)
    {m : AsmCore.Memory} :
    (ps.setStatus st).guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped (ps.setStatus st) ∧ GuardedPreserved ps.guardedStatic m m) :=
  sys_guarded_same (Arm64PartialFastState.setStatus_guardedStatic ps st)
    (Arm64PartialFastState.setStatus_fs_mem ps st)

private theorem sys_guarded_write_post {ps0 ps1 ps' : Arm64PartialFastState}
    {m0 m1 : AsmCore.Memory}
    (hgs1 : ps1.guardedStatic = ps0.guardedStatic)
    (hperm1 : ∀ a, ps1.fs.mem.perm a = ps0.fs.mem.perm a)
    (hgp1 : GuardedStaticMapped ps0 → GuardedPreserved ps0.guardedStatic m0 m1)
    (hgs2 : ps'.guardedStatic = ps1.guardedStatic)
    (hfm2 : ps'.fs.mem = ps1.fs.mem) :
    ps'.guardedStatic = ps0.guardedStatic ∧
    (GuardedStaticMapped ps0 →
      GuardedStaticMapped ps' ∧ GuardedPreserved ps0.guardedStatic m0 m1) :=
  ⟨hgs2.trans hgs1, fun hgm =>
    ⟨guardedStaticMapped_of_same_perm (hgs2.trans hgs1)
      (fun a _ hm => by rw [hfm2, hperm1 a]; exact hm) hgm,
     hgp1 hgm⟩⟩

private theorem unmapNonFrozen_cells_outside {m : AsmCore.Memory} {addr : BitVec 64} {len : Nat}
    {a : BitVec 64} (h : ¬ ((a - addr).toNat < len)) :
    (m.unmapNonFrozen addr len).cells a = m.cells a := by
  rw [unmapNonFrozen_cells_eq]
  simp only [h, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem mapZero_cells_outside {m : AsmCore.Memory} {addr : BitVec 64} {len : Nat}
    {a : BitVec 64} (h : ¬ ((a - addr).toNat < len)) :
    (m.mapZero addr len).cells a = m.cells a := by
  rw [mapZero_cells_eq]
  simp only [h, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem mapZero_cells_of_mapped {m : AsmCore.Memory} {addr : BitVec 64} {len : Nat}
    {a : BitVec 64} (hm : (m.perm a).mapped = true) :
    (m.mapZero addr len).cells a = m.cells a := by
  rw [mapZero_cells_eq]
  simp only [hm, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem setPermNonFrozen_cells_outside {m : AsmCore.Memory} {addr : BitVec 64} {len : Nat}
    {p : AsmCore.Perm} {a : BitVec 64} (h : ¬ ((a - addr).toNat < len)) :
    (m.setPermNonFrozen addr len p).cells a = m.cells a := by
  rw [setPermNonFrozen_cells_eq]
  simp only [h, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem zeroNonFrozen_cells_outside {m : AsmCore.Memory} {addr : BitVec 64} {len : Nat}
    {a : BitVec 64} (h : ¬ ((a - addr).toNat < len)) :
    (m.zeroNonFrozen addr len).cells a = m.cells a := by
  rw [zeroNonFrozen_cells_eq]
  simp only [h, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem fastMem_perm_unmapNonFrozen_outside {fm : FastMem} {addr : BitVec 64} {len : Nat}
    {a : BitVec 64} (h : ¬ ((a - addr).toNat < len)) :
    (fm.unmapNonFrozen addr len).perm a = fm.perm a := by
  rw [FastMem.perm_eq, FastMem.perm_eq, FastMem.toMem_unmapNonFrozen]
  exact perm_of_cells_eq (unmapNonFrozen_cells_outside h)

private theorem fastMem_perm_mapZero_outside {fm : FastMem} {addr : BitVec 64} {len : Nat}
    {perm : AsmCore.Perm} {anon : Bool} {a : BitVec 64} (h : ¬ ((a - addr).toNat < len)) :
    (fm.mapZero addr len perm anon).perm a = fm.perm a := by
  rw [FastMem.perm_eq, FastMem.perm_eq, FastMem.toMem_mapZero]
  unfold AsmCore.Mem.perm
  dsimp only
  simp only [h, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem fastMem_perm_mapZero_of_mapped {fm : FastMem} {addr : BitVec 64} {len : Nat}
    {perm : AsmCore.Perm} {anon : Bool} {a : BitVec 64} (hm : (fm.perm a).mapped = true) :
    (fm.mapZero addr len perm anon).perm a = fm.perm a := by
  rw [FastMem.perm_eq] at hm
  rw [FastMem.perm_eq, FastMem.perm_eq, FastMem.toMem_mapZero]
  apply perm_of_cells_eq
  dsimp only
  simp only [hm, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem fastMem_perm_setPermNonFrozen_outside {fm : FastMem} {addr : BitVec 64} {len : Nat}
    {perm : AsmCore.Perm} {a : BitVec 64} (h : ¬ ((a - addr).toNat < len)) :
    (fm.setPermNonFrozen addr len perm).perm a = fm.perm a := by
  rw [FastMem.perm_eq, FastMem.perm_eq, FastMem.toMem_setPermNonFrozen]
  exact perm_of_cells_eq (setPermNonFrozen_cells_outside h)

private theorem fastMem_perm_zeroNonFrozen_outside {fm : FastMem} {addr : BitVec 64} {len : Nat}
    {a : BitVec 64} (h : ¬ ((a - addr).toNat < len)) :
    (fm.zeroNonFrozen addr len).perm a = fm.perm a := by
  rw [FastMem.perm_eq, FastMem.perm_eq, FastMem.toMem_zeroNonFrozen]
  exact perm_of_cells_eq (zeroNonFrozen_cells_outside h)

private theorem not_sub_lt_of_overlapsGuarded_false {gs : List (BitVec 64 × Nat)}
    {addr : BitVec 64} {len : Nat}
    (hlim : addr.toNat + len ≤ Arm64.USER_VA_LIMIT)
    (hno : overlapsGuarded gs addr len = false)
    {p : BitVec 64 × Nat} (hp : p ∈ gs) (hp_lim : p.1.toNat + p.2 ≤ Arm64.USER_VA_LIMIT)
    {a : BitVec 64} (ha : inAddrRange p.1 p.2 a = true) :
    ¬ ((a - addr).toNat < len) := by
  have hwrap : addr.toNat + len ≤ 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT at hlim; omega
  have hpwrap : p.1.toNat + p.2 ≤ 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT at hp_lim; omega
  have hdisj := overlapsGuarded_false_disjoint hno p hp a ((inAddrRange_iff_bounds hpwrap).mp ha)
  intro hlt
  exact hdisj ((sub_lt_iff_bounds hwrap).mp hlt)

private theorem sys_guarded_vma_static {ps ps' : Arm64PartialFastState} {m m' : AsmCore.Memory}
    {addr : BitVec 64} {size : Nat}
    (hgs : ps'.guardedStatic = ps.guardedStatic)
    (hlim : addr.toNat + size ≤ Arm64.USER_VA_LIMIT)
    (hno : overlapsGuarded ps.guardedStatic addr size = false)
    (hsh : ∀ a, ¬ ((a - addr).toNat < size) → ps'.fs.mem.perm a = ps.fs.mem.perm a)
    (hre : ∀ a, ¬ ((a - addr).toNat < size) → m'.cells a = m.cells a) :
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic m m') := by
  refine ⟨hgs, fun hgm => ⟨?_, ?_⟩⟩
  · intro p hp
    rw [hgs] at hp
    obtain ⟨hp_lim, hp_map⟩ := hgm p hp
    refine ⟨hp_lim, fun a ha => ?_⟩
    have hout := not_sub_lt_of_overlapsGuarded_false hlim hno hp hp_lim ha
    rw [hsh a hout]
    exact hp_map a ha
  · intro p hp a ha
    obtain ⟨hp_lim, _⟩ := hgm p hp
    exact hre a (not_sub_lt_of_overlapsGuarded_false hlim hno hp hp_lim ha)

private theorem not_sub_lt_shadow_of_lt_userVa {id : Nat} {off : BitVec 64} {len : Nat}
    {a : BitVec 64} (ha : a.toNat < Arm64.USER_VA_LIMIT)
    (hid : id < MAX_MMAP_REGIONS) (hle : off.toNat + len ≤ SHADOW_MMAP_STRIDE) :
    ¬ ((a - (shadowBaseOfId id + off)).toNat < len) := by
  have hsb : (shadowBaseOfId id).toNat = SHADOW_MMAP_BASE + id * SHADOW_MMAP_STRIDE := by
    unfold shadowBaseOfId SHADOW_MMAP_BASE SHADOW_MMAP_STRIDE MAX_MMAP_REGIONS at *
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hadd : (shadowBaseOfId id + off).toNat = (shadowBaseOfId id).toNat + off.toNat := by
    rw [BitVec.toNat_add, hsb]
    unfold SHADOW_MMAP_BASE SHADOW_MMAP_STRIDE MAX_MMAP_REGIONS at *
    exact Nat.mod_eq_of_lt (by omega)
  have hwrap : (shadowBaseOfId id + off).toNat + len ≤ 2 ^ 64 := by
    rw [hadd, hsb]
    unfold SHADOW_MMAP_BASE SHADOW_MMAP_STRIDE MAX_MMAP_REGIONS at *
    omega
  intro hlt
  have hlo := ((sub_lt_iff_bounds hwrap).mp hlt).1
  rw [hadd, hsb] at hlo
  have huv := userVaLimit_le_shadowBase
  omega

private theorem guardedStatic_s_mapped {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) (hgm : GuardedStaticMapped ps)
    {p : BitVec 64 × Nat} (hp : p ∈ ps.guardedStatic) {a : BitVec 64}
    (ha : inAddrRange p.1 p.2 a = true) :
    a.toNat < Arm64.USER_VA_LIMIT ∧ (s.mem.perm a).mapped = true := by
  obtain ⟨hp_lim, hp_map⟩ := hgm p hp
  have hpwrap : p.1.toNat + p.2 ≤ 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT at hp_lim; omega
  have hbounds := (inAddrRange_iff_bounds hpwrap).mp ha
  have ha_lt : a.toNat < Arm64.USER_VA_LIMIT := by omega
  have hpm : (ps.fs.mem.perm a).mapped = true := hp_map a ha
  have hno_act : ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a := by
    intro r hr ⟨hact, hlo, hhi⟩
    have hrb := (h.placementOk.2.2.2.2.1 r hr hact).2.2.2.2.2
    have hwrap_r : (ρ r.id).toNat + r.len ≤ 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT at hrb; omega
    let off := a.toNat - (ρ r.id).toNat
    have ha_eq : ρ r.id + BitVec.ofNat 64 off = a := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hnone := h.relDisjointStatic r hr hact off (by omega)
    rw [← ha_eq, hnone] at hpm
    cases hpm
  have ⟨hperm_eq, _, _⟩ := h.staticMem a ha_lt hno_act
  exact ⟨ha_lt, by rw [hperm_eq]; exact hpm⟩

private theorem sys_guarded_vma_rel {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {m' : AsmCore.Memory} {r : MmapRegion} {off : BitVec 64} {size : Nat}
    (h : ps.Agrees ρ s) (hr : r ∈ ps.mmaps) (hact : r.active = true)
    (hle : off.toNat + size ≤ r.len)
    (hgs : ps'.guardedStatic = ps.guardedStatic)
    (hsh : ∀ a, a.toNat < Arm64.USER_VA_LIMIT → ps'.fs.mem.perm a = ps.fs.mem.perm a)
    (hre : ∀ a, ¬ ((a - (ρ r.id + off)).toNat < size) → m'.cells a = s.mem.cells a) :
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem m') := by
  have hrb := (h.placementOk.2.2.2.2.1 r hr hact).2.2.2.2.2
  have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
  have hra_toNat : (ρ r.id + off).toNat = (ρ r.id).toNat + off.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hwrap : (ρ r.id + off).toNat + size ≤ 2 ^ 64 := by omega
  refine ⟨hgs, fun hgm => ⟨?_, ?_⟩⟩
  · exact guardedStaticMapped_of_same_perm hgs (fun a ha hm => by rw [hsh a ha]; exact hm) hgm
  · intro p hp a ha
    obtain ⟨hp_lim, hp_map⟩ := hgm p hp
    have hpm : (ps.fs.mem.perm a).mapped = true := hp_map a ha
    apply hre a
    intro hlt
    have hb := (sub_lt_iff_bounds hwrap).mp hlt
    let k := a.toNat - (ρ r.id).toNat
    have hk_lt : k < r.len := by omega
    have ha_eq : ρ r.id + BitVec.ofNat 64 k = a := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hnone := h.relDisjointStatic r hr hact k hk_lt
    rw [← ha_eq, hnone] at hpm
    cases hpm

private theorem not_sub_lt_of_canMap_and_mapped {m : AsmCore.Memory} {base : BitVec 64} {len : Nat}
    {a : BitVec 64}
    (hlim : base.toNat + len ≤ Arm64.USER_VA_LIMIT)
    (hcm : m.canMap base len = true)
    (hm : (m.perm a).mapped = true) :
    ¬ ((a - base).toNat < len) := by
  have hwrap : base.toNat + len ≤ 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT at hlim; omega
  intro hlt
  have hb := (sub_lt_iff_bounds hwrap).mp hlt
  let k := a.toNat - base.toNat
  have hk_lt : k < len := by omega
  have ha_eq : base + BitVec.ofNat 64 k = a := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [AsmCore.Mem.canMap, allPerm_iff_forall] at hcm
  have hnk := hcm k hk_lt
  rw [ha_eq, hm] at hnk
  cases hnk

private theorem sys_guarded_vma_fresh_map {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {m' : AsmCore.Memory}
    (h : ps.Agrees ρ s)
    (hgs : ps'.guardedStatic = ps.guardedStatic)
    (hsh : ∀ a, a.toNat < Arm64.USER_VA_LIMIT →
      (ps.fs.mem.perm a).mapped = true → (ps'.fs.mem.perm a).mapped = true)
    (hre : ∀ a, (s.mem.perm a).mapped = true → m'.cells a = s.mem.cells a) :
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem m') :=
  ⟨hgs, fun hgm =>
    ⟨guardedStaticMapped_of_same_perm hgs hsh hgm,
     fun _ hp a ha => hre a (guardedStatic_s_mapped h hgm hp ha).2⟩⟩

private theorem fastExecMmapFixedStatic_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    {prot : BitVec 64} {len : Nat}
    (hprot_eq : s.readReg64 .x2 = prot)
    (hprot_ok : prot = AsmCore.MMAP_PROT_RW ∨ prot = AsmCore.MMAP_PROT_NONE)
    (hx0_eq : s.readReg64 .x0 = ps.fs.readReg64 .x0)
    (hx1_eq : (s.readReg64 .x1).toNat = len)
    (hlen_ne : len ≠ 0)
    (hflags_eq : s.readReg64 .x3 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED)
    (hx5_eq : s.readReg64 .x5 = 0#64)
    (hstep : fastExecMmapFixedStatic ps (ps.fs.readReg64 .x0) prot (AsmCore.pageAlignUp len) = some ps') :
    ∃ sRaw, (∀ sr, Arm64.execMmapRel s sr ↔ sr = sRaw) ∧
      (ps'.Agrees ρ sRaw ∧ ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem sRaw.mem)) ∧
      s.mem.KeepsFrozen sRaw.mem ∧ sRaw.tpidrEl0 = s.tpidrEl0 := by
  unfold fastExecMmapFixedStatic at hstep
  dsimp only at hstep
  split at hstep
  · cases hstep
  rename_i hbounds_f
  simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_or, Nat.not_lt, Classical.not_not] at hbounds_f
  obtain ⟨⟨hmod0, hmin⟩, hlim⟩ := hbounds_f
  split at hstep
  · cases hstep
  rename_i hnfrz_f
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hnfrz_f
  have hnfrz : ps.fs.mem.fastAllNonFrozen (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) = true :=
    Bool.eq_true_of_ne_false hnfrz_f.1
  have hno_g : overlapsGuarded ps.guardedStatic (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) = false :=
    Bool.eq_false_iff.mpr hnfrz_f.2
  split at hstep
  · cases hstep
  rename_i hsafe_f
  have hsafe : noActiveMmaps ps.mmaps = true ∨
      ps.fs.mem.fastAllMapped (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) = true := by
    cases hm : ps.fs.mem.fastAllMapped (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len)
    · cases hna : noActiveMmaps ps.mmaps
      · rw [hm, hna] at hsafe_f; simp at hsafe_f
      · exact Or.inl rfl
    · exact Or.inr rfl
  have hfq := static_range_fastQueries_eq h hlim hsafe
  have hnf_s : s.mem.allPerm (fun p => !p.frozen) (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) = true := by
    rw [← hfq.2.1]; exact hnfrz
  have hrecl_eq : ps.fs.mem.fastCountRw (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) =
      s.mem.countRw (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) := hfq.2.2.2.2.2.1
  let sRaw := Arm64.applySyscallResult s
    (AsmCore.execMmapAt s.mem s.os (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) prot
      (s.mem.unmapNonFrozen (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len))
      (s.mem.countRw (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len))
      (s.mem.countPerm (·.mapped) (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len))
      (s.mem.countDataRw s.os.isStackByte (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len)))
  have hrel : ∀ sr, Arm64.execMmapRel s sr ↔ sr = sRaw := by
    intro sr
    unfold Arm64.execMmapRel AsmCore.execMmapRel Arm64.arm64Args Arm64.arm64Abi
    dsimp only
    rw [hx0_eq, hx1_eq, hprot_eq, hflags_eq, hx5_eq]
    have hvalid_prot : (prot != AsmCore.MMAP_PROT_RW && prot != AsmCore.MMAP_PROT_NONE) = false := by
      rcases hprot_ok with rfl | rfl <;> decide
    have hlen0 : (len == 0) = false := beq_eq_false_iff_ne.mpr hlen_ne
    have hbd : ((ps.fs.readReg64 .x0).toNat % AsmCore.PAGE_SIZE != 0 ||
        (ps.fs.readReg64 .x0).toNat < AsmCore.MMAP_MIN_ADDR ||
        !decide ((ps.fs.readReg64 .x0).toNat + AsmCore.pageAlignUp len ≤ Arm64.USER_VA_LIMIT)) = false := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not,
        Bool.not_eq_false', decide_eq_true_eq]
      exact ⟨⟨hmod0, by omega⟩, hlim⟩
    have hva_eq : (BitVec.ofNat 64 Arm64.USER_VA_LIMIT).toNat = Arm64.USER_VA_LIMIT := by decide
    simp only [hvalid_prot, bne_self_eq_false, Bool.and_false, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte, hlen0, beq_self_eq_true, hva_eq, hbd, hnf_s, Bool.not_true]
    rfl
  -- Step 1: unmapNonFrozen agreement
  obtain ⟨hag1, _⟩ := agrees_static_vma_unmap h hlim hsafe hnfrz
  let psUnm := psWithMemTags ps (ps.fs.mem.unmapNonFrozen (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len))
    (ps.memTags.clearRange (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len))
  let sUnm := s.setMem (s.mem.unmapNonFrozen (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len))
  have hwrap : (ps.fs.readReg64 .x0).toNat + AsmCore.pageAlignUp len ≤ 2 ^ 64 := by
    unfold Arm64.USER_VA_LIMIT at hlim; omega
  have hno_rng : ∀ k < AsmCore.pageAlignUp len, ∀ r ∈ psUnm.mmaps,
      ¬ InActiveMmap ρ r (ps.fs.readReg64 .x0 + BitVec.ofNat 64 k) := by
    simpa only [psUnm, psWithMemTags, PartialMemTags.force_eq] using static_range_not_inActiveMmap h hsafe
  have hunmap_sh1 : ∀ k < AsmCore.pageAlignUp len,
      (psUnm.fs.mem.perm (ps.fs.readReg64 .x0 + BitVec.ofNat 64 k)).mapped = false := by
    intro k hk
    simp only [psUnm, psWithMemTags, PartialMemTags.force_eq, Arm64FastState.withMem]
    rw [FastMem.perm_eq, FastMem.toMem_unmapNonFrozen]
    have hnf_k : (!(ps.fs.mem.toMem.perm (ps.fs.readReg64 .x0 + BitVec.ofNat 64 k)).frozen) = true := by
      rw [FastMem.fastAllNonFrozen_eq h.permSound, allPerm_iff_forall] at hnfrz
      exact hnfrz k hk
    have hin_k : (ps.fs.readReg64 .x0 + BitVec.ofNat 64 k - ps.fs.readReg64 .x0).toNat < AsmCore.pageAlignUp len := by
      rw [bv64_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk
    have hcn : (ps.fs.mem.toMem.unmapNonFrozen (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len)).cells
        (ps.fs.readReg64 .x0 + BitVec.ofNat 64 k) = none := by
      rw [unmapNonFrozen_cells_eq]; simp only [decide_eq_true hin_k, hnf_k, Bool.and_self, ↓reduceIte]
    rw [perm_of_cells_none hcn]; rfl
  let lo' :=
    if ps.fs.mem.fastAllMapped (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) then ps.staticLoEnd
    else if (ps.fs.readReg64 .x0).toNat + AsmCore.pageAlignUp len ≤ ps.staticHiStart then
      max ps.staticLoEnd ((ps.fs.readReg64 .x0).toNat + AsmCore.pageAlignUp len)
    else ps.staticLoEnd
  let hi' :=
    if ps.fs.mem.fastAllMapped (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) then ps.staticHiStart
    else if (ps.fs.readReg64 .x0).toNat + AsmCore.pageAlignUp len ≤ ps.staticHiStart then ps.staticHiStart
    else min ps.staticHiStart (ps.fs.readReg64 .x0).toNat
  have hgapB : AsmCore.MMAP_MIN_ADDR ≤ lo' ∧ lo' ≤ hi' ∧ hi' ≤ Arm64.USER_VA_LIMIT := by
    have hp := h.placementOk
    have hp1 := hp.1
    have hp2 := hp.2.1
    have hp3 := hp.2.2.1
    cases hm : ps.fs.mem.fastAllMapped (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len)
    · dsimp only [lo', hi']; simp only [hm, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : (ps.fs.readReg64 .x0).toNat + AsmCore.pageAlignUp len ≤ ps.staticHiStart
      · simp only [hle, ↓reduceIte]; exact ⟨by omega, by omega, hp3⟩
      · simp only [hle, ↓reduceIte]
        have hge : ps.staticLoEnd ≤ (ps.fs.readReg64 .x0).toNat := by
          by_cases h2 : ps.staticLoEnd ≤ (ps.fs.readReg64 .x0).toNat
          · exact h2
          · exfalso
            simp [hm, hle, h2] at hsafe_f
        exact ⟨hp1, by omega, by omega⟩
    · dsimp only [lo', hi']; simp only [hm, ↓reduceIte]
      exact ⟨hp1, hp2, hp3⟩
  have hlo_mono : psUnm.staticLoEnd ≤ lo' := by
    simp only [psUnm, psWithMemTags, PartialMemTags.force_eq, lo']
    split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_max_left _ _
      · exact Nat.le_refl _
  have hhi_mono : hi' ≤ psUnm.staticHiStart := by
    simp only [psUnm, psWithMemTags, PartialMemTags.force_eq, hi']
    split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_refl _
      · exact Nat.min_le_left _ _
  have hnew_out : ∀ a : BitVec 64, lo' ≤ a.toNat → a.toNat < hi' →
      ¬ ((a - ps.fs.readReg64 .x0).toNat < AsmCore.pageAlignUp len) := by
    intro a hlo hhi hlt
    have hr := (sub_lt_iff_bounds hwrap).mp hlt
    cases hm : ps.fs.mem.fastAllMapped (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len)
    · dsimp only [lo', hi'] at hlo hhi
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at hlo hhi
      by_cases hle : (ps.fs.readReg64 .x0).toNat + AsmCore.pageAlignUp len ≤ ps.staticHiStart
      · simp only [hle, ↓reduceIte] at hlo hhi; omega
      · simp only [hle, ↓reduceIte] at hlo hhi; omega
    · dsimp only [lo', hi'] at hlo hhi
      simp only [hm, ↓reduceIte] at hlo hhi
      have hnone := h.shadowGapUnmapped a hlo hhi
      rw [FastMem.fastAllMapped_eq h.permSound, allPerm_iff_forall] at hm
      have hmp := hm (a.toNat - (ps.fs.readReg64 .x0).toNat) (by omega)
      rw [bv64_add_sub_toNat hr.1, ← FastMem.perm_eq, hnone] at hmp; cases hmp
  -- Now split on `prot == MMAP_PROT_NONE` vs `MMAP_PROT_RW` (and physical OOM)
  refine ⟨sRaw, hrel, ?_, ?_, ?_⟩
  · by_cases hpn : (prot == AsmCore.MMAP_PROT_NONE) = true
    · simp only [hpn, ↓reduceIte] at hstep
      injection hstep with hps'
      subst hps'
      obtain ⟨hag2, _⟩ := agrees_static_vma_mapZero hag1 AsmCore.Perm.protNone (Or.inr rfl)
        hlim hno_rng hunmap_sh1 hgapB hlo_mono hhi_mono hnew_out
      simp only [beq_self_eq_true, ↓reduceIte, PartialMemTags.force_eq] at hag2
      have hag2' : ({ ps with
          fs := ps.fs.withMem ((ps.fs.mem.unmapNonFrozen (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len)).mapZero
            (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) AsmCore.Perm.protNone true)
          memTags := ps.memTags.clearRange (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len)
          staticLoEnd := lo'
          staticHiStart := hi' }).Agrees ρ
          (sUnm.setMem ((sUnm.mem.mapZero (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len)).setPermNonFrozen
            (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) AsmCore.Perm.protNone)) := by
        have hmt := agrees_of_memTags_get_eq hag2
          (mt := ps.memTags.clearRange (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len))
          (fun a => by
            simp only [psWithMemTags, PartialMemTags.force_eq, PartialMemTags.get_clearRange]
            cases inAddrRange (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) a <;> rfl)
          (by
            simp only [psWithMemTags, PartialMemTags.force_eq]
            exact PartialMemTags.idsLt_clearRange _ _ h.memTagsIdsLt)
        simpa [psUnm, psWithMemTags, PartialMemTags.force_eq, Arm64FastState.withMem] using hmt
      have hag3 := psWithPhysMemAvail_agrees hag2'
        (if ps.fs.mem.fastCountRw (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) == 0 then ps.fs.physMemAvail
         else ps.fs.physMemAvail + ps.fs.mem.fastCountRw (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len))
      let s3 := (sUnm.setMem ((sUnm.mem.mapZero (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len)).setPermNonFrozen
        (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) AsmCore.Perm.protNone)).setPhysMemAvail
        (if ps.fs.mem.fastCountRw (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) == 0 then ps.fs.physMemAvail
         else ps.fs.physMemAvail + ps.fs.mem.fastCountRw (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len))
      have hag3' := agrees_setVmAndClearStack hag3
        (s.os.totalVm + AsmCore.pageAlignUp len -
          s.mem.countPerm (·.mapped) (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len))
        (s.os.dataVm - s.mem.countDataRw s.os.isStackByte (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len))
        (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len)
      have hag4 := retSyscallConc_agrees hag3' (ps.fs.readReg64 .x0)
      have hsraw : sRaw =
          ((({ s3 with os := ((s3.os.setVmAccounting
              (s.os.totalVm + AsmCore.pageAlignUp len -
                s.mem.countPerm (·.mapped) (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len))
              (s.os.dataVm - s.mem.countDataRw s.os.isStackByte (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len))).clearStackRange
              (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len)) }).writeReg64
            .x0 (ps.fs.readReg64 .x0)).advancePC) := by
        dsimp only [sRaw, s3, AsmCore.execMmapAt]
        simp only [hpn, agrees_rlimitAsExceeded_false h, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          applySyscallResult_retVal_eq]
        rw [hrecl_eq]
        cases h0 : (s.mem.countRw (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte, h.physMemAvail]; rfl
        · simp only [↓reduceIte, ← h.physMemAvail]; rfl
      rw [hsraw]
      refine ⟨by simpa only [psWithPhysMemAvail, PartialMemTags.force_eq, Arm64FastState.withPhysMemAvail,
          forceNat_eq] using hag4,
        sys_guarded_vma_static (by simp [PartialMemTags.force_eq]) hlim hno_g
          (fun a hout => by
            simp only [retSyscallConc_fs_mem, PartialMemTags.force_eq,
              Arm64FastState.withPhysMemAvail, Arm64FastState.withMem, forceNat_eq]
            rw [fastMem_perm_mapZero_outside hout, fastMem_perm_unmapNonFrozen_outside hout])
          (fun a hout => by
            dsimp only [s3, sUnm, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg64,
              Arm64.CpuState.setPhysMemAvail, Arm64.CpuState.setMem]
            rw [setPermNonFrozen_cells_outside hout, mapZero_cells_outside hout,
              unmapNonFrozen_cells_outside hout])⟩
    · have hpnF := Bool.eq_false_iff.mpr hpn
      simp only [hpnF, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hoom : (!decide (AsmCore.pageAlignUp len ≤
          ps.fs.physMemAvail + ps.fs.mem.fastCountRw (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len))) = true
      · simp only [hoom, ↓reduceIte] at hstep
        injection hstep with hps'
        subst hps'
        have hsraw : sRaw = s.setStatus .OutOfMemory := by
          dsimp only [sRaw, AsmCore.execMmapAt]
          simp only [hpnF, agrees_rlimitAsExceeded_false h, agrees_rlimitDataExceeded_false h,
            Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
          rw [h.physMemAvail, ← hrecl_eq, hoom]
          rfl
        rw [hsraw]
        exact ⟨Arm64PartialFastState.setStatus_agrees h .OutOfMemory,
          sys_guarded_same_setStatus ps .OutOfMemory⟩
      · have hoomF := Bool.eq_false_iff.mpr hoom
        simp only [hoomF, Bool.false_eq_true, ↓reduceIte] at hstep
        injection hstep with hps'
        subst hps'
        obtain ⟨hag2, _⟩ := agrees_static_vma_mapZero hag1 AsmCore.Perm.rw (Or.inl rfl)
          hlim hno_rng hunmap_sh1 hgapB hlo_mono hhi_mono hnew_out
        simp only [show (AsmCore.Perm.rw == AsmCore.Perm.protNone) = false by decide,
          Bool.false_eq_true, ↓reduceIte, PartialMemTags.force_eq] at hag2
        have hag2' : ({ ps with
            fs := ps.fs.withMem ((ps.fs.mem.unmapNonFrozen (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len)).mapZero
              (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) AsmCore.Perm.rw true)
            memTags := ps.memTags.clearRange (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len)
            staticLoEnd := lo'
            staticHiStart := hi' }).Agrees ρ
            (sUnm.setMem (sUnm.mem.mapZero (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len))) := by
          have hmt := agrees_of_memTags_get_eq hag2
            (mt := ps.memTags.clearRange (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len))
            (fun a => by
              simp only [psWithMemTags, PartialMemTags.force_eq, PartialMemTags.get_clearRange]
              cases inAddrRange (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) a <;> rfl)
            (by
              simp only [psWithMemTags, PartialMemTags.force_eq]
              exact PartialMemTags.idsLt_clearRange _ _ h.memTagsIdsLt)
          simpa [psUnm, psWithMemTags, PartialMemTags.force_eq, Arm64FastState.withMem] using hmt
        have hag3 := psWithPhysMemAvail_agrees hag2'
          (ps.fs.physMemAvail + ps.fs.mem.fastCountRw (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) -
            AsmCore.pageAlignUp len)
        let s3 := (sUnm.setMem (sUnm.mem.mapZero (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len))).setPhysMemAvail
          (ps.fs.physMemAvail + ps.fs.mem.fastCountRw (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) -
            AsmCore.pageAlignUp len)
        have hag3' := agrees_setVmAndClearStack hag3
          (s.os.totalVm + AsmCore.pageAlignUp len -
            s.mem.countPerm (·.mapped) (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len))
          (s.os.dataVm + AsmCore.pageAlignUp len -
            s.mem.countDataRw s.os.isStackByte (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len))
          (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len)
        have hag4 := retSyscallConc_agrees hag3' (ps.fs.readReg64 .x0)
        have hsraw : sRaw =
            ((({ s3 with os := ((s3.os.setVmAccounting
                (s.os.totalVm + AsmCore.pageAlignUp len -
                  s.mem.countPerm (·.mapped) (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len))
                (s.os.dataVm + AsmCore.pageAlignUp len -
                  s.mem.countDataRw s.os.isStackByte (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len))).clearStackRange
                (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len)) }).writeReg64 .x0 (ps.fs.readReg64 .x0)).advancePC) := by
          dsimp only [sRaw, s3, AsmCore.execMmapAt]
          simp only [hpnF, agrees_rlimitAsExceeded_false h, agrees_rlimitDataExceeded_false h,
            Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
          rw [h.physMemAvail, ← hrecl_eq, hoomF]
          simp only [Bool.false_eq_true, ↓reduceIte]; rfl
        rw [hsraw]
        refine ⟨by simpa only [psWithPhysMemAvail, PartialMemTags.force_eq, Arm64FastState.withPhysMemAvail,
            forceNat_eq] using hag4,
          sys_guarded_vma_static (by simp [PartialMemTags.force_eq]) hlim hno_g
            (fun a hout => by
              simp only [retSyscallConc_fs_mem, PartialMemTags.force_eq,
                Arm64FastState.withPhysMemAvail, Arm64FastState.withMem, forceNat_eq]
              rw [fastMem_perm_mapZero_outside hout, fastMem_perm_unmapNonFrozen_outside hout])
            (fun a hout => by
              dsimp only [s3, sUnm, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg64,
                Arm64.CpuState.setPhysMemAvail, Arm64.CpuState.setMem]
              rw [mapZero_cells_outside hout, unmapNonFrozen_cells_outside hout])⟩
  · dsimp only [sRaw, AsmCore.execMmapAt]
    simp only [agrees_rlimitAsExceeded_false h, agrees_rlimitDataExceeded_false h,
      Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    split
    · exact keepsFrozen_trans (keepsFrozen_trans (keepsFrozen_unmapNonFrozen s.mem _ _)
        (keepsFrozen_mapZero _ _ _)) (keepsFrozen_setPermNonFrozen _ _ _ AsmCore.Perm.protNone)
    · split
      · exact keepsFrozen_refl s.mem
      · exact keepsFrozen_trans (keepsFrozen_unmapNonFrozen s.mem _ _) (keepsFrozen_mapZero _ _ _)
  · exact applySyscallResult_tpidrEl0 s _

private theorem fastExecMmapFixedRelOpt_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    {id : Nat} {off prot : BitVec 64} {len : Nat}
    (hprot_eq : s.readReg64 .x2 = prot)
    (hprot_ok : prot = AsmCore.MMAP_PROT_RW ∨ prot = AsmCore.MMAP_PROT_NONE)
    (hx0_tag : ps.getGprTag .x0 = .relPtr id off)
    (hx1_eq : (s.readReg64 .x1).toNat = len)
    (hlen_ne : len ≠ 0)
    (hflags_eq : s.readReg64 .x3 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED)
    (hx5_eq : s.readReg64 .x5 = 0#64)
    (hstep : fastExecMmapFixedRelOpt ps id off (ps.fs.readReg64 .x0) prot (AsmCore.pageAlignUp len)
        (lookupMmapRegion ps.mmaps id) = some ps') :
    ∃ sRaw, (∀ sr, Arm64.execMmapRel s sr ↔ sr = sRaw) ∧
      (ps'.Agrees ρ sRaw ∧ ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem sRaw.mem)) ∧
      s.mem.KeepsFrozen sRaw.mem ∧ sRaw.tpidrEl0 = s.tpidrEl0 := by
  let size := AsmCore.pageAlignUp len
  cases hlu : lookupMmapRegion ps.mmaps id with
  | none => rw [hlu] at hstep; cases hstep
  | some r0 =>
    rw [hlu] at hstep
    unfold fastExecMmapFixedRelOpt at hstep
    dsimp only at hstep
    split at hstep
    · cases hstep
    rename_i hchk
    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, decide_eq_false_iff_not,
      not_or, Classical.not_not] at hchk
    obtain ⟨⟨⟨hact_ne, hoff_mod⟩, hle⟩, haddr_eq⟩ := hchk
    have hact0 : r0.active = true := Bool.eq_true_of_ne_false hact_ne
    obtain ⟨hr0_mem, hr0_id⟩ := lookupMmapRegion_mem hlu
    subst hr0_id
    split at hstep
    · cases hstep
    rename_i hnfrz_f
    have hnfrz : ps.fs.mem.fastAllNonFrozen (r0.shadowBase + off) (AsmCore.pageAlignUp len) = true := by
      rw [MmapRegion.shadowBase, ← haddr_eq]
      cases hb : ps.fs.mem.fastAllNonFrozen (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len)
      · rw [hb] at hnfrz_f; simp at hnfrz_f
      · rfl
    have hx0_ag := h.readReg64_agrees .x0
    rw [hx0_tag] at hx0_ag
    have hx0_real : s.readReg64 .x0 = ρ r0.id + off := hx0_ag.2
    have hr0_b := h.placementOk.2.2.2.2.1 r0 hr0_mem hact0
    have hfq := rel_subrange_fastQueries_eq h hr0_mem hact0 hle
    have hnf_s : s.mem.allPerm (fun p => !p.frozen) (ρ r0.id + off) (AsmCore.pageAlignUp len) = true := by
      rw [← hfq.1]; exact hnfrz
    have hrecl_eq : ps.fs.mem.fastCountRw (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) =
        s.mem.countRw (ρ r0.id + off) (AsmCore.pageAlignUp len) := by
      rw [haddr_eq, ← MmapRegion.shadowBase]; exact hfq.2.2.2.1
    have hra_toNat : (ρ r0.id + off).toNat = (ρ r0.id).toNat + off.toNat := by
      unfold Arm64.USER_VA_LIMIT at hr0_b
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hbd_s : ((ρ r0.id + off).toNat % AsmCore.PAGE_SIZE != 0 ||
        (ρ r0.id + off).toNat < AsmCore.MMAP_MIN_ADDR ||
        !decide ((ρ r0.id + off).toNat + AsmCore.pageAlignUp len ≤ Arm64.USER_VA_LIMIT)) = false := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not,
        Bool.not_eq_false', decide_eq_true_eq]
      rw [hra_toNat]
      refine ⟨⟨by rw [Nat.add_mod, hr0_b.2.2.2.1, hoff_mod]; rfl, by omega⟩, by omega⟩
    let ra := ρ r0.id + off
    let sRaw := Arm64.applySyscallResult s
      (AsmCore.execMmapAt s.mem s.os ra (AsmCore.pageAlignUp len) prot
        (s.mem.unmapNonFrozen ra (AsmCore.pageAlignUp len))
        (s.mem.countRw ra (AsmCore.pageAlignUp len))
        (s.mem.countPerm (·.mapped) ra (AsmCore.pageAlignUp len))
        (s.mem.countDataRw s.os.isStackByte ra (AsmCore.pageAlignUp len)))
    have hrel : ∀ sr, Arm64.execMmapRel s sr ↔ sr = sRaw := by
      intro sr
      unfold Arm64.execMmapRel AsmCore.execMmapRel Arm64.arm64Args Arm64.arm64Abi
      dsimp only
      rw [hx0_real, hx1_eq, hprot_eq, hflags_eq, hx5_eq]
      have hvalid_prot : (prot != AsmCore.MMAP_PROT_RW && prot != AsmCore.MMAP_PROT_NONE) = false := by
        rcases hprot_ok with rfl | rfl <;> decide
      have hlen0 : (len == 0) = false := beq_eq_false_iff_ne.mpr hlen_ne
      have hva_eq : (BitVec.ofNat 64 Arm64.USER_VA_LIMIT).toNat = Arm64.USER_VA_LIMIT := by decide
      simp only [hvalid_prot, bne_self_eq_false, Bool.and_false, Bool.or_false, Bool.false_eq_true,
        ↓reduceIte, hlen0, beq_self_eq_true, hva_eq, hbd_s, hnf_s, Bool.not_true]
      rfl
    have hids_x0 : (RegTag.relPtr r0.id off).idsLt ps.nextMmapId := h.mmapIdsLt r0 hr0_mem
    refine ⟨sRaw, hrel, ?_, ?_, ?_⟩
    · by_cases hpn : (prot == AsmCore.MMAP_PROT_NONE) = true
      · simp only [hpn, ↓reduceIte] at hstep
        injection hstep with hps'
        subst hps'
        obtain ⟨hag1, _⟩ := agrees_rel_subrange_mapFixed h hlu hact0 hle (Or.inr rfl) hnfrz
        simp only [beq_self_eq_true, ↓reduceIte] at hag1
        have hag2 := psWithPhysMemAvail_agrees hag1
          (if ps.fs.mem.fastCountRw (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) == 0 then ps.fs.physMemAvail
           else ps.fs.physMemAvail + ps.fs.mem.fastCountRw (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len))
        let s2 := (s.setMem (((s.mem.unmapNonFrozen ra (AsmCore.pageAlignUp len)).mapZero ra (AsmCore.pageAlignUp len)).setPermNonFrozen
          ra (AsmCore.pageAlignUp len) AsmCore.Perm.protNone)).setPhysMemAvail
          (if ps.fs.mem.fastCountRw (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) == 0 then ps.fs.physMemAvail
           else ps.fs.physMemAvail + ps.fs.mem.fastCountRw (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len))
        have hag2' := agrees_setVmAndClearStack hag2
          (s.os.totalVm + AsmCore.pageAlignUp len - s.mem.countPerm (·.mapped) ra (AsmCore.pageAlignUp len))
          (s.os.dataVm - s.mem.countDataRw s.os.isStackByte ra (AsmCore.pageAlignUp len))
          ra (AsmCore.pageAlignUp len)
        have hag3 := retSyscallTag_agrees hag2' (sv := ps.fs.readReg64 .x0) (av := ra)
          (tag := .relPtr r0.id off) ⟨haddr_eq, rfl⟩
          (by simp only [psWithPhysMemAvail, psWithMemTags, PartialMemTags.force_eq]; exact hids_x0)
        have hsraw : sRaw =
            ((({ s2 with os := ((s2.os.setVmAccounting
                (s.os.totalVm + AsmCore.pageAlignUp len - s.mem.countPerm (·.mapped) ra (AsmCore.pageAlignUp len))
                (s.os.dataVm - s.mem.countDataRw s.os.isStackByte ra (AsmCore.pageAlignUp len))).clearStackRange
                ra (AsmCore.pageAlignUp len)) }).writeReg64
              .x0 ra).advancePC) := by
          dsimp only [sRaw, s2, AsmCore.execMmapAt]
          simp only [hpn, agrees_rlimitAsExceeded_false h, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            applySyscallResult_retVal_eq]
          rw [hrecl_eq, h.physMemAvail]
          cases h0 : (s.mem.countRw ra (AsmCore.pageAlignUp len) == 0)
          · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
          · simp only [↓reduceIte, ← h.physMemAvail]; rfl
        rw [hsraw]
        have hps_eq :
            psWithMemTags ps
              ((ps.fs.mem.unmapNonFrozen (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len)).mapZero
                (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) AsmCore.Perm.protNone true)
              (ps.memTags.clearRange (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len)) =
            psWithMemTags ps
              ((ps.fs.mem.unmapNonFrozen (r0.shadowBase + off) (AsmCore.pageAlignUp len)).mapZero
                (r0.shadowBase + off) (AsmCore.pageAlignUp len) AsmCore.Perm.protNone true)
              (ps.memTags.clearRange (r0.shadowBase + off) (AsmCore.pageAlignUp len)) := by
          rw [haddr_eq, ← MmapRegion.shadowBase]
        rw [hps_eq]
        have hr0_v := h.mmapsWf.1 r0 hr0_mem
        have hstride : off.toNat + AsmCore.pageAlignUp len ≤ SHADOW_MMAP_STRIDE := by
          have := hr0_v.2.2.2; unfold MAX_MMAP_LEN SHADOW_MMAP_STRIDE at *; omega
        refine ⟨hag3, sys_guarded_vma_rel h hr0_mem hact0 hle (by simp)
          (fun a ha => by
            have hout := not_sub_lt_shadow_of_lt_userVa ha hr0_v.1 hstride
            simp only [retSyscallTag_fs_mem, psWithPhysMemAvail_fs_mem, psWithMemTags_fs_mem,
              MmapRegion.shadowBase]
            rw [fastMem_perm_mapZero_outside hout, fastMem_perm_unmapNonFrozen_outside hout])
          (fun a hout => by
            dsimp only [s2, ra, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg64,
              Arm64.CpuState.setPhysMemAvail, Arm64.CpuState.setMem] at *
            rw [setPermNonFrozen_cells_outside hout, mapZero_cells_outside hout,
              unmapNonFrozen_cells_outside hout])⟩
      · have hpnF := Bool.eq_false_iff.mpr hpn
        simp only [hpnF, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hoom : (!decide (AsmCore.pageAlignUp len ≤
            ps.fs.physMemAvail + ps.fs.mem.fastCountRw (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len))) = true
        · simp only [hoom, ↓reduceIte] at hstep
          injection hstep with hps'
          subst hps'
          have hsraw : sRaw = s.setStatus .OutOfMemory := by
            dsimp only [sRaw, AsmCore.execMmapAt]
            simp only [hpnF, agrees_rlimitAsExceeded_false h, agrees_rlimitDataExceeded_false h,
              Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
            rw [h.physMemAvail, ← hrecl_eq, hoom]; rfl
          rw [hsraw]
          exact ⟨Arm64PartialFastState.setStatus_agrees h .OutOfMemory,
            sys_guarded_same_setStatus ps .OutOfMemory⟩
        · have hoomF := Bool.eq_false_iff.mpr hoom
          simp only [hoomF, Bool.false_eq_true, ↓reduceIte] at hstep
          injection hstep with hps'
          subst hps'
          obtain ⟨hag1, _⟩ := agrees_rel_subrange_mapFixed h hlu hact0 hle (Or.inl rfl) hnfrz
          simp only [show (AsmCore.Perm.rw == AsmCore.Perm.protNone) = false by decide,
            Bool.false_eq_true, ↓reduceIte] at hag1
          have hag2 := psWithPhysMemAvail_agrees hag1
            (ps.fs.physMemAvail + ps.fs.mem.fastCountRw (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) -
              AsmCore.pageAlignUp len)
          let s2 := (s.setMem ((s.mem.unmapNonFrozen ra (AsmCore.pageAlignUp len)).mapZero ra (AsmCore.pageAlignUp len))).setPhysMemAvail
            (ps.fs.physMemAvail + ps.fs.mem.fastCountRw (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) -
              AsmCore.pageAlignUp len)
          have hag2' := agrees_setVmAndClearStack hag2
            (s.os.totalVm + AsmCore.pageAlignUp len - s.mem.countPerm (·.mapped) ra (AsmCore.pageAlignUp len))
            (s.os.dataVm + AsmCore.pageAlignUp len - s.mem.countDataRw s.os.isStackByte ra (AsmCore.pageAlignUp len))
            ra (AsmCore.pageAlignUp len)
          have hag3 := retSyscallTag_agrees hag2' (sv := ps.fs.readReg64 .x0) (av := ra)
            (tag := .relPtr r0.id off) ⟨haddr_eq, rfl⟩
            (by simp only [psWithPhysMemAvail, psWithMemTags, PartialMemTags.force_eq]; exact hids_x0)
          have hsraw : sRaw =
              ((({ s2 with os := ((s2.os.setVmAccounting
                  (s.os.totalVm + AsmCore.pageAlignUp len - s.mem.countPerm (·.mapped) ra (AsmCore.pageAlignUp len))
                  (s.os.dataVm + AsmCore.pageAlignUp len - s.mem.countDataRw s.os.isStackByte ra (AsmCore.pageAlignUp len))).clearStackRange
                  ra (AsmCore.pageAlignUp len)) }).writeReg64 .x0 ra).advancePC) := by
            dsimp only [sRaw, s2, AsmCore.execMmapAt]
            simp only [hpnF, agrees_rlimitAsExceeded_false h, agrees_rlimitDataExceeded_false h,
              Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
            rw [h.physMemAvail, ← hrecl_eq, hoomF]
            simp only [Bool.false_eq_true, ↓reduceIte]; rfl
          rw [hsraw]
          have hps_eq :
              psWithMemTags ps
                ((ps.fs.mem.unmapNonFrozen (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len)).mapZero
                  (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len) AsmCore.Perm.rw true)
                (ps.memTags.clearRange (ps.fs.readReg64 .x0) (AsmCore.pageAlignUp len)) =
              psWithMemTags ps
                ((ps.fs.mem.unmapNonFrozen (r0.shadowBase + off) (AsmCore.pageAlignUp len)).mapZero
                  (r0.shadowBase + off) (AsmCore.pageAlignUp len) AsmCore.Perm.rw true)
                (ps.memTags.clearRange (r0.shadowBase + off) (AsmCore.pageAlignUp len)) := by
            rw [haddr_eq, ← MmapRegion.shadowBase]
          rw [hps_eq]
          have hr0_v := h.mmapsWf.1 r0 hr0_mem
          have hstride : off.toNat + AsmCore.pageAlignUp len ≤ SHADOW_MMAP_STRIDE := by
            have := hr0_v.2.2.2; unfold MAX_MMAP_LEN SHADOW_MMAP_STRIDE at *; omega
          refine ⟨hag3, sys_guarded_vma_rel h hr0_mem hact0 hle (by simp)
            (fun a ha => by
              have hout := not_sub_lt_shadow_of_lt_userVa ha hr0_v.1 hstride
              simp only [retSyscallTag_fs_mem, psWithPhysMemAvail_fs_mem, psWithMemTags_fs_mem,
                MmapRegion.shadowBase]
              rw [fastMem_perm_mapZero_outside hout, fastMem_perm_unmapNonFrozen_outside hout])
            (fun a hout => by
              dsimp only [s2, ra, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg64,
                Arm64.CpuState.setPhysMemAvail, Arm64.CpuState.setMem] at *
              rw [mapZero_cells_outside hout, unmapNonFrozen_cells_outside hout])⟩
    · dsimp only [sRaw, AsmCore.execMmapAt]
      simp only [agrees_rlimitAsExceeded_false h, agrees_rlimitDataExceeded_false h,
        Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      split
      · exact keepsFrozen_trans (keepsFrozen_trans (keepsFrozen_unmapNonFrozen s.mem ra _)
          (keepsFrozen_mapZero _ ra _)) (keepsFrozen_setPermNonFrozen _ ra _ AsmCore.Perm.protNone)
      · split
        · exact keepsFrozen_refl s.mem
        · exact keepsFrozen_trans (keepsFrozen_unmapNonFrozen s.mem ra _) (keepsFrozen_mapZero _ ra _)
    · exact applySyscallResult_tpidrEl0 s _

private theorem regTag_isConc_iff (t : RegTag) : t.isConc = true ↔ t = .conc := by
  cases t <;> simp [RegTag.isConc]

private theorem regTag_eq_conc_of_isConc_ne_false {t : RegTag} (h : t.isConc ≠ false) :
    t = .conc :=
  (regTag_isConc_iff t).mp (Bool.eq_true_of_ne_false h)

private theorem fastExecMmapPartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    (hrun : s.status = .Running)
    (hfetch : Arm64.Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16))
    (hx8 : s.readReg64 .x8 = Arm64.SYS_MMAP)
    (hstep : fastExecMmapPartial ps = some ps') :
    s.status = .Running ∧
    (∃ s', Arm64.Step Arm64.Program.pureMem s s') ∧
    (∀ s', Arm64.Step Arm64.Program.pureMem s s' →
      ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) := by
  unfold fastExecMmapPartial at hstep
  split at hstep
  · cases hstep
  rename_i htags_f
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or] at htags_f
  obtain ⟨⟨⟨ht1, ht2⟩, ht3⟩, ht5⟩ := htags_f
  have hx1_eq : s.readReg64 .x1 = ps.fs.readReg64 .x1 := by
    have := h.readReg64_agrees .x1; rwa [regTag_eq_conc_of_isConc_ne_false ht1] at this
  have hx2_eq : s.readReg64 .x2 = ps.fs.readReg64 .x2 := by
    have := h.readReg64_agrees .x2; rwa [regTag_eq_conc_of_isConc_ne_false ht2] at this
  have hx3_eq : s.readReg64 .x3 = ps.fs.readReg64 .x3 := by
    have := h.readReg64_agrees .x3; rwa [regTag_eq_conc_of_isConc_ne_false ht3] at this
  have hx5_eq : s.readReg64 .x5 = ps.fs.readReg64 .x5 := by
    have := h.readReg64_agrees .x5; rwa [regTag_eq_conc_of_isConc_ne_false ht5] at this
  dsimp only at hstep
  split at hstep
  · cases hstep
  rename_i hmode_f
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, not_or, not_and,
    Classical.not_not] at hmode_f
  obtain ⟨⟨hprot_c, hflags_c⟩, hoff0⟩ := hmode_f
  have hprot_ok : ps.fs.readReg64 .x2 = AsmCore.MMAP_PROT_RW ∨
      ps.fs.readReg64 .x2 = AsmCore.MMAP_PROT_NONE := by
    by_cases h1 : ps.fs.readReg64 .x2 = AsmCore.MMAP_PROT_RW
    · exact Or.inl h1
    · exact Or.inr (hprot_c h1)
  have hflags_ok : ps.fs.readReg64 .x3 = AsmCore.MMAP_FLAGS_PRIVATE_ANON ∨
      ps.fs.readReg64 .x3 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK ∨
      ps.fs.readReg64 .x3 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED := by
    by_cases h1 : ps.fs.readReg64 .x3 = AsmCore.MMAP_FLAGS_PRIVATE_ANON
    · exact Or.inl h1
    · by_cases h2 : ps.fs.readReg64 .x3 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (hflags_c ⟨h1, h2⟩))
  by_cases hlen0 : ((ps.fs.readReg64 .x1).toNat == 0) = true
  · simp only [hlen0, ↓reduceIte] at hstep
    injection hstep with hps'
    subst hps'
    have hsraw : ∀ sr, Arm64.Syscall.standard s sr ↔ sr = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
      intro sr
      rw [standard_dispatch_mmap hx8]
      unfold Arm64.execMmapRel AsmCore.execMmapRel Arm64.arm64Args Arm64.arm64Abi
      dsimp only
      rw [hx1_eq, hx2_eq, hx3_eq, hx5_eq]
      have hp_f : (ps.fs.readReg64 .x2 != AsmCore.MMAP_PROT_RW && ps.fs.readReg64 .x2 != AsmCore.MMAP_PROT_NONE) = false := by
        rcases hprot_ok with h1 | h1 <;> simp [h1]
      have hf_f : (ps.fs.readReg64 .x3 != AsmCore.MMAP_FLAGS_PRIVATE_ANON &&
          ps.fs.readReg64 .x3 != AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK &&
          ps.fs.readReg64 .x3 != AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED) = false := by
        rcases hflags_ok with h1 | h1 | h1 <;> simp [h1]
      simp only [hp_f, hf_f, hoff0, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hlen0]
      rfl
    have ⟨hgs', hgm'⟩ := sys_guarded_same_retConc ps (-AsmCore.EINVAL) (m := s.mem)
    exact step_of_evalSvcRel_det_guarded hrun hfetch hsraw (retSyscallConc_agrees h (-AsmCore.EINVAL))
      (keepsFrozen_refl s.mem) rfl hgs' hgm'
  · have hlen0F := Bool.eq_false_iff.mpr hlen0
    have hlen_ne : (ps.fs.readReg64 .x1).toNat ≠ 0 := by simpa [beq_iff_eq] using hlen0
    simp only [hlen0F, Bool.false_eq_true, ↓reduceIte] at hstep
    by_cases hfix : (ps.fs.readReg64 .x3 == AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED) = true
    · simp only [hfix, ↓reduceIte] at hstep
      have hfix_eq : ps.fs.readReg64 .x3 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED := beq_iff_eq.mp hfix
      cases ht0 : ps.getGprTag .x0 with
      | unknown => rw [ht0] at hstep; cases hstep
      | bytes _ => rw [ht0] at hstep; cases hstep
      | negRelPtr _ _ => rw [ht0] at hstep; cases hstep
      | conc =>
        rw [ht0] at hstep
        have hx0_eq : s.readReg64 .x0 = ps.fs.readReg64 .x0 := by
          have := h.readReg64_agrees .x0; rwa [ht0] at this
        obtain ⟨sRaw, hrel, ⟨hag', hgs', hgm'⟩, hkf, htpidr⟩ :=
          fastExecMmapFixedStatic_sound h hx2_eq hprot_ok hx0_eq (congrArg BitVec.toNat hx1_eq)
            hlen_ne (hx3_eq.trans hfix_eq) (hx5_eq.trans hoff0) hstep
        exact step_of_evalSvcRel_det_guarded hrun hfetch
          (fun sr => (standard_dispatch_mmap hx8).trans (hrel sr)) hag' hkf htpidr hgs' hgm'
      | relPtr id off =>
        rw [ht0] at hstep
        obtain ⟨sRaw, hrel, ⟨hag', hgs', hgm'⟩, hkf, htpidr⟩ :=
          fastExecMmapFixedRelOpt_sound h hx2_eq hprot_ok ht0 (congrArg BitVec.toNat hx1_eq)
            hlen_ne (hx3_eq.trans hfix_eq) (hx5_eq.trans hoff0) hstep
        exact step_of_evalSvcRel_det_guarded hrun hfetch
          (fun sr => (standard_dispatch_mmap hx8).trans (hrel sr)) hag' hkf htpidr hgs' hgm'
    · -- Demonic non-fixed anonymous `mmap` (`execMmapRel`)!
      have hfixF := Bool.eq_false_iff.mpr hfix
      simp only [hfixF, Bool.false_eq_true, ↓reduceIte] at hstep
      let size := AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat
      split at hstep
      · cases hstep
      rename_i hfit_f
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or,
        Classical.not_not] at hfit_f
      obtain ⟨hsz_id, hgapFit⟩ := hfit_f
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsz_id
      obtain ⟨⟨hszPos, hszMax⟩, hidLt⟩ := hsz_id
      have hszAlign : size % AsmCore.PAGE_SIZE = 0 := pageAlignUp_mod _
      -- Pigeonhole non-emptiness: `∃ base0, Arm64.ValidMmapAddr s.mem base0 size`
      have hex_base : ∃ base0, Arm64.ValidMmapAddr s.mem base0 size := by
        obtain ⟨base0, hval0, _, _⟩ := exists_validMmapAddr_of_pigeonhole h.placementOk
          (fun a hlo hhi hno => perm_of_cells_none (h.gapUnmapped a hlo hhi hno))
          hszPos hszAlign hgapFit
        exact ⟨base0, hval0⟩
      -- Characterize `Arm64.Syscall.standard s sr` cleanly using `hex_base`
      have hstd_iff : ∀ sr, Arm64.Syscall.standard s sr ↔
          ∃ base, Arm64.ValidMmapAddr s.mem base size ∧
            sr = Arm64.applySyscallResult s (AsmCore.execMmapAt s.mem s.os base size (ps.fs.readReg64 .x2)) := by
        intro sr
        rw [standard_dispatch_mmap hx8]
        unfold Arm64.execMmapRel AsmCore.execMmapRel Arm64.arm64Args Arm64.arm64Abi
        dsimp only
        rw [hx1_eq, hx2_eq, hx3_eq, hx5_eq]
        have hp_f : (ps.fs.readReg64 .x2 != AsmCore.MMAP_PROT_RW && ps.fs.readReg64 .x2 != AsmCore.MMAP_PROT_NONE) = false := by
          rcases hprot_ok with h1 | h1 <;> simp [h1]
        have hf_f : (ps.fs.readReg64 .x3 != AsmCore.MMAP_FLAGS_PRIVATE_ANON &&
            ps.fs.readReg64 .x3 != AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK &&
            ps.fs.readReg64 .x3 != AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED) = false := by
          rcases hflags_ok with h1 | h1 | h1 <;> simp [h1]
        have hva_eq : (BitVec.ofNat 64 Arm64.USER_VA_LIMIT).toNat = Arm64.USER_VA_LIMIT := by decide
        simp only [hp_f, hf_f, hoff0, bne_self_eq_false, Bool.or_false, Bool.false_eq_true,
          ↓reduceIte, hlen0F, hfixF, hva_eq]
        constructor
        · rintro (hgood | ⟨hnone, _⟩)
          · exact hgood
          · exact absurd hex_base hnone
        · exact Or.inl
      -- Common helper: for any `base`, `execMmapAt` keeps frozen cells & `tpidrEl0`
      have hbase_kf : ∀ base, s.mem.KeepsFrozen
          (Arm64.applySyscallResult s (AsmCore.execMmapAt s.mem s.os base size (ps.fs.readReg64 .x2))).mem := by
        intro base
        unfold AsmCore.execMmapAt
        simp only [agrees_rlimitAsExceeded_false h, agrees_rlimitDataExceeded_false h,
          Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        split
        · exact keepsFrozen_trans (keepsFrozen_mapZero s.mem base size)
            (keepsFrozen_setPermNonFrozen _ base size AsmCore.Perm.protNone)
        · split
          · exact keepsFrozen_refl s.mem
          · exact keepsFrozen_mapZero s.mem base size
      have hbase_tpidr : ∀ base,
          (Arm64.applySyscallResult s (AsmCore.execMmapAt s.mem s.os base size (ps.fs.readReg64 .x2))).tpidrEl0 =
          s.tpidrEl0 := fun _ => applySyscallResult_tpidrEl0 s _
      -- Progress witness from `hex_base`
      obtain ⟨base0, hval0⟩ := hex_base
      let sr0 := Arm64.applySyscallResult s (AsmCore.execMmapAt s.mem s.os base0 size (ps.fs.readReg64 .x2))
      have hprog : ∃ s', Arm64.Step Arm64.Program.pureMem s s' :=
        ⟨{ sr0 with sve := s.sve }, (step_pureMem_svc_iff hrun hfetch).mpr
          ⟨sr0, s.sve, (hstd_iff sr0).mpr ⟨base0, hval0, rfl⟩, rfl,
           by rw [wrapSvcState_eq_of_keepsFrozen (hbase_kf base0) (hbase_tpidr base0)]⟩⟩
      refine ⟨hrun, hprog, ?_⟩
      intro s' hst
      obtain ⟨sr, sve', hsr, _, rfl⟩ := (step_pureMem_svc_iff hrun hfetch).mp hst
      obtain ⟨base, hval, rfl⟩ := (hstd_iff sr).mp hsr
      rw [wrapSvcState_eq_of_keepsFrozen (hbase_kf base) (hbase_tpidr base)]
      by_cases hpn : (ps.fs.readReg64 .x2 == AsmCore.MMAP_PROT_NONE) = true
      · simp only [hpn, ↓reduceIte] at hstep
        injection hstep with hps'
        subst hps'
        obtain ⟨hag1, hkf1⟩ := agrees_rel_mmap_alloc h (Or.inr rfl) hszMax hidLt hval
        simp only [beq_self_eq_true, ↓reduceIte] at hag1
        let ρ' : Nat → BitVec 64 := fun k => if k == ps.nextMmapId then base else ρ k
        have htag : (RegTag.relPtr ps.nextMmapId 0#64).agrees ρ' (shadowBaseOfId ps.nextMmapId) base :=
          ⟨by simp, by dsimp only [ρ']; simp⟩
        have hids : (RegTag.relPtr ps.nextMmapId 0#64).idsLt (ps.nextMmapId + 1) := by
          dsimp only [RegTag.idsLt]; omega
        let s1 := s.setMem ((s.mem.mapZero base size).setPermNonFrozen base size AsmCore.Perm.protNone)
        have hag1' := agrees_setVmAndClearStack hag1 (s.os.totalVm + size - 0) (s.os.dataVm - 0) base size
        have hag2 := retSyscallTag_agrees hag1' htag (by simp only [PartialMemTags.force_eq]; exact hids)
        have hres : Arm64.applySyscallResult s (AsmCore.execMmapAt s.mem s.os base size (ps.fs.readReg64 .x2)) =
            ((({ s1 with os := (s1.os.setVmAccounting (s.os.totalVm + size - 0) (s.os.dataVm - 0)).clearStackRange base size }).writeReg64 .x0 base).advancePC) := by
          unfold AsmCore.execMmapAt
          simp only [hpn, agrees_rlimitAsExceeded_false h, Bool.and_false, Bool.false_eq_true,
            beq_self_eq_true, ↓reduceIte]
          rfl
        rw [hres]
        obtain ⟨_, _, _, _, hbaseHi, hcm⟩ := hval
        exact ⟨ρ', hag2.setSve sve', hkf1, sys_guarded_vma_fresh_map h (by simp [PartialMemTags.force_eq])
          (fun a _ hm => by
            simp only [retSyscallTag_fs_mem, PartialMemTags.force_eq, Arm64FastState.withMem]
            rw [fastMem_perm_mapZero_of_mapped hm]; exact hm)
          (fun a hm => by
            have hout := not_sub_lt_of_canMap_and_mapped hbaseHi hcm hm
            dsimp only [s1, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg64, Arm64.CpuState.setMem]
            rw [setPermNonFrozen_cells_outside hout, mapZero_cells_outside hout])⟩
      · have hpnF := Bool.eq_false_iff.mpr hpn
        simp only [hpnF, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hoom : (!decide (AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat ≤ ps.fs.physMemAvail)) = true
        · simp only [hoom, ↓reduceIte] at hstep
          injection hstep with hps'
          subst hps'
          have hres : Arm64.applySyscallResult s (AsmCore.execMmapAt s.mem s.os base size (ps.fs.readReg64 .x2)) =
              s.setStatus .OutOfMemory := by
            unfold AsmCore.execMmapAt
            simp only [hpnF, agrees_rlimitAsExceeded_false h, agrees_rlimitDataExceeded_false h,
              Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
              h.physMemAvail, size, hoom]
            rfl
          rw [hres]
          exact ⟨ρ, (Arm64PartialFastState.setStatus_agrees h .OutOfMemory).setSve sve', keepsFrozen_refl s.mem,
            sys_guarded_same_setStatus ps .OutOfMemory⟩
        · have hoomF := Bool.eq_false_iff.mpr hoom
          simp only [hoomF, Bool.false_eq_true, ↓reduceIte] at hstep
          injection hstep with hps'
          subst hps'
          obtain ⟨hag1, hkf1⟩ := agrees_rel_mmap_alloc h (Or.inl rfl) hszMax hidLt hval
          simp only [show (AsmCore.Perm.rw == AsmCore.Perm.protNone) = false by decide,
            Bool.false_eq_true, ↓reduceIte] at hag1
          have hag2 := psWithPhysMemAvail_agrees hag1 (ps.fs.physMemAvail - size)
          let s2 := (s.setMem (s.mem.mapZero base size)).setPhysMemAvail (ps.fs.physMemAvail - size)
          have hag2' := agrees_setVmAndClearStack hag2 (s.os.totalVm + size - 0) (s.os.dataVm + size - 0) base size
          let ρ' : Nat → BitVec 64 := fun k => if k == ps.nextMmapId then base else ρ k
          have htag : (RegTag.relPtr ps.nextMmapId 0#64).agrees ρ' (shadowBaseOfId ps.nextMmapId) base :=
            ⟨by simp, by dsimp only [ρ']; simp⟩
          have hids : (RegTag.relPtr ps.nextMmapId 0#64).idsLt (ps.nextMmapId + 1) := by
            dsimp only [RegTag.idsLt]; omega
          have hag3 := retSyscallTag_agrees hag2' htag
            (by simp only [psWithPhysMemAvail, PartialMemTags.force_eq]; exact hids)
          have hres : Arm64.applySyscallResult s (AsmCore.execMmapAt s.mem s.os base size (ps.fs.readReg64 .x2)) =
              ((({ s2 with os := (s2.os.setVmAccounting (s.os.totalVm + size - 0) (s.os.dataVm + size - 0)).clearStackRange base size }).writeReg64 .x0 base).advancePC) := by
            unfold AsmCore.execMmapAt
            simp only [hpnF, agrees_rlimitAsExceeded_false h, agrees_rlimitDataExceeded_false h,
              Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
              h.physMemAvail, size, hoomF]
            rfl
          rw [hres]
          exact ⟨ρ', Arm64PartialFastState.Agrees.setSve (by simpa only [psWithPhysMemAvail,
            PartialMemTags.force_eq, Arm64FastState.withPhysMemAvail, forceNat_eq] using hag3) sve',
            hkf1,
            sys_guarded_vma_fresh_map h (by simp [PartialMemTags.force_eq])
              (fun a _ hm => by
                simp only [retSyscallTag_fs_mem, PartialMemTags.force_eq,
                  Arm64FastState.withPhysMemAvail, Arm64FastState.withMem, forceNat_eq]
                rw [fastMem_perm_mapZero_of_mapped hm]; exact hm)
              (fun a hm => mapZero_cells_of_mapped hm)⟩

private theorem fastExecMunmapPartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    (hstep : fastExecMunmapPartial ps = some ps') :
    ps'.Agrees ρ (Arm64.execMunmap s) ∧
      s.mem.KeepsFrozen (Arm64.execMunmap s).mem ∧
      (Arm64.execMunmap s).tpidrEl0 = s.tpidrEl0 ∧
      ps'.guardedStatic = ps.guardedStatic ∧
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem (Arm64.execMunmap s).mem) := by
  unfold fastExecMunmapPartial at hstep
  split at hstep
  · rename_i ht1
    have hx1_eq : s.readReg64 .x1 = ps.fs.readReg64 .x1 := by
      have := h.readReg64_agrees .x1; rwa [(regTag_isConc_iff _).mp ht1] at this
    cases ht0 : ps.getGprTag .x0 with
    | unknown => rw [ht0] at hstep; cases hstep
    | bytes _ => rw [ht0] at hstep; cases hstep
    | negRelPtr _ _ => rw [ht0] at hstep; cases hstep
    | conc =>
      rw [ht0] at hstep
      dsimp only [fastExecMunmapTag] at hstep
      have hx0_eq : s.readReg64 .x0 = ps.fs.readReg64 .x0 := by
        have := h.readReg64_agrees .x0; rwa [ht0] at this
      by_cases hinv : ((Arm64.untaggedAddr (ps.fs.readReg64 .x0)).toNat % AsmCore.PAGE_SIZE != 0 ||
          (ps.fs.readReg64 .x1).toNat == 0 ||
          !decide ((Arm64.untaggedAddr (ps.fs.readReg64 .x0)).toNat +
            AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat ≤ Arm64.USER_VA_LIMIT)) = true
      · simp only [hinv, ↓reduceIte] at hstep
        injection hstep with hps'; subst hps'
        have hexec : Arm64.execMunmap s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
          unfold Arm64.execMunmap AsmCore.execMunmap Arm64.arm64Args Arm64.arm64Abi
          dsimp only; rw [hx0_eq, hx1_eq]
          have hva_eq : (BitVec.ofNat 64 Arm64.USER_VA_LIMIT).toNat = Arm64.USER_VA_LIMIT := by decide
          simp only [hva_eq, hinv, ↓reduceIte]; rfl
        rw [hexec]
        exact ⟨retSyscallConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
          sys_guarded_same_retConc ps (-AsmCore.EINVAL)⟩
      · have hinvF := Bool.eq_false_iff.mpr hinv
        simp only [hinvF, Bool.false_eq_true, ↓reduceIte] at hstep
        let addr := Arm64.untaggedAddr (ps.fs.readReg64 .x0)
        let size := AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat
        have hlim : addr.toNat + size ≤ Arm64.USER_VA_LIMIT := by
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hinvF
          exact hinvF.2
        split at hstep
        · cases hstep
        rename_i hsafe_f
        have hsafe : noActiveMmaps ps.mmaps = true ∨ ps.fs.mem.fastAllMapped addr size = true := by
          simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hsafe_f
          cases h1 : noActiveMmaps ps.mmaps
          · cases h2 : ps.fs.mem.fastAllMapped addr size
            · exact absurd ⟨h1, h2⟩ hsafe_f
            · exact Or.inr rfl
          · exact Or.inl rfl
        split at hstep
        · cases hstep
        rename_i hnfrz_f
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hnfrz_f
        have hnfrz : ps.fs.mem.fastAllNonFrozen addr size = true :=
          Bool.eq_true_of_ne_false hnfrz_f.1
        have hno_g : overlapsGuarded ps.guardedStatic addr size = false :=
          Bool.eq_false_iff.mpr hnfrz_f.2
        injection hstep with hps'; subst hps'
        have hfq := static_range_fastQueries_eq h hlim hsafe
        have hnf_s : s.mem.allPerm (fun p => !p.frozen) addr size = true := by rw [← hfq.2.1]; exact hnfrz
        have hrecl_eq : ps.fs.mem.fastCountRw addr size = s.mem.countRw addr size := hfq.2.2.2.2.2.1
        obtain ⟨hag1, hkf1⟩ := agrees_static_vma_unmap h hlim hsafe hnfrz
        have hag2 := psWithPhysMemAvail_agrees hag1 (ps.fs.physMemAvail + ps.fs.mem.fastCountRw addr size)
        let s2 := (s.setMem (s.mem.unmapNonFrozen addr size)).setPhysMemAvail
          (ps.fs.physMemAvail + ps.fs.mem.fastCountRw addr size)
        have hag2' := agrees_setVmAndClearStack hag2
          (s.os.totalVm - s.mem.countPerm (·.mapped) addr size)
          (s.os.dataVm - s.mem.countDataRw s.os.isStackByte addr size) addr size
        have hag3 := retSyscallConc_agrees hag2' 0#64
        have hexec : Arm64.execMunmap s =
            ((({ s2 with os := ((s2.os.setVmAccounting
                (s.os.totalVm - s.mem.countPerm (·.mapped) addr size)
                (s.os.dataVm - s.mem.countDataRw s.os.isStackByte addr size)).clearStackRange addr size) }).writeReg64
              .x0 0#64).advancePC) := by
          unfold Arm64.execMunmap AsmCore.execMunmap Arm64.arm64Args Arm64.arm64Abi
          dsimp only [s2]; rw [hx0_eq, hx1_eq]
          dsimp only [addr, size] at hnf_s hrecl_eq ⊢
          have hva_eq : (BitVec.ofNat 64 Arm64.USER_VA_LIMIT).toNat = Arm64.USER_VA_LIMIT := by decide
          simp only [hva_eq, hinvF, Bool.false_eq_true, ↓reduceIte, hnf_s, Bool.not_true,
            h.physMemAvail, hrecl_eq]
          rfl
        rw [hexec]
        exact ⟨hag3, hkf1, rfl,
          sys_guarded_vma_static (by simp) hlim hno_g
            (fun a hout => by
              simp only [retSyscallConc_fs_mem, psWithPhysMemAvail_fs_mem, psWithMemTags_fs_mem]
              exact fastMem_perm_unmapNonFrozen_outside hout)
            (fun a hout => unmapNonFrozen_cells_outside hout)⟩
    | relPtr id off =>
      rw [ht0] at hstep
      dsimp only [fastExecMunmapTag] at hstep
      cases hlu : lookupMmapRegion ps.mmaps id with
      | none => rw [hlu] at hstep; cases hstep
      | some r0 =>
        rw [hlu] at hstep
        dsimp only [fastExecMunmapRelOpt] at hstep
        split at hstep
        · cases hstep
        rename_i hact_chk
        simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, not_or, Classical.not_not] at hact_chk
        have hact0 : r0.active = true := Bool.eq_true_of_ne_false hact_chk.1
        obtain ⟨hr0_mem, hr0_id⟩ := lookupMmapRegion_mem hlu
        subst hr0_id
        have hr0_b := h.placementOk.2.2.2.2.1 r0 hr0_mem hact0
        have hx0_real : s.readReg64 .x0 = ρ r0.id + off := by
          have := h.readReg64_agrees .x0; rw [ht0] at this; exact this.2
        by_cases hinv : (off.toNat % AsmCore.PAGE_SIZE != 0 || (ps.fs.readReg64 .x1).toNat == 0) = true
        · simp only [hinv, ↓reduceIte] at hstep
          split at hstep
          · rename_i hoff_le
            injection hstep with hps'; subst hps'
            have hra_toNat : (ρ r0.id + off).toNat = (ρ r0.id).toNat + off.toNat := by
              unfold Arm64.USER_VA_LIMIT at hr0_b
              rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
            have hunt : Arm64.untaggedAddr (ρ r0.id + off) = ρ r0.id + off :=
              untaggedAddr_of_le_userVa (by omega)
            have hinv_s : ((ρ r0.id + off).toNat % AsmCore.PAGE_SIZE != 0 ||
                (ps.fs.readReg64 .x1).toNat == 0 ||
                !decide ((ρ r0.id + off).toNat + AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat ≤ Arm64.USER_VA_LIMIT)) = true := by
              simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hinv ⊢
              rcases hinv with hmod | hlen0
              · left; left; rw [hra_toNat, Nat.add_mod, hr0_b.2.2.2.1, Nat.zero_add,
                  Nat.mod_mod]; exact hmod
              · left; right; exact hlen0
            have hexec : Arm64.execMunmap s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
              unfold Arm64.execMunmap AsmCore.execMunmap Arm64.arm64Args Arm64.arm64Abi
              dsimp only; rw [hx0_real, hx1_eq, hunt]
              have hva_eq : (BitVec.ofNat 64 Arm64.USER_VA_LIMIT).toNat = Arm64.USER_VA_LIMIT := by decide
              simp only [hva_eq, hinv_s, ↓reduceIte]; rfl
            rw [hexec]
            exact ⟨retSyscallConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
              sys_guarded_same_retConc ps (-AsmCore.EINVAL)⟩
          · cases hstep
        · have hinvF := Bool.eq_false_iff.mpr hinv
          simp only [hinvF, Bool.false_eq_true, ↓reduceIte] at hstep
          split at hstep
          · cases hstep
          rename_i hfull
          simp only [Bool.or_eq_true, bne_iff_ne, not_or, Classical.not_not] at hfull
          obtain ⟨hoff0, hsz_eq⟩ := hfull
          subst hoff0
          split at hstep
          · cases hstep
          rename_i hnfrz_f
          have hnfrz : ps.fs.mem.fastAllNonFrozen r0.shadowBase r0.len = true := by
            cases hb : ps.fs.mem.fastAllNonFrozen r0.shadowBase r0.len
            · simp [hb] at hnfrz_f
            · rfl
          injection hstep with hps'; subst hps'
          have hlen_ne : ((ps.fs.readReg64 .x1).toNat == 0) = false := by
            simp only [Bool.or_eq_false_iff] at hinvF; exact hinvF.2
          have hunt : Arm64.untaggedAddr (ρ r0.id + 0#64) = ρ r0.id := by
            rw [BitVec.add_zero]
            exact untaggedAddr_of_le_userVa (by omega)
          have hfq := rel_subrange_fastQueries_eq h hr0_mem hact0 (off := 0#64) (len := r0.len) (by simp)
          simp only [BitVec.add_zero] at hfq
          have hnf_s : s.mem.allPerm (fun p => !p.frozen) (ρ r0.id) r0.len = true := by
            rw [← hfq.1]; exact hnfrz
          have hrecl_eq : ps.fs.mem.fastCountRw r0.shadowBase r0.len = s.mem.countRw (ρ r0.id) r0.len :=
            hfq.2.2.2.1
          obtain ⟨hag1, hkf1⟩ := agrees_rel_munmap_full h hlu hact0 hnfrz
          have hag2 := psWithPhysMemAvail_agrees hag1 (ps.fs.physMemAvail + ps.fs.mem.fastCountRw r0.shadowBase r0.len)
          let s2 := (s.setMem (s.mem.unmapNonFrozen (ρ r0.id) r0.len)).setPhysMemAvail
            (ps.fs.physMemAvail + ps.fs.mem.fastCountRw r0.shadowBase r0.len)
          have hag2' := agrees_setVmAndClearStack hag2
            (s.os.totalVm - s.mem.countPerm (·.mapped) (ρ r0.id) r0.len)
            (s.os.dataVm - s.mem.countDataRw s.os.isStackByte (ρ r0.id) r0.len) (ρ r0.id) r0.len
          have hag3 := retSyscallConc_agrees hag2' 0#64
          have hexec : Arm64.execMunmap s =
              ((({ s2 with os := ((s2.os.setVmAccounting
                  (s.os.totalVm - s.mem.countPerm (·.mapped) (ρ r0.id) r0.len)
                  (s.os.dataVm - s.mem.countDataRw s.os.isStackByte (ρ r0.id) r0.len)).clearStackRange
                  (ρ r0.id) r0.len) }).writeReg64 .x0 0#64).advancePC) := by
            unfold Arm64.execMunmap AsmCore.execMunmap Arm64.arm64Args Arm64.arm64Abi
            dsimp only [s2]; rw [hx0_real, hx1_eq, hunt, hsz_eq]
            have hva_eq : (BitVec.ofNat 64 Arm64.USER_VA_LIMIT).toNat = Arm64.USER_VA_LIMIT := by decide
            have hok : ((ρ r0.id).toNat % AsmCore.PAGE_SIZE != 0 ||
                (ps.fs.readReg64 .x1).toNat == 0 ||
                !decide ((ρ r0.id).toNat + r0.len ≤ Arm64.USER_VA_LIMIT)) = false := by
              simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false', decide_eq_true_eq]
              exact ⟨⟨hr0_b.2.2.2.1, hlen_ne⟩, hr0_b.2.2.2.2.2⟩
            simp only [hva_eq, hok, Bool.false_eq_true, ↓reduceIte, hnf_s, Bool.not_true,
              h.physMemAvail, hrecl_eq]
            rfl
          rw [hexec]
          have hr0_v := h.mmapsWf.1 r0 hr0_mem
          have hstride : (0#64 : BitVec 64).toNat + r0.len ≤ SHADOW_MMAP_STRIDE := by
            have := hr0_v.2.2.2; unfold MAX_MMAP_LEN SHADOW_MMAP_STRIDE at *; simp; omega
          refine ⟨?_, hkf1, rfl, sys_guarded_vma_rel h hr0_mem hact0 (off := 0#64) (size := r0.len)
            (by simp) (by simp [PartialMemTags.force_eq])
            (fun a ha => by
              have hout := not_sub_lt_shadow_of_lt_userVa ha hr0_v.1 hstride
              rw [BitVec.add_zero] at hout
              simp only [retSyscallConc_fs_mem, PartialMemTags.force_eq,
                Arm64FastState.withPhysMemAvail, Arm64FastState.withMem, forceNat_eq,
                MmapRegion.shadowBase]
              exact fastMem_perm_unmapNonFrozen_outside hout)
            (fun a hout => by
              rw [BitVec.add_zero] at hout
              exact unmapNonFrozen_cells_outside hout)⟩
          simpa only [psWithPhysMemAvail, PartialMemTags.force_eq, Arm64FastState.withPhysMemAvail,
            forceNat_eq] using hag3
  · cases hstep

private theorem fastExecBrkPartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    (hstep : fastExecBrkPartial ps = some ps') :
    ps'.Agrees ρ (Arm64.execBrk s) ∧
      s.mem.KeepsFrozen (Arm64.execBrk s).mem ∧
      (Arm64.execBrk s).tpidrEl0 = s.tpidrEl0 ∧
      ps'.guardedStatic = ps.guardedStatic ∧
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem (Arm64.execBrk s).mem) := by
  unfold fastExecBrkPartial at hstep
  split at hstep
  · cases hstep
  rename_i ht0_f
  have ht0 : ps.getGprTag .x0 = .conc := by
    simp only [Bool.not_eq_true'] at ht0_f
    exact regTag_eq_conc_of_isConc_ne_false ht0_f
  have hx0_eq : s.readReg64 .x0 = ps.fs.readReg64 .x0 := by
    have := h.readReg64_agrees .x0; rwa [ht0] at this
  dsimp only at hstep
  by_cases hq : (ps.fs.readReg64 .x0 == 0#64 || (ps.fs.readReg64 .x0).ult ps.fs.brkStart) = true
  · simp only [hq, ↓reduceIte] at hstep
    injection hstep with hps'; subst hps'
    have hexec : Arm64.execBrk s = (s.writeReg64 .x0 ps.fs.brk).advancePC := by
      unfold Arm64.execBrk AsmCore.execBrk Arm64.arm64Args Arm64.arm64Abi
      dsimp only; rw [hx0_eq, h.brkStart, h.brk, hq]; rfl
    rw [hexec]
    exact ⟨retSyscallConc_agrees h ps.fs.brk, keepsFrozen_refl s.mem, rfl,
      sys_guarded_same_retConc ps ps.fs.brk⟩
  · have hqF := Bool.eq_false_iff.mpr hq
    simp only [hqF, Bool.false_eq_true, ↓reduceIte] at hstep
    have hge_start : ps.fs.brkStart.toNat ≤ (ps.fs.readReg64 .x0).toNat := by
      simp only [Bool.or_eq_false_iff, BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hqF
      exact hqF.2
    by_cases hsame : (AsmCore.pageAlignUp (ps.fs.readReg64 .x0).toNat == AsmCore.pageAlignUp ps.fs.brk.toNat) = true
    · simp only [hsame, ↓reduceIte] at hstep
      have hexec : Arm64.execBrk s =
          ((s.setBrk (ps.fs.readReg64 .x0)).writeReg64 .x0 (ps.fs.readReg64 .x0)).advancePC := by
        unfold Arm64.execBrk AsmCore.execBrk Arm64.arm64Args Arm64.arm64Abi
        dsimp only; rw [hx0_eq, h.brkStart, h.brk, hqF]
        simp only [agrees_checkBrkDataRlimit_false h, Bool.false_eq_true, ↓reduceIte, hsame]; rfl
      rw [hexec]
      by_cases hle : (ps.fs.readReg64 .x0).toNat ≤ ps.staticLoEnd
      · simp only [hle, ↓reduceIte] at hstep
        injection hstep with hps'; subst hps'
        exact ⟨retSyscallConc_agrees (psWithBrk_agrees h (ps.fs.readReg64 .x0) ⟨hge_start, hle⟩)
            (ps.fs.readReg64 .x0), keepsFrozen_refl s.mem, rfl,
          sys_guarded_same (by simp) (by simp)⟩
      · simp only [hle, ↓reduceIte] at hstep
        split at hstep
        · rename_i hno_hi
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hno_hi
          injection hstep with hps'; subst hps'
          have hp := h.placementOk
          have hp1 := hp.1
          have hp2 := hp.2.1
          have hle_hi := hno_hi.2
          let psBrk : Arm64PartialFastState :=
            { ps with
              fs := ps.fs.withBrk (ps.fs.readReg64 .x0)
              staticLoEnd := max ps.staticLoEnd (ps.fs.readReg64 .x0).toNat }
          have hag1 : psBrk.Agrees ρ (s.setBrk (ps.fs.readReg64 .x0)) := by
            simp only [psBrk, Arm64FastState.withBrk, forceBv64_eq]
            exact
              { h with
                brk := rfl
                placementOk := ⟨by dsimp only; omega, by dsimp only; omega, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
                gapUnmapped := fun a hlo hhi hno => by
                  dsimp only at hlo hhi; exact h.gapUnmapped a (by omega) hhi hno
                shadowGapUnmapped := fun a hlo hhi => by
                  dsimp only at hlo hhi; exact h.shadowGapUnmapped a (by omega) hhi
                brkBounds := ⟨hge_start, Nat.le_max_right _ _⟩ }
          exact ⟨retSyscallConc_agrees hag1 (ps.fs.readReg64 .x0), keepsFrozen_refl s.mem, rfl,
            sys_guarded_same (by simp)
              (by simp [Arm64FastState.withBrk, forceBv64_eq])⟩
        · cases hstep
    · have hsameF := Bool.eq_false_iff.mpr hsame
      simp only [hsameF, Bool.false_eq_true, ↓reduceIte] at hstep
      let addr := ps.fs.readReg64 .x0
      let oldPage := AsmCore.pageAlignUp ps.fs.brk.toNat
      let newPage := AsmCore.pageAlignUp (ps.fs.readReg64 .x0).toNat
      by_cases hshr : AsmCore.pageAlignUp (ps.fs.readReg64 .x0).toNat < AsmCore.pageAlignUp ps.fs.brk.toNat
      · simp only [hshr, ↓reduceIte] at hstep
        let shrinkBase := BitVec.ofNat 64 newPage
        let shrinkBytes := oldPage - newPage
        have hold_le_lim : oldPage ≤ Arm64.USER_VA_LIMIT := by
          have h1 := h.brkBounds.2; have h2 := h.placementOk.2.1; have h3 := h.placementOk.2.2.1
          have hmod_lim : Arm64.USER_VA_LIMIT % AsmCore.PAGE_SIZE = 0 := by decide
          exact pageAlignUp_le_of_le_mul (by omega) hmod_lim
        have hsb_toNat : shrinkBase.toNat = newPage := by
          dsimp only [shrinkBase]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Arm64.USER_VA_LIMIT at hold_le_lim; omega)]
        have hlim : shrinkBase.toNat + shrinkBytes ≤ Arm64.USER_VA_LIMIT := by omega
        split at hstep
        · cases hstep
        rename_i hsafe_f
        have hsafe : noActiveMmaps ps.mmaps = true ∨ ps.fs.mem.fastAllMapped shrinkBase shrinkBytes = true := by
          simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hsafe_f
          cases h1 : noActiveMmaps ps.mmaps
          · cases h2 : ps.fs.mem.fastAllMapped shrinkBase shrinkBytes
            · exact absurd ⟨h1, h2⟩ hsafe_f
            · exact Or.inr rfl
          · exact Or.inl rfl
        have hfq := static_range_fastQueries_eq h hlim hsafe
        by_cases hcm : ps.fs.mem.fastCanMap (BitVec.ofNat 64 (AsmCore.pageAlignUp (ps.fs.readReg64 .x0).toNat))
            (AsmCore.pageAlignUp ps.fs.brk.toNat - AsmCore.pageAlignUp (ps.fs.readReg64 .x0).toNat) = true
        · simp only [hcm, ↓reduceIte] at hstep
          injection hstep with hps'; subst hps'
          have hcm_s : s.mem.canMap shrinkBase shrinkBytes = true := by rw [← hfq.2.2.2.2.1]; exact hcm
          have hexec : Arm64.execBrk s = (s.writeReg64 .x0 ps.fs.brk).advancePC := by
            unfold Arm64.execBrk AsmCore.execBrk Arm64.arm64Args Arm64.arm64Abi
            dsimp only; rw [hx0_eq, h.brkStart, h.brk, hqF]
            dsimp only [shrinkBase, shrinkBytes, oldPage, newPage] at hcm_s
            simp only [agrees_checkBrkDataRlimit_false h, Bool.false_eq_true, ↓reduceIte, hsameF, hshr, hcm_s]; rfl
          rw [hexec]
          exact ⟨retSyscallConc_agrees h ps.fs.brk, keepsFrozen_refl s.mem, rfl,
            sys_guarded_same_retConc ps ps.fs.brk⟩
        · have hcmF := Bool.eq_false_iff.mpr hcm
          have hcm_s : s.mem.canMap shrinkBase shrinkBytes = false := by rw [← hfq.2.2.2.2.1]; exact hcmF
          simp only [hcmF, Bool.false_eq_true, ↓reduceIte] at hstep
          split at hstep
          · cases hstep
          rename_i hnfrz_f
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hnfrz_f
          have hnfrz : ps.fs.mem.fastAllNonFrozen shrinkBase shrinkBytes = true :=
            Bool.eq_true_of_ne_false hnfrz_f.1
          have hno_g : overlapsGuarded ps.guardedStatic shrinkBase shrinkBytes = false :=
            Bool.eq_false_iff.mpr hnfrz_f.2
          injection hstep with hps'; subst hps'
          have hnf_s : s.mem.allPerm (fun p => !p.frozen) shrinkBase shrinkBytes = true := by
            rw [← hfq.2.1]; exact hnfrz
          have hrecl_eq : ps.fs.mem.fastCountRw shrinkBase shrinkBytes = s.mem.countRw shrinkBase shrinkBytes :=
            hfq.2.2.2.2.2.1
          have haddr_le_lo : addr.toNat ≤ ps.staticLoEnd := by
            have h2 := h.brkBounds.2
            have h3 : addr.toNat < ps.fs.brk.toNat := by
              by_cases hlt : addr.toNat < ps.fs.brk.toNat
              · exact hlt
              · exfalso
                have hge : ps.fs.brk.toNat ≤ addr.toNat := Nat.le_of_not_lt hlt
                have hmono : oldPage ≤ newPage := by
                  dsimp only [oldPage, newPage, addr, AsmCore.pageAlignUp, AsmCore.PAGE_SIZE] at hge ⊢
                  omega
                omega
            omega
          obtain ⟨hag1, hkf1⟩ := agrees_static_vma_unmap h hlim hsafe hnfrz
          have hag2 := psWithBrk_agrees hag1 addr
            ⟨by simpa only [psWithMemTags, PartialMemTags.force_eq, Arm64FastState.withMem] using hge_start,
             by simpa only [psWithMemTags, PartialMemTags.force_eq] using haddr_le_lo⟩
          have hag3 := psWithPhysMemAvail_agrees hag2
            (ps.fs.physMemAvail + ps.fs.mem.fastCountRw shrinkBase shrinkBytes)
          let s3 := ((s.setMem (s.mem.unmapNonFrozen shrinkBase shrinkBytes)).setBrk addr).setPhysMemAvail
            (ps.fs.physMemAvail + ps.fs.mem.fastCountRw shrinkBase shrinkBytes)
          have hag3' := agrees_setVmAndClearStack hag3
            (s.os.totalVm - s.mem.countPerm (·.mapped) shrinkBase shrinkBytes)
            (s.os.dataVm - s.mem.countDataRw s.os.isStackByte shrinkBase shrinkBytes) shrinkBase shrinkBytes
          have hag4 := retSyscallConc_agrees hag3' addr
          have hexec : Arm64.execBrk s =
              ((({ s3 with os := ((s3.os.setVmAccounting
                  (s.os.totalVm - s.mem.countPerm (·.mapped) shrinkBase shrinkBytes)
                  (s.os.dataVm - s.mem.countDataRw s.os.isStackByte shrinkBase shrinkBytes)).clearStackRange
                  shrinkBase shrinkBytes) }).writeReg64 .x0 addr).advancePC) := by
            unfold Arm64.execBrk AsmCore.execBrk Arm64.arm64Args Arm64.arm64Abi
            dsimp only [s3]; rw [hx0_eq, h.brkStart, h.brk, hqF]
            dsimp only [shrinkBase, shrinkBytes, oldPage, newPage, addr] at hcm_s hnf_s hrecl_eq ⊢
            simp only [agrees_checkBrkDataRlimit_false h, Bool.false_eq_true, ↓reduceIte, hsameF,
              hshr, hcm_s, hnf_s, Bool.not_true, h.physMemAvail, hrecl_eq]
            rfl
          rw [hexec]
          exact ⟨hag4, hkf1, rfl,
            sys_guarded_vma_static (by simp) hlim hno_g
              (fun a hout => by
                simp only [retSyscallConc_fs_mem, psWithPhysMemAvail_fs_mem, psWithBrk_fs_mem,
                  psWithMemTags_fs_mem]
                exact fastMem_perm_unmapNonFrozen_outside hout)
              (fun a hout => unmapNonFrozen_cells_outside hout)⟩
      · -- `brk` grow (`oldPage < newPage`)
        simp only [hshr, ↓reduceIte] at hstep
        let growBytes := newPage - oldPage
        have hold_lt_new : oldPage < newPage := by
          have hne : newPage ≠ oldPage := by simpa [beq_iff_eq] using hsame
          omega
        by_cases hguard : (!decide (AsmCore.pageAlignUp (ps.fs.readReg64 .x0).toNat +
            AsmCore.BRK_GUARD_GAP ≤ Arm64.USER_VA_LIMIT)) = true
        · simp only [hguard, ↓reduceIte] at hstep
          injection hstep with hps'; subst hps'
          have hexec : Arm64.execBrk s = (s.writeReg64 .x0 ps.fs.brk).advancePC := by
            unfold Arm64.execBrk AsmCore.execBrk Arm64.arm64Args Arm64.arm64Abi
            dsimp only; rw [hx0_eq, h.brkStart, h.brk, hqF]
            have hva_eq : (BitVec.ofNat 64 Arm64.USER_VA_LIMIT).toNat = Arm64.USER_VA_LIMIT := by decide
            simp only [agrees_checkBrkDataRlimit_false h, Bool.false_eq_true, ↓reduceIte, hsameF,
              hshr, hva_eq, hguard, Bool.true_or]; rfl
          rw [hexec]
          exact ⟨retSyscallConc_agrees h ps.fs.brk, keepsFrozen_refl s.mem, rfl,
            sys_guarded_same_retConc ps ps.fs.brk⟩
        · have hguardF := Bool.eq_false_iff.mpr hguard
          have hguard_le : newPage + AsmCore.BRK_GUARD_GAP ≤ Arm64.USER_VA_LIMIT := by
            simpa using hguardF
          simp only [hguardF, Bool.false_eq_true, ↓reduceIte] at hstep
          split at hstep
          · cases hstep
          rename_i hno_f
          have hno : noActiveMmaps ps.mmaps = true := by
            cases hb : noActiveMmaps ps.mmaps
            · rw [hb] at hno_f; simp at hno_f
            · rfl
          let growBase := BitVec.ofNat 64 oldPage
          have hgb_toNat : growBase.toNat = oldPage := by
            dsimp only [growBase]
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Arm64.USER_VA_LIMIT at hguard_le; omega)]
          have hlim_guard : growBase.toNat + (growBytes + AsmCore.BRK_GUARD_GAP) ≤ Arm64.USER_VA_LIMIT := by omega
          have hfq_g := static_range_fastQueries_eq h hlim_guard (Or.inl hno)
          by_cases hcm_f : (!ps.fs.mem.fastCanMap (BitVec.ofNat 64 (AsmCore.pageAlignUp ps.fs.brk.toNat))
              (AsmCore.pageAlignUp (ps.fs.readReg64 .x0).toNat - AsmCore.pageAlignUp ps.fs.brk.toNat +
                AsmCore.BRK_GUARD_GAP)) = true
          · simp only [hcm_f, ↓reduceIte] at hstep
            injection hstep with hps'; subst hps'
            have hcm_s : (!s.mem.canMap growBase (growBytes + AsmCore.BRK_GUARD_GAP)) = true := by
              rw [← hfq_g.2.2.2.2.1]; exact hcm_f
            have hexec : Arm64.execBrk s = (s.writeReg64 .x0 ps.fs.brk).advancePC := by
              unfold Arm64.execBrk AsmCore.execBrk Arm64.arm64Args Arm64.arm64Abi
              dsimp only; rw [hx0_eq, h.brkStart, h.brk, hqF]
              dsimp only [growBase, growBytes, oldPage, newPage] at hcm_s
              have hva_eq : (BitVec.ofNat 64 Arm64.USER_VA_LIMIT).toNat = Arm64.USER_VA_LIMIT := by decide
              simp only [agrees_checkBrkDataRlimit_false h, Bool.false_eq_true, ↓reduceIte, hsameF,
                hshr, hva_eq, hguardF, Bool.false_or, hcm_s]; rfl
            rw [hexec]
            exact ⟨retSyscallConc_agrees h ps.fs.brk, keepsFrozen_refl s.mem, rfl,
              sys_guarded_same_retConc ps ps.fs.brk⟩
          · have hcmT : ps.fs.mem.fastCanMap growBase (growBytes + AsmCore.BRK_GUARD_GAP) = true := by
              cases hb : ps.fs.mem.fastCanMap growBase (growBytes + AsmCore.BRK_GUARD_GAP)
              · rw [hb] at hcm_f; simp at hcm_f
              · rfl
            have hcm_s : s.mem.canMap growBase (growBytes + AsmCore.BRK_GUARD_GAP) = true := by
              rw [← hfq_g.2.2.2.2.1]; exact hcmT
            have hcm_fF := Bool.eq_false_iff.mpr hcm_f
            simp only [hcm_fF, Bool.false_eq_true, ↓reduceIte] at hstep
            by_cases hoom : (!decide (AsmCore.pageAlignUp (ps.fs.readReg64 .x0).toNat -
                AsmCore.pageAlignUp ps.fs.brk.toNat ≤ ps.fs.physMemAvail)) = true
            · simp only [hoom, ↓reduceIte] at hstep
              injection hstep with hps'; subst hps'
              have hexec : Arm64.execBrk s = s.setStatus .OutOfMemory := by
                unfold Arm64.execBrk AsmCore.execBrk Arm64.arm64Args Arm64.arm64Abi
                dsimp only; rw [hx0_eq, h.brkStart, h.brk, hqF]
                dsimp only [growBase, growBytes, oldPage, newPage] at hcm_s
                have hva_eq : (BitVec.ofNat 64 Arm64.USER_VA_LIMIT).toNat = Arm64.USER_VA_LIMIT := by decide
                simp only [agrees_checkBrkDataRlimit_false h, agrees_rlimitAsExceeded_false h,
                  agrees_rlimitDataExceeded_false h, Bool.false_eq_true, ↓reduceIte, hsameF, hshr,
                  hva_eq, hguardF, Bool.false_or, hcm_s, Bool.not_true, h.physMemAvail, hoom]; rfl
              rw [hexec]
              exact ⟨Arm64PartialFastState.setStatus_agrees h .OutOfMemory, keepsFrozen_refl s.mem, rfl,
                sys_guarded_same_setStatus ps .OutOfMemory⟩
            · have hoomF := Bool.eq_false_iff.mpr hoom
              simp only [hoomF, Bool.false_eq_true, ↓reduceIte] at hstep
              split at hstep
              · cases hstep
              rename_i hhi_f
              have hnew_le_hi : newPage ≤ ps.staticHiStart := by simpa using hhi_f
              injection hstep with hps'; subst hps'
              have hlim_grow : growBase.toNat + growBytes ≤ Arm64.USER_VA_LIMIT := by omega
              have hno_rng : ∀ k < growBytes, ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r (growBase + BitVec.ofNat 64 k) :=
                static_range_not_inActiveMmap h (Or.inl hno)
              have hunmap_sh : ∀ k < growBytes, (ps.fs.mem.perm (growBase + BitVec.ofNat 64 k)).mapped = false := by
                rw [FastMem.fastCanMap_eq h.permSound, AsmCore.Mem.canMap, allPerm_iff_forall] at hcmT
                intro k hk
                have := hcmT k (by omega)
                rw [FastMem.perm_eq]; simpa using this
              have hp := h.placementOk
              have hp1 := hp.1
              have hp2 := hp.2.1
              have hgapB : AsmCore.MMAP_MIN_ADDR ≤ max ps.staticLoEnd newPage ∧
                  max ps.staticLoEnd newPage ≤ ps.staticHiStart ∧ ps.staticHiStart ≤ Arm64.USER_VA_LIMIT :=
                ⟨by omega, by omega, hp.2.2.1⟩
              have hnew_out : ∀ a : BitVec 64, max ps.staticLoEnd newPage ≤ a.toNat →
                  a.toNat < ps.staticHiStart → ¬ ((a - growBase).toNat < growBytes) := by
                intro a hlo _ hlt
                have hr := (sub_lt_iff_bounds (by unfold Arm64.USER_VA_LIMIT at hlim_grow; omega)).mp hlt
                omega
              obtain ⟨hag1, hkf1⟩ := agrees_static_vma_mapZero h AsmCore.Perm.rw (Or.inl rfl)
                hlim_grow hno_rng hunmap_sh hgapB (Nat.le_max_left _ _) (Nat.le_refl _) hnew_out
              simp only [show (AsmCore.Perm.rw == AsmCore.Perm.protNone) = false by decide,
                Bool.false_eq_true, ↓reduceIte, PartialMemTags.force_eq] at hag1
              have haddr_le_new : addr.toNat ≤ newPage := pageAlignUp_ge addr.toNat
              have hag2 := psWithBrk_agrees hag1 addr ⟨hge_start, by dsimp only; omega⟩
              have hag3 := psWithPhysMemAvail_agrees hag2 (ps.fs.physMemAvail - growBytes)
              let s3 := ((s.setMem (s.mem.mapZero growBase growBytes)).setBrk addr).setPhysMemAvail
                (ps.fs.physMemAvail - growBytes)
              have hag3' := agrees_setVmAccounting hag3 (s.os.totalVm + growBytes) (s.os.dataVm + growBytes)
              have hag4 := retSyscallConc_agrees hag3' addr
              have hexec : Arm64.execBrk s =
                  ((({ s3 with os := s3.os.setVmAccounting (s.os.totalVm + growBytes) (s.os.dataVm + growBytes) }).writeReg64
                    .x0 addr).advancePC) := by
                unfold Arm64.execBrk AsmCore.execBrk Arm64.arm64Args Arm64.arm64Abi
                dsimp only [s3]; rw [hx0_eq, h.brkStart, h.brk, hqF]
                dsimp only [growBase, growBytes, oldPage, newPage] at hcm_s ⊢
                have hva_eq : (BitVec.ofNat 64 Arm64.USER_VA_LIMIT).toNat = Arm64.USER_VA_LIMIT := by decide
                simp only [agrees_checkBrkDataRlimit_false h, agrees_rlimitAsExceeded_false h,
                  agrees_rlimitDataExceeded_false h, Bool.false_eq_true, ↓reduceIte, hsameF, hshr,
                  hva_eq, hguardF, Bool.false_or, hcm_s, Bool.not_true, h.physMemAvail, hoomF]
                rfl
              rw [hexec]
              refine ⟨?_, hkf1, rfl,
                sys_guarded_vma_fresh_map h (by simp [PartialMemTags.force_eq])
                  (fun a _ hm => by
                    simp only [retSyscallConc_fs_mem, PartialMemTags.force_eq,
                      Arm64FastState.withPhysMemAvail, Arm64FastState.withBrk,
                      Arm64FastState.withMem, forceNat_eq, forceBv64_eq]
                    rw [fastMem_perm_mapZero_of_mapped hm]; exact hm)
                  (fun a hm => mapZero_cells_of_mapped hm)⟩
              simpa only [psWithBrk, psWithPhysMemAvail, PartialMemTags.force_eq,
                Arm64FastState.withBrk, Arm64FastState.withPhysMemAvail, forceBv64_eq, forceNat_eq] using hag4

private theorem fastExecMprotectPartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    (hstep : fastExecMprotectPartial ps = some ps') :
    ps'.Agrees ρ (Arm64.execMprotect s) ∧
      s.mem.KeepsFrozen (Arm64.execMprotect s).mem ∧
      (Arm64.execMprotect s).tpidrEl0 = s.tpidrEl0 ∧
      ps'.guardedStatic = ps.guardedStatic ∧
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem (Arm64.execMprotect s).mem) := by
  unfold fastExecMprotectPartial at hstep
  split at hstep
  · rename_i htags
    simp only [Bool.and_eq_true, regTag_isConc_iff] at htags
    obtain ⟨ht1, ht2⟩ := htags
    have hx1_eq : s.readReg64 .x1 = ps.fs.readReg64 .x1 := by
      have := h.readReg64_agrees .x1; rwa [ht1] at this
    have hx2_eq : s.readReg64 .x2 = ps.fs.readReg64 .x2 := by
      have := h.readReg64_agrees .x2; rwa [ht2] at this
    cases ht0 : ps.getGprTag .x0 with
    | unknown => rw [ht0] at hstep; cases hstep
    | bytes _ => rw [ht0] at hstep; cases hstep
    | negRelPtr _ _ => rw [ht0] at hstep; cases hstep
    | conc =>
      rw [ht0] at hstep
      dsimp only [fastExecMprotectTag, fastExecMprotectStatic] at hstep
      have hx0_eq : s.readReg64 .x0 = ps.fs.readReg64 .x0 := by
        have := h.readReg64_agrees .x0; rwa [ht0] at this
      have hva_eq : (BitVec.ofNat 64 Arm64.USER_VA_LIMIT).toNat = Arm64.USER_VA_LIMIT := by decide
      by_cases hprot_t : (ps.fs.readReg64 .x2 != AsmCore.MMAP_PROT_NONE &&
          ps.fs.readReg64 .x2 != AsmCore.MMAP_PROT_RW &&
          ps.fs.readReg64 .x2 != AsmCore.MMAP_PROT_RX) = true
      · simp only [hprot_t, ↓reduceIte] at hstep; cases hstep
      have hprot_fB := Bool.eq_false_iff.mpr hprot_t
      simp only [hprot_fB, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hmod : ((Arm64.untaggedAddr (ps.fs.readReg64 .x0)).toNat % AsmCore.PAGE_SIZE != 0) = true
      · simp only [hmod, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
        have hexec : Arm64.execMprotect s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
          unfold Arm64.execMprotect AsmCore.execMprotect Arm64.arm64Args Arm64.arm64Abi
          dsimp only; rw [hx0_eq, hx1_eq, hx2_eq]
          simp only [hprot_fB, Bool.false_eq_true, ↓reduceIte, hmod]; rfl
        rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
          sys_guarded_same_retConc ps (-AsmCore.EINVAL)⟩
      · have hmodF := Bool.eq_false_iff.mpr hmod
        simp only [hmodF, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hlen0 : ((ps.fs.readReg64 .x1).toNat == 0) = true
        · simp only [hlen0, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
          have hexec : Arm64.execMprotect s = (s.writeReg64 .x0 0#64).advancePC := by
            unfold Arm64.execMprotect AsmCore.execMprotect Arm64.arm64Args Arm64.arm64Abi
            dsimp only; rw [hx0_eq, hx1_eq, hx2_eq]
            simp only [hprot_fB, hmodF, Bool.false_eq_true, ↓reduceIte, hlen0]; rfl
          rw [hexec]; exact ⟨retSyscallConc_agrees h 0#64, keepsFrozen_refl s.mem, rfl,
            sys_guarded_same_retConc ps 0#64⟩
        · have hlen0F := Bool.eq_false_iff.mpr hlen0
          simp only [hlen0F, Bool.false_eq_true, ↓reduceIte] at hstep
          by_cases hovf : (!decide ((ps.fs.readReg64 .x1).toNat ≤ 2 ^ 64 - AsmCore.PAGE_SIZE) ||
              !decide ((Arm64.untaggedAddr (ps.fs.readReg64 .x0)).toNat +
                AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat < 2 ^ 64)) = true
          · simp only [hovf, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
            have hexec : Arm64.execMprotect s = (s.writeReg64 .x0 (-AsmCore.ENOMEM)).advancePC := by
              unfold Arm64.execMprotect AsmCore.execMprotect Arm64.arm64Args Arm64.arm64Abi
              dsimp only; rw [hx0_eq, hx1_eq, hx2_eq]
              simp only [hprot_fB, hmodF, hlen0F, Bool.false_eq_true, ↓reduceIte, hovf]; rfl
            rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.ENOMEM), keepsFrozen_refl s.mem, rfl,
              sys_guarded_same_retConc ps (-AsmCore.ENOMEM)⟩
          · have hovfF := Bool.eq_false_iff.mpr hovf
            simp only [hovfF, Bool.false_eq_true, ↓reduceIte] at hstep
            by_cases hlim_t : (!decide ((Arm64.untaggedAddr (ps.fs.readReg64 .x0)).toNat +
                AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat ≤ Arm64.USER_VA_LIMIT)) = true
            · simp only [hlim_t, ↓reduceIte] at hstep; cases hstep
            have hlimF := Bool.eq_false_iff.mpr hlim_t
            have hlim : (Arm64.untaggedAddr (ps.fs.readReg64 .x0)).toNat +
                AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat ≤ Arm64.USER_VA_LIMIT := by simpa using hlimF
            simp only [hlimF, Bool.false_eq_true, ↓reduceIte] at hstep
            by_cases hsafe_t : (!(noActiveMmaps ps.mmaps ||
                ps.fs.mem.fastAllMapped (Arm64.untaggedAddr (ps.fs.readReg64 .x0))
                  (AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat))) = true
            · simp only [hsafe_t, ↓reduceIte] at hstep; cases hstep
            have hsafeF := Bool.eq_false_iff.mpr hsafe_t
            simp only [hsafeF, Bool.false_eq_true, ↓reduceIte] at hstep
            have hsafe : noActiveMmaps ps.mmaps = true ∨
                ps.fs.mem.fastAllMapped (Arm64.untaggedAddr (ps.fs.readReg64 .x0))
                  (AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat) = true := by
              simp only [Bool.not_eq_false', Bool.or_eq_true] at hsafeF; exact hsafeF
            let addr := Arm64.untaggedAddr (ps.fs.readReg64 .x0)
            let size := AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat
            have hfq := static_range_fastQueries_eq h hlim hsafe
            by_cases hrx : (ps.fs.readReg64 .x2 == AsmCore.MMAP_PROT_RX) = true
            · simp only [hrx, ↓reduceIte] at hstep
              by_cases hallRx : ps.fs.mem.fastAllRx (Arm64.untaggedAddr (ps.fs.readReg64 .x0))
                  (AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat) = true
              · simp only [hallRx, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
                have hallRx_s : s.mem.allPerm (· == some AsmCore.Perm.rx) addr size = true := by
                  rw [← hfq.2.2.2.1]; exact hallRx
                have hexec : Arm64.execMprotect s = (s.writeReg64 .x0 0#64).advancePC := by
                  unfold Arm64.execMprotect AsmCore.execMprotect Arm64.arm64Args Arm64.arm64Abi
                  dsimp only; rw [hx0_eq, hx1_eq, hx2_eq]
                  dsimp only [addr, size] at hallRx_s
                  simp only [hva_eq, hprot_fB, hmodF, hlen0F, hovfF, hlimF, Bool.false_eq_true,
                    ↓reduceIte, hrx, hallRx_s]; rfl
                rw [hexec]; exact ⟨retSyscallConc_agrees h 0#64, keepsFrozen_refl s.mem, rfl,
                  sys_guarded_same_retConc ps 0#64⟩
              · have hallRxF := Bool.eq_false_iff.mpr hallRx
                have hallRx_s : s.mem.allPerm (· == some AsmCore.Perm.rx) addr size = false := by
                  rw [← hfq.2.2.2.1]; exact hallRxF
                simp only [hallRxF, Bool.false_eq_true, ↓reduceIte] at hstep
                by_cases hcm : ps.fs.mem.fastCanMap (Arm64.untaggedAddr (ps.fs.readReg64 .x0))
                    (AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat) = true
                · simp only [hcm, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
                  have hcm_s : s.mem.canMap addr size = true := by rw [← hfq.2.2.2.2.1]; exact hcm
                  have hexec : Arm64.execMprotect s = (s.writeReg64 .x0 (-AsmCore.ENOMEM)).advancePC := by
                    unfold Arm64.execMprotect AsmCore.execMprotect Arm64.arm64Args Arm64.arm64Abi
                    dsimp only; rw [hx0_eq, hx1_eq, hx2_eq]
                    dsimp only [addr, size] at hallRx_s hcm_s
                    simp only [hva_eq, hprot_fB, hmodF, hlen0F, hovfF, hlimF, hrx, hallRx_s,
                      Bool.false_eq_true, ↓reduceIte, hcm_s]; rfl
                  rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.ENOMEM), keepsFrozen_refl s.mem, rfl,
                    sys_guarded_same_retConc ps (-AsmCore.ENOMEM)⟩
                · simp only [Bool.eq_false_iff.mpr hcm, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
            · have hrxF := Bool.eq_false_iff.mpr hrx
              simp only [hrxF, Bool.false_eq_true, ↓reduceIte] at hstep
              by_cases hnfrz_t : (!ps.fs.mem.fastAllNonFrozen (Arm64.untaggedAddr (ps.fs.readReg64 .x0))
                  (AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat) ||
                  overlapsGuarded ps.guardedStatic (Arm64.untaggedAddr (ps.fs.readReg64 .x0))
                    (AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat)) = true
              · simp only [hnfrz_t, ↓reduceIte] at hstep; cases hstep
              have hnfrzF := Bool.eq_false_iff.mpr hnfrz_t
              simp only [hnfrzF, Bool.false_eq_true, ↓reduceIte] at hstep
              simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hnfrzF
              have hnfrz : ps.fs.mem.fastAllNonFrozen addr size = true := hnfrzF.1
              have hno_g : overlapsGuarded ps.guardedStatic addr size = false := hnfrzF.2
              have hnf_s : s.mem.allPerm (fun p => !p.frozen) addr size = true := by rw [← hfq.2.1]; exact hnfrz
              by_cases hm_f : (!ps.fs.mem.fastAllMapped (Arm64.untaggedAddr (ps.fs.readReg64 .x0))
                  (AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat)) = true
              · simp only [hm_f, ↓reduceIte] at hstep
                have hm_s : (!s.mem.allPerm (·.mapped) addr size) = true := by rw [← hfq.2.2.1]; exact hm_f
                by_cases hcm : ps.fs.mem.fastCanMap (Arm64.untaggedAddr (ps.fs.readReg64 .x0))
                    (AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat) = true
                · simp only [hcm, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
                  have hcm_s : s.mem.canMap addr size = true := by rw [← hfq.2.2.2.2.1]; exact hcm
                  have hexec : Arm64.execMprotect s = (s.writeReg64 .x0 (-AsmCore.ENOMEM)).advancePC := by
                    unfold Arm64.execMprotect AsmCore.execMprotect Arm64.arm64Args Arm64.arm64Abi
                    dsimp only; rw [hx0_eq, hx1_eq, hx2_eq]
                    dsimp only [addr, size] at hnf_s hm_s hcm_s
                    simp only [hva_eq, hprot_fB, hmodF, hlen0F, hovfF, hlimF, hrxF, hnf_s,
                      Bool.not_true, Bool.false_eq_true, ↓reduceIte, hm_s, hcm_s]; rfl
                  rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.ENOMEM), keepsFrozen_refl s.mem, rfl,
                    sys_guarded_same_retConc ps (-AsmCore.ENOMEM)⟩
                · simp only [Bool.eq_false_iff.mpr hcm, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
              · have hm_fF := Bool.eq_false_iff.mpr hm_f
                have hm_s : (!s.mem.allPerm (·.mapped) addr size) = false := by rw [← hfq.2.2.1]; exact hm_fF
                simp only [hm_fF, Bool.false_eq_true, ↓reduceIte] at hstep
                by_cases hpn : (ps.fs.readReg64 .x2 == AsmCore.MMAP_PROT_NONE) = true
                · simp only [hpn, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
                  obtain ⟨hag1, hkf1⟩ := agrees_static_vma_setPerm h AsmCore.Perm.protNone hlim hsafe
                  let s1 := s.setMem (s.mem.setPermNonFrozen addr size AsmCore.Perm.protNone)
                  have hag1' := agrees_setVmAccounting hag1 s.os.totalVm
                    (s.os.dataVm - s.mem.countDataRw s.os.isStackByte addr size)
                  have hexec : Arm64.execMprotect s =
                      (({ s1 with os := (s1.os.setVmAccounting s.os.totalVm
                          (s.os.dataVm - s.mem.countDataRw s.os.isStackByte addr size)) }).writeReg64 .x0 0#64).advancePC := by
                    unfold Arm64.execMprotect AsmCore.execMprotect Arm64.arm64Args Arm64.arm64Abi
                    dsimp only [s1]; rw [hx0_eq, hx1_eq, hx2_eq]
                    dsimp only [addr, size] at hnf_s hm_s ⊢
                    simp only [hva_eq, hprot_fB, hmodF, hlen0F, hovfF, hlimF, hrxF, hnf_s,
                      Bool.not_true, hm_s, Bool.false_eq_true, ↓reduceIte, hpn]; rfl
                  rw [hexec]
                  exact ⟨retSyscallConc_agrees hag1' 0#64, hkf1, rfl,
                    sys_guarded_vma_static (by simp) hlim hno_g
                      (fun a hout => by
                        simp only [retSyscallConc_fs_mem, Arm64FastState.withMem]
                        exact fastMem_perm_setPermNonFrozen_outside hout)
                      (fun a hout => setPermNonFrozen_cells_outside hout)⟩
                · have hpnF := Bool.eq_false_iff.mpr hpn
                  simp only [hpnF, Bool.false_eq_true, ↓reduceIte] at hstep
                  have hrw_eq : ps.fs.mem.fastCountRw addr size = s.mem.countRw addr size := hfq.2.2.2.2.2.1
                  by_cases hoom : (!decide (AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat -
                      ps.fs.mem.fastCountRw (Arm64.untaggedAddr (ps.fs.readReg64 .x0))
                        (AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat) ≤ ps.fs.physMemAvail)) = true
                  · simp only [hoom, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
                    have hexec : Arm64.execMprotect s = s.setStatus .OutOfMemory := by
                      unfold Arm64.execMprotect AsmCore.execMprotect Arm64.arm64Args Arm64.arm64Abi
                      dsimp only; rw [hx0_eq, hx1_eq, hx2_eq]
                      dsimp only [addr, size] at hnf_s hm_s hrw_eq
                      simp only [hva_eq, hprot_fB, hmodF, hlen0F, hovfF, hlimF, hrxF, hnf_s,
                        Bool.not_true, hm_s, hpnF, agrees_rlimitDataExceeded_false h, Bool.and_false,
                        Bool.false_eq_true, ↓reduceIte, ← hrw_eq, h.physMemAvail, hoom]; rfl
                    rw [hexec]
                    exact ⟨Arm64PartialFastState.setStatus_agrees h .OutOfMemory,
                      keepsFrozen_refl s.mem, rfl, sys_guarded_same_setStatus ps .OutOfMemory⟩
                  · have hoomF := Bool.eq_false_iff.mpr hoom
                    simp only [hoomF, Bool.false_eq_true, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
                    obtain ⟨hag1, hkf1⟩ := agrees_static_vma_setPerm h AsmCore.Perm.rw hlim hsafe
                    have hag2 := psWithPhysMemAvail_agrees hag1
                      (ps.fs.physMemAvail - (size - ps.fs.mem.fastCountRw addr size))
                    let s2 := (s.setMem (s.mem.setPermNonFrozen addr size AsmCore.Perm.rw)).setPhysMemAvail
                      (ps.fs.physMemAvail - (size - ps.fs.mem.fastCountRw addr size))
                    have hag2' := agrees_setVmAccounting hag2 s.os.totalVm
                      (s.os.dataVm + (s.mem.countDataMapped s.os.isStackByte addr size -
                        s.mem.countDataRw s.os.isStackByte addr size))
                    have hag3 := retSyscallConc_agrees hag2' 0#64
                    have hexec : Arm64.execMprotect s =
                        (({ s2 with os := (s2.os.setVmAccounting s.os.totalVm
                            (s.os.dataVm + (s.mem.countDataMapped s.os.isStackByte addr size -
                              s.mem.countDataRw s.os.isStackByte addr size))) }).writeReg64 .x0 0#64).advancePC := by
                      unfold Arm64.execMprotect AsmCore.execMprotect Arm64.arm64Args Arm64.arm64Abi
                      dsimp only [s2]; rw [hx0_eq, hx1_eq, hx2_eq]
                      dsimp only [addr, size] at hnf_s hm_s hrw_eq ⊢
                      simp only [hva_eq, hprot_fB, hmodF, hlen0F, hovfF, hlimF, hrxF, hnf_s,
                        Bool.not_true, hm_s, hpnF, agrees_rlimitDataExceeded_false h, Bool.and_false,
                        Bool.false_eq_true, ↓reduceIte, ← hrw_eq, h.physMemAvail, hoomF]; rfl
                    rw [hexec]
                    exact ⟨by simpa only [psWithPhysMemAvail, Arm64FastState.withPhysMemAvail, forceNat_eq] using hag3,
                      hkf1, rfl,
                      sys_guarded_vma_static (by simp) hlim hno_g
                        (fun a hout => by
                          simp only [retSyscallConc_fs_mem, Arm64FastState.withPhysMemAvail,
                            Arm64FastState.withMem, forceNat_eq]
                          exact fastMem_perm_setPermNonFrozen_outside hout)
                        (fun a hout => setPermNonFrozen_cells_outside hout)⟩
    | relPtr id off =>
      rw [ht0] at hstep
      dsimp only [fastExecMprotectTag] at hstep
      cases hlu : lookupMmapRegion ps.mmaps id with
      | none => rw [hlu] at hstep; cases hstep
      | some r0 =>
        rw [hlu] at hstep
        dsimp only [fastExecMprotectRelOpt] at hstep
        let len := (ps.fs.readReg64 .x1).toNat
        let prot := ps.fs.readReg64 .x2
        have hva_eq : (BitVec.ofNat 64 Arm64.USER_VA_LIMIT).toNat = Arm64.USER_VA_LIMIT := by decide
        by_cases hprot_t : (ps.fs.readReg64 .x2 != AsmCore.MMAP_PROT_NONE &&
            ps.fs.readReg64 .x2 != AsmCore.MMAP_PROT_RW &&
            ps.fs.readReg64 .x2 != AsmCore.MMAP_PROT_RX) = true
        · simp only [hprot_t, ↓reduceIte] at hstep; cases hstep
        have hprot_fB := Bool.eq_false_iff.mpr hprot_t
        simp only [hprot_fB, Bool.false_eq_true, ↓reduceIte] at hstep
        split at hstep
        · cases hstep
        rename_i hchk
        simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, decide_eq_false_iff_not,
          not_or, Classical.not_not] at hchk
        obtain ⟨⟨hact_ne, haddr_eq⟩, hoff_le⟩ := hchk
        have hact0 : r0.active = true := Bool.eq_true_of_ne_false hact_ne
        obtain ⟨hr0_mem, hr0_id⟩ := lookupMmapRegion_mem hlu
        subst hr0_id
        have hr0_b := h.placementOk.2.2.2.2.1 r0 hr0_mem hact0
        have hx0_real : s.readReg64 .x0 = ρ r0.id + off := by
          have := h.readReg64_agrees .x0; rw [ht0] at this; exact this.2
        have hra_toNat : (ρ r0.id + off).toNat = (ρ r0.id).toNat + off.toNat := by
          unfold Arm64.USER_VA_LIMIT at hr0_b
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        have hunt : Arm64.untaggedAddr (ρ r0.id + off) = ρ r0.id + off :=
          untaggedAddr_of_le_userVa (by omega)
        have hmod_eq : (ρ r0.id + off).toNat % AsmCore.PAGE_SIZE = off.toNat % AsmCore.PAGE_SIZE := by
          rw [hra_toNat, Nat.add_mod, hr0_b.2.2.2.1, Nat.zero_add, Nat.mod_mod]
        by_cases hmod : (off.toNat % AsmCore.PAGE_SIZE != 0) = true
        · simp only [hmod, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
          have hexec : Arm64.execMprotect s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
            unfold Arm64.execMprotect AsmCore.execMprotect Arm64.arm64Args Arm64.arm64Abi
            dsimp only; rw [hx0_real, hx1_eq, hx2_eq, hunt, hmod_eq]
            simp only [hprot_fB, Bool.false_eq_true, ↓reduceIte, hmod]; rfl
          rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
            sys_guarded_same_retConc ps (-AsmCore.EINVAL)⟩
        · have hmodF := Bool.eq_false_iff.mpr hmod
          simp only [hmodF, Bool.false_eq_true, ↓reduceIte] at hstep
          by_cases hlen0 : ((ps.fs.readReg64 .x1).toNat == 0) = true
          · simp only [hlen0, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
            have hexec : Arm64.execMprotect s = (s.writeReg64 .x0 0#64).advancePC := by
              unfold Arm64.execMprotect AsmCore.execMprotect Arm64.arm64Args Arm64.arm64Abi
              dsimp only; rw [hx0_real, hx1_eq, hx2_eq, hunt, hmod_eq]
              simp only [hprot_fB, hmodF, Bool.false_eq_true, ↓reduceIte, hlen0]; rfl
            rw [hexec]; exact ⟨retSyscallConc_agrees h 0#64, keepsFrozen_refl s.mem, rfl,
              sys_guarded_same_retConc ps 0#64⟩
          · have hlen0F := Bool.eq_false_iff.mpr hlen0
            simp only [hlen0F, Bool.false_eq_true, ↓reduceIte] at hstep
            let size := AsmCore.pageAlignUp len
            by_cases hsz_t : (!decide ((ps.fs.readReg64 .x1).toNat ≤ 2 ^ 64 - AsmCore.PAGE_SIZE) ||
                !decide (off.toNat + AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat ≤ r0.len)) = true
            · simp only [hsz_t, ↓reduceIte] at hstep; cases hstep
            have hszF := Bool.eq_false_iff.mpr hsz_t
            simp only [hszF, Bool.false_eq_true, ↓reduceIte] at hstep
            simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hszF
            obtain ⟨hlen_le, hle⟩ := hszF
            have hr0_lim := hr0_b.2.2.2.2.2
            have hlim_s : (ρ r0.id + off).toNat + size ≤ Arm64.USER_VA_LIMIT := by
              dsimp only [size, len] at hle ⊢; omega
            have hovfF : (!decide (len ≤ 2 ^ 64 - AsmCore.PAGE_SIZE) ||
                !decide ((ρ r0.id + off).toNat + size < 2 ^ 64)) = false := by
              simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]
              exact ⟨hlen_le, by unfold Arm64.USER_VA_LIMIT at hlim_s; omega⟩
            have hlimF : (!decide ((ρ r0.id + off).toNat + size ≤ Arm64.USER_VA_LIMIT)) = false := by
              simp only [hlim_s, decide_true, Bool.not_true]
            have hfq := rel_subrange_fastQueries_eq h hr0_mem hact0 hle
            have hmp_s : s.mem.allPerm (·.mapped) (ρ r0.id + off) size = true :=
              rel_subrange_allMapped_true h hr0_mem hact0 hle
            by_cases hrx : (ps.fs.readReg64 .x2 == AsmCore.MMAP_PROT_RX) = true
            · simp only [hrx, ↓reduceIte] at hstep
              split at hstep
              · rename_i hallRx
                injection hstep with hps'; subst hps'
                have hallRx_s : s.mem.allPerm (· == some AsmCore.Perm.rx) (ρ r0.id + off) size = true := by
                  rw [← hfq.2.2.1, MmapRegion.shadowBase, ← haddr_eq]; exact hallRx
                have hexec : Arm64.execMprotect s = (s.writeReg64 .x0 0#64).advancePC := by
                  unfold Arm64.execMprotect AsmCore.execMprotect Arm64.arm64Args Arm64.arm64Abi
                  dsimp only; rw [hx0_real, hx1_eq, hx2_eq, hunt, hmod_eq]
                  dsimp only [size, len] at hovfF hlimF hallRx_s
                  simp only [hva_eq, hprot_fB, hmodF, hlen0F, hovfF, hlimF, Bool.false_eq_true,
                    ↓reduceIte, hrx, hallRx_s]; rfl
                rw [hexec]; exact ⟨retSyscallConc_agrees h 0#64, keepsFrozen_refl s.mem, rfl,
                  sys_guarded_same_retConc ps 0#64⟩
              · cases hstep
            · have hrxF := Bool.eq_false_iff.mpr hrx
              simp only [hrxF, Bool.false_eq_true, ↓reduceIte] at hstep
              by_cases hnfrz_t : (!ps.fs.mem.fastAllNonFrozen (ps.fs.readReg64 .x0)
                  (AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat)) = true
              · simp only [hnfrz_t, ↓reduceIte] at hstep; cases hstep
              have hnfrzF := Bool.eq_false_iff.mpr hnfrz_t
              simp only [hnfrzF, Bool.false_eq_true, ↓reduceIte] at hstep
              have hnfrz : ps.fs.mem.fastAllNonFrozen (r0.shadowBase + off) size = true := by
                rw [MmapRegion.shadowBase, ← haddr_eq]; simpa using hnfrzF
              have hnf_s : s.mem.allPerm (fun p => !p.frozen) (ρ r0.id + off) size = true := by
                rw [← hfq.1]; exact hnfrz
              by_cases hpn : (ps.fs.readReg64 .x2 == AsmCore.MMAP_PROT_NONE) = true
              · simp only [hpn, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
                obtain ⟨hag1, hkf1⟩ := agrees_rel_subrange_setPerm h hlu hact0 hle AsmCore.Perm.protNone
                let s1 := s.setMem (s.mem.setPermNonFrozen (ρ r0.id + off) size AsmCore.Perm.protNone)
                have hag1' := agrees_setVmAccounting hag1 s.os.totalVm
                  (s.os.dataVm - s.mem.countDataRw s.os.isStackByte (ρ r0.id + off) size)
                have hexec : Arm64.execMprotect s =
                    (({ s1 with os := (s1.os.setVmAccounting s.os.totalVm
                        (s.os.dataVm - s.mem.countDataRw s.os.isStackByte (ρ r0.id + off) size)) }).writeReg64 .x0 0#64).advancePC := by
                  unfold Arm64.execMprotect AsmCore.execMprotect Arm64.arm64Args Arm64.arm64Abi
                  dsimp only [s1]; rw [hx0_real, hx1_eq, hx2_eq, hunt, hmod_eq]
                  dsimp only [size, len] at hovfF hlimF hnf_s hmp_s ⊢
                  simp only [hva_eq, hprot_fB, hmodF, hlen0F, hovfF, hlimF, hrxF, hnf_s,
                    hmp_s, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpn]; rfl
                rw [hexec, haddr_eq, ← MmapRegion.shadowBase]
                have hr0_v := h.mmapsWf.1 r0 hr0_mem
                have hstride : off.toNat + size ≤ SHADOW_MMAP_STRIDE := by
                  have := hr0_v.2.2.2; dsimp only [size, len] at *; unfold MAX_MMAP_LEN SHADOW_MMAP_STRIDE at *; omega
                exact ⟨retSyscallConc_agrees hag1' 0#64, hkf1, rfl,
                  sys_guarded_vma_rel h hr0_mem hact0 hle (by simp)
                    (fun a ha => by
                      have hout := not_sub_lt_shadow_of_lt_userVa ha hr0_v.1 hstride
                      simp only [retSyscallConc_fs_mem, Arm64FastState.withMem, MmapRegion.shadowBase]
                      exact fastMem_perm_setPermNonFrozen_outside hout)
                    (fun a hout => setPermNonFrozen_cells_outside hout)⟩
              · have hpnF := Bool.eq_false_iff.mpr hpn
                simp only [hpnF, Bool.false_eq_true, ↓reduceIte] at hstep
                have hrw_eq : ps.fs.mem.fastCountRw (ps.fs.readReg64 .x0) size =
                    s.mem.countRw (ρ r0.id + off) size := by
                  rw [haddr_eq, ← MmapRegion.shadowBase]; exact hfq.2.2.2.1
                by_cases hoom : (!decide (AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat -
                    ps.fs.mem.fastCountRw (ps.fs.readReg64 .x0)
                      (AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat) ≤ ps.fs.physMemAvail)) = true
                · simp only [hoom, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
                  have hexec : Arm64.execMprotect s = s.setStatus .OutOfMemory := by
                    unfold Arm64.execMprotect AsmCore.execMprotect Arm64.arm64Args Arm64.arm64Abi
                    dsimp only; rw [hx0_real, hx1_eq, hx2_eq, hunt, hmod_eq]
                    dsimp only [size, len] at hovfF hlimF hnf_s hmp_s hrw_eq
                    simp only [hva_eq, hprot_fB, hmodF, hlen0F, hovfF, hlimF, hrxF, hnf_s,
                      hmp_s, Bool.not_true, hpnF, agrees_rlimitDataExceeded_false h, Bool.and_false,
                      Bool.false_eq_true, ↓reduceIte, ← hrw_eq, h.physMemAvail, hoom]; rfl
                  rw [hexec]
                  exact ⟨Arm64PartialFastState.setStatus_agrees h .OutOfMemory,
                    keepsFrozen_refl s.mem, rfl, sys_guarded_same_setStatus ps .OutOfMemory⟩
                · have hoomF := Bool.eq_false_iff.mpr hoom
                  simp only [hoomF, Bool.false_eq_true, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
                  obtain ⟨hag1, hkf1⟩ := agrees_rel_subrange_setPerm h hlu hact0 hle AsmCore.Perm.rw
                  have hag2 := psWithPhysMemAvail_agrees hag1
                    (ps.fs.physMemAvail - (size - ps.fs.mem.fastCountRw (ps.fs.readReg64 .x0) size))
                  let s2 := (s.setMem (s.mem.setPermNonFrozen (ρ r0.id + off) size AsmCore.Perm.rw)).setPhysMemAvail
                    (ps.fs.physMemAvail - (size - ps.fs.mem.fastCountRw (ps.fs.readReg64 .x0) size))
                  have hag2' := agrees_setVmAccounting hag2 s.os.totalVm
                    (s.os.dataVm + (s.mem.countDataMapped s.os.isStackByte (ρ r0.id + off) size -
                      s.mem.countDataRw s.os.isStackByte (ρ r0.id + off) size))
                  have hag3 := retSyscallConc_agrees hag2' 0#64
                  have hexec : Arm64.execMprotect s =
                      (({ s2 with os := (s2.os.setVmAccounting s.os.totalVm
                          (s.os.dataVm + (s.mem.countDataMapped s.os.isStackByte (ρ r0.id + off) size -
                            s.mem.countDataRw s.os.isStackByte (ρ r0.id + off) size))) }).writeReg64 .x0 0#64).advancePC := by
                    unfold Arm64.execMprotect AsmCore.execMprotect Arm64.arm64Args Arm64.arm64Abi
                    dsimp only [s2]; rw [hx0_real, hx1_eq, hx2_eq, hunt, hmod_eq]
                    dsimp only [size, len] at hovfF hlimF hnf_s hmp_s hrw_eq ⊢
                    simp only [hva_eq, hprot_fB, hmodF, hlen0F, hovfF, hlimF, hrxF, hnf_s,
                      hmp_s, Bool.not_true, hpnF, agrees_rlimitDataExceeded_false h, Bool.and_false,
                      Bool.false_eq_true, ↓reduceIte, ← hrw_eq, h.physMemAvail, hoomF]; rfl
                  rw [hexec]
                  have hr0_v := h.mmapsWf.1 r0 hr0_mem
                  have hstride : off.toNat + size ≤ SHADOW_MMAP_STRIDE := by
                    have := hr0_v.2.2.2; dsimp only [size, len] at *; unfold MAX_MMAP_LEN SHADOW_MMAP_STRIDE at *; omega
                  refine ⟨?_, hkf1, rfl,
                    sys_guarded_vma_rel h hr0_mem hact0 hle (by simp)
                      (fun a ha => by
                        have hout := not_sub_lt_shadow_of_lt_userVa ha hr0_v.1 hstride
                        simp only [retSyscallConc_fs_mem, Arm64FastState.withPhysMemAvail,
                          Arm64FastState.withMem, forceNat_eq]
                        rw [haddr_eq]
                        exact fastMem_perm_setPermNonFrozen_outside hout)
                      (fun a hout => setPermNonFrozen_cells_outside hout)⟩
                  let newPhys := ps.fs.physMemAvail - (size - ps.fs.mem.fastCountRw (ps.fs.readReg64 .x0) size)
                  have hps_eq :
                      ({ ps with
                         fs := (ps.fs.withMem (ps.fs.mem.setPermNonFrozen (ps.fs.readReg64 .x0) size AsmCore.Perm.rw)).withPhysMemAvail newPhys }) =
                      psWithPhysMemAvail
                        ({ ps with fs := ps.fs.withMem (ps.fs.mem.setPermNonFrozen (r0.shadowBase + off) size AsmCore.Perm.rw) })
                        newPhys := by
                    rw [haddr_eq, ← MmapRegion.shadowBase]
                    simp only [psWithPhysMemAvail, Arm64FastState.withPhysMemAvail, forceNat_eq]
                  rw [hps_eq]; exact hag3
  · cases hstep

private theorem fastExecMadvisePartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    (hstep : fastExecMadvisePartial ps = some ps') :
    ps'.Agrees ρ (Arm64.execMadvise s) ∧
      s.mem.KeepsFrozen (Arm64.execMadvise s).mem ∧
      (Arm64.execMadvise s).tpidrEl0 = s.tpidrEl0 ∧
      ps'.guardedStatic = ps.guardedStatic ∧
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem (Arm64.execMadvise s).mem) := by
  unfold fastExecMadvisePartial at hstep
  split at hstep
  · rename_i htags
    simp only [Bool.and_eq_true, regTag_isConc_iff] at htags
    obtain ⟨ht1, ht2⟩ := htags
    have hx1_eq : s.readReg64 .x1 = ps.fs.readReg64 .x1 := by
      have := h.readReg64_agrees .x1; rwa [ht1] at this
    have hx2_eq : (s.readReg64 .x2).truncate 32 = ps.fs.readReg32 .x2 :=
      readReg32_eq_of_low32Conc h ht2
    let advice := (ps.fs.readReg32 .x2).signExtend 64
    let len := (ps.fs.readReg64 .x1).toNat
    have hva_eq : (BitVec.ofNat 64 Arm64.USER_VA_LIMIT).toNat = Arm64.USER_VA_LIMIT := by decide
    cases ht0 : ps.getGprTag .x0 with
    | unknown => rw [ht0] at hstep; cases hstep
    | bytes _ => rw [ht0] at hstep; cases hstep
    | negRelPtr _ _ => rw [ht0] at hstep; cases hstep
    | conc =>
      rw [ht0] at hstep
      dsimp only [fastExecMadviseTag, fastExecMadviseStatic] at hstep
      have hx0_eq : s.readReg64 .x0 = ps.fs.readReg64 .x0 := by
        have := h.readReg64_agrees .x0; rwa [ht0] at this
      let rawStart := ps.fs.readReg64 .x0
      let addr := Arm64.untaggedAddr rawStart
      let size := AsmCore.pageAlignUp len
      by_cases hbv : (!isMadvBehaviorValid ((ps.fs.readReg32 .x2).signExtend 64)) = true
      · simp only [hbv, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
        have hexec : Arm64.execMadvise s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
          unfold Arm64.execMadvise AsmCore.execMadvise Arm64.arm64Args Arm64.arm64Abi
          dsimp only; rw [hx0_eq, hx1_eq, hx2_eq]
          change Arm64.applySyscallResult s (if !isMadvBehaviorValid advice then _ else _) = _
          simp only [advice, hbv, ↓reduceIte]; rfl
        rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
          sys_guarded_same_retConc ps (-AsmCore.EINVAL)⟩
      · have hbvF := Bool.eq_false_iff.mpr hbv
        simp only [hbvF, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hadv_t : ((ps.fs.readReg32 .x2).signExtend 64 != AsmCore.MADV_DONTNEED &&
            (ps.fs.readReg32 .x2).signExtend 64 != AsmCore.MADV_WIPEONFORK &&
            !isMadvNoopHint ((ps.fs.readReg32 .x2).signExtend 64)) = true
        · simp only [hadv_t, ↓reduceIte] at hstep; cases hstep
        have hadv_fB := Bool.eq_false_iff.mpr hadv_t
        simp only [hadv_fB, Bool.false_eq_true, ↓reduceIte] at hstep
        have hnotFree : ((ps.fs.readReg32 .x2).signExtend 64 == AsmCore.MADV_FREE) = false := by
          cases hfr : ((ps.fs.readReg32 .x2).signExtend 64 == AsmCore.MADV_FREE)
          · rfl
          · exfalso
            rw [beq_iff_eq.mp hfr] at hadv_fB
            cases hadv_fB
        have hadv_s : ((ps.fs.readReg32 .x2).signExtend 64 != AsmCore.MADV_DONTNEED &&
            (ps.fs.readReg32 .x2).signExtend 64 != AsmCore.MADV_FREE &&
            (ps.fs.readReg32 .x2).signExtend 64 != AsmCore.MADV_WIPEONFORK &&
            !isMadvNoopHint ((ps.fs.readReg32 .x2).signExtend 64)) = false := by
          cases h1 : ((ps.fs.readReg32 .x2).signExtend 64 != AsmCore.MADV_DONTNEED)
          · simp []
          · cases h2 : ((ps.fs.readReg32 .x2).signExtend 64 != AsmCore.MADV_WIPEONFORK)
            · simp []
            · cases h3 : (!isMadvNoopHint ((ps.fs.readReg32 .x2).signExtend 64))
              · simp []
              · rw [h1, h2, h3] at hadv_fB; cases hadv_fB
        by_cases hbd : ((ps.fs.readReg64 .x0).toNat % AsmCore.PAGE_SIZE != 0 ||
            !decide ((ps.fs.readReg64 .x1).toNat ≤ 2 ^ 64 - AsmCore.PAGE_SIZE) ||
            !decide ((ps.fs.readReg64 .x0).toNat + AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat < 2 ^ 64)) = true
        · simp only [hbd, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
          have hexec : Arm64.execMadvise s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
            unfold Arm64.execMadvise AsmCore.execMadvise Arm64.arm64Args Arm64.arm64Abi
            dsimp only; rw [hx0_eq, hx1_eq, hx2_eq]
            change Arm64.applySyscallResult s (if !isMadvBehaviorValid advice then _ else
              if advice != AsmCore.MADV_DONTNEED && advice != AsmCore.MADV_FREE &&
                  advice != AsmCore.MADV_WIPEONFORK && !isMadvNoopHint advice then _ else _) = _
            simp only [advice, hbvF, hadv_s, Bool.false_eq_true, ↓reduceIte, hbd]; rfl
          rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
            sys_guarded_same_retConc ps (-AsmCore.EINVAL)⟩
        · have hbdF := Bool.eq_false_iff.mpr hbd
          simp only [hbdF, Bool.false_eq_true, ↓reduceIte] at hstep
          by_cases hlen0 : ((ps.fs.readReg64 .x1).toNat == 0) = true
          · simp only [hlen0, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
            have hexec : Arm64.execMadvise s = (s.writeReg64 .x0 0#64).advancePC := by
              unfold Arm64.execMadvise AsmCore.execMadvise Arm64.arm64Args Arm64.arm64Abi
              dsimp only; rw [hx0_eq, hx1_eq, hx2_eq]
              change Arm64.applySyscallResult s (if !isMadvBehaviorValid advice then _ else
                if advice != AsmCore.MADV_DONTNEED && advice != AsmCore.MADV_FREE &&
                    advice != AsmCore.MADV_WIPEONFORK && !isMadvNoopHint advice then _ else _) = _
              simp only [advice, hbvF, hadv_s, hbdF, Bool.false_eq_true, ↓reduceIte, hlen0]; rfl
            rw [hexec]; exact ⟨retSyscallConc_agrees h 0#64, keepsFrozen_refl s.mem, rfl,
              sys_guarded_same_retConc ps 0#64⟩
          · have hlen0F := Bool.eq_false_iff.mpr hlen0
            simp only [hlen0F, Bool.false_eq_true, ↓reduceIte] at hstep
            by_cases hlim_t : (!decide ((Arm64.untaggedAddr (ps.fs.readReg64 .x0)).toNat +
                AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat ≤ Arm64.USER_VA_LIMIT)) = true
            · simp only [hlim_t, ↓reduceIte] at hstep; cases hstep
            have hlimF := Bool.eq_false_iff.mpr hlim_t
            have hlim : addr.toNat + size ≤ Arm64.USER_VA_LIMIT := by simpa using hlimF
            simp only [hlimF, Bool.false_eq_true, ↓reduceIte] at hstep
            by_cases hsafe_t : (!(noActiveMmaps ps.mmaps ||
                ps.fs.mem.fastAllMapped (Arm64.untaggedAddr (ps.fs.readReg64 .x0))
                  (AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat))) = true
            · simp only [hsafe_t, ↓reduceIte] at hstep; cases hstep
            have hsafeF := Bool.eq_false_iff.mpr hsafe_t
            simp only [hsafeF, Bool.false_eq_true, ↓reduceIte] at hstep
            have hsafe : noActiveMmaps ps.mmaps = true ∨ ps.fs.mem.fastAllMapped addr size = true := by
              simp only [Bool.not_eq_false', Bool.or_eq_true] at hsafeF; exact hsafeF
            by_cases hnfrz_t : (!ps.fs.mem.fastAllNonFrozen (Arm64.untaggedAddr (ps.fs.readReg64 .x0))
                (AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat)) = true
            · simp only [hnfrz_t, ↓reduceIte] at hstep; cases hstep
            have hnfrzF := Bool.eq_false_iff.mpr hnfrz_t
            simp only [hnfrzF, Bool.false_eq_true, ↓reduceIte] at hstep
            have hnfrz : ps.fs.mem.fastAllNonFrozen addr size = true := by simpa using hnfrzF
            have hfq := static_range_fastQueries_eq h hlim hsafe
            have hnf_s : s.mem.allPerm (fun p => !p.frozen) addr size = true := by rw [← hfq.2.1]; exact hnfrz
            by_cases hm_f : (!ps.fs.mem.fastAllMapped (Arm64.untaggedAddr (ps.fs.readReg64 .x0))
                (AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat)) = true
            · simp only [hm_f, ↓reduceIte] at hstep
              have hm_s : (!s.mem.allPerm (·.mapped) addr size) = true := by rw [← hfq.2.2.1]; exact hm_f
              by_cases hcm : ps.fs.mem.fastCanMap (Arm64.untaggedAddr (ps.fs.readReg64 .x0))
                  (AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat) = true
              · simp only [hcm, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
                have hcm_s : s.mem.canMap addr size = true := by rw [← hfq.2.2.2.2.1]; exact hcm
                have hexec : Arm64.execMadvise s = (s.writeReg64 .x0 (-AsmCore.ENOMEM)).advancePC := by
                  unfold Arm64.execMadvise AsmCore.execMadvise Arm64.arm64Args Arm64.arm64Abi
                  dsimp only; rw [hx0_eq, hx1_eq, hx2_eq]
                  change Arm64.applySyscallResult s (if !isMadvBehaviorValid advice then _ else
                    if advice != AsmCore.MADV_DONTNEED && advice != AsmCore.MADV_FREE &&
                        advice != AsmCore.MADV_WIPEONFORK && !isMadvNoopHint advice then _ else _) = _
                  dsimp only [addr, rawStart, size, len] at hnf_s hm_s hcm_s
                  simp only [advice, hva_eq, hbvF, hadv_s, hbdF, hlen0F, hlimF, hnf_s, Bool.not_true,
                    Bool.false_eq_true, ↓reduceIte, hm_s, hcm_s]; rfl
                rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.ENOMEM), keepsFrozen_refl s.mem, rfl,
                  sys_guarded_same_retConc ps (-AsmCore.ENOMEM)⟩
              · simp only [Bool.eq_false_iff.mpr hcm, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
            · have hm_fF := Bool.eq_false_iff.mpr hm_f
              have hmT : ps.fs.mem.fastAllMapped addr size = true := by simpa using hm_fF
              have hm_s : (!s.mem.allPerm (·.mapped) addr size) = false := by rw [← hfq.2.2.1]; exact hm_fF
              simp only [hm_fF, Bool.false_eq_true, ↓reduceIte] at hstep
              by_cases hdn : ((ps.fs.readReg32 .x2).signExtend 64 == AsmCore.MADV_DONTNEED) = true
              · simp only [hdn, ↓reduceIte] at hstep
                by_cases han_t : (!ps.fs.mem.fastAllAnon (Arm64.untaggedAddr (ps.fs.readReg64 .x0))
                    (AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat) ||
                    overlapsGuarded ps.guardedStatic (Arm64.untaggedAddr (ps.fs.readReg64 .x0))
                      (AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat)) = true
                · simp only [han_t, ↓reduceIte] at hstep; cases hstep
                have hanF := Bool.eq_false_iff.mpr han_t
                simp only [hanF, Bool.false_eq_true, ↓reduceIte] at hstep
                simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hanF
                have hanT : ps.fs.mem.fastAllAnon addr size = true := hanF.1
                have hno_g : overlapsGuarded ps.guardedStatic addr size = false := hanF.2
                have han_s : s.mem.allAnon addr size = true := by rw [← hfq.2.2.2.2.2.2]; exact hanT
                injection hstep with hps'; subst hps'
                obtain ⟨hag1, hkf1⟩ := agrees_static_vma_zero h hlim hsafe hnfrz hmT
                have hexec : Arm64.execMadvise s =
                    ((s.setMem (s.mem.zeroNonFrozen addr size)).writeReg64 .x0 0#64).advancePC := by
                  unfold Arm64.execMadvise AsmCore.execMadvise Arm64.arm64Args Arm64.arm64Abi
                  dsimp only; rw [hx0_eq, hx1_eq, hx2_eq]
                  change Arm64.applySyscallResult s (if !isMadvBehaviorValid advice then _ else
                    if advice != AsmCore.MADV_DONTNEED && advice != AsmCore.MADV_FREE &&
                        advice != AsmCore.MADV_WIPEONFORK && !isMadvNoopHint advice then _ else _) = _
                  dsimp only [addr, rawStart, size, len] at hnf_s hm_s han_s
                  simp only [advice, hva_eq, hbvF, hadv_s, hbdF, hlen0F, hlimF, hnf_s, hm_s, han_s,
                    Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hdn]; rfl
                rw [hexec]
                exact ⟨retSyscallConc_agrees hag1 0#64, hkf1, rfl,
                  sys_guarded_vma_static (by simp) hlim hno_g
                    (fun a hout => by
                      simp only [retSyscallConc_fs_mem, psWithMemTags_fs_mem]
                      exact fastMem_perm_zeroNonFrozen_outside hout)
                    (fun a hout => zeroNonFrozen_cells_outside hout)⟩
              · have hdnF := Bool.eq_false_iff.mpr hdn
                simp only [hdnF, Bool.false_eq_true, ↓reduceIte] at hstep
                by_cases hwf : ((ps.fs.readReg32 .x2).signExtend 64 == AsmCore.MADV_WIPEONFORK) = true
                · simp only [hwf, ↓reduceIte] at hstep
                  by_cases han_f : (!ps.fs.mem.fastAllAnon (Arm64.untaggedAddr (ps.fs.readReg64 .x0))
                      (AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat)) = true
                  · simp only [han_f, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
                    have han_s : (!s.mem.allAnon addr size) = true := by rw [← hfq.2.2.2.2.2.2]; exact han_f
                    have hexec : Arm64.execMadvise s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
                      unfold Arm64.execMadvise AsmCore.execMadvise Arm64.arm64Args Arm64.arm64Abi
                      dsimp only; rw [hx0_eq, hx1_eq, hx2_eq]
                      change Arm64.applySyscallResult s (if !isMadvBehaviorValid advice then _ else
                        if advice != AsmCore.MADV_DONTNEED && advice != AsmCore.MADV_FREE &&
                            advice != AsmCore.MADV_WIPEONFORK && !isMadvNoopHint advice then _ else _) = _
                      dsimp only [addr, rawStart, size, len] at hnf_s hm_s han_s
                      simp only [advice, hva_eq, hbvF, hadv_s, hbdF, hlen0F, hlimF, hnf_s, hm_s, hdnF,
                        hnotFree, Bool.or_self, Bool.false_and, Bool.not_true, Bool.false_eq_true,
                        ↓reduceIte, hwf, han_s, Bool.true_and]; rfl
                    rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
                      sys_guarded_same_retConc ps (-AsmCore.EINVAL)⟩
                  · have han_fF := Bool.eq_false_iff.mpr han_f
                    have han_s : (!s.mem.allAnon addr size) = false := by rw [← hfq.2.2.2.2.2.2]; exact han_fF
                    simp only [han_fF, Bool.false_eq_true, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
                    have hexec : Arm64.execMadvise s = (s.writeReg64 .x0 0#64).advancePC := by
                      unfold Arm64.execMadvise AsmCore.execMadvise Arm64.arm64Args Arm64.arm64Abi
                      dsimp only; rw [hx0_eq, hx1_eq, hx2_eq]
                      change Arm64.applySyscallResult s (if !isMadvBehaviorValid advice then _ else
                        if advice != AsmCore.MADV_DONTNEED && advice != AsmCore.MADV_FREE &&
                            advice != AsmCore.MADV_WIPEONFORK && !isMadvNoopHint advice then _ else _) = _
                      dsimp only [addr, rawStart, size, len] at hnf_s hm_s han_s
                      simp only [advice, hva_eq, hbvF, hadv_s, hbdF, hlen0F, hlimF, hnf_s, hm_s, hdnF,
                        hnotFree, Bool.or_self, Bool.not_true, hwf, han_s,
                        Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rfl
                    rw [hexec]; exact ⟨retSyscallConc_agrees h 0#64, keepsFrozen_refl s.mem, rfl,
                      sys_guarded_same_retConc ps 0#64⟩
                · have hwfF := Bool.eq_false_iff.mpr hwf
                  simp only [hwfF, Bool.false_eq_true, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
                  have hexec : Arm64.execMadvise s = (s.writeReg64 .x0 0#64).advancePC := by
                    unfold Arm64.execMadvise AsmCore.execMadvise Arm64.arm64Args Arm64.arm64Abi
                    dsimp only; rw [hx0_eq, hx1_eq, hx2_eq]
                    change Arm64.applySyscallResult s (if !isMadvBehaviorValid advice then _ else
                      if advice != AsmCore.MADV_DONTNEED && advice != AsmCore.MADV_FREE &&
                          advice != AsmCore.MADV_WIPEONFORK && !isMadvNoopHint advice then _ else _) = _
                    dsimp only [addr, rawStart, size, len] at hnf_s hm_s
                    simp only [advice, hva_eq, hbvF, hadv_s, hbdF, hlen0F, hlimF, hnf_s, hm_s, hdnF,
                      hnotFree, hwfF, Bool.or_self, Bool.false_and, Bool.not_true,
                      Bool.false_eq_true, ↓reduceIte]; rfl
                  rw [hexec]; exact ⟨retSyscallConc_agrees h 0#64, keepsFrozen_refl s.mem, rfl,
                    sys_guarded_same_retConc ps 0#64⟩
    | relPtr id off =>
      rw [ht0] at hstep
      dsimp only [fastExecMadviseTag] at hstep
      cases hlu : lookupMmapRegion ps.mmaps id with
      | none => rw [hlu] at hstep; cases hstep
      | some r0 =>
        rw [hlu] at hstep
        dsimp only [fastExecMadviseRelOpt] at hstep
        by_cases hbv : (!isMadvBehaviorValid ((ps.fs.readReg32 .x2).signExtend 64)) = true
        · simp only [hbv, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
          have hexec : Arm64.execMadvise s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
            unfold Arm64.execMadvise AsmCore.execMadvise Arm64.arm64Args Arm64.arm64Abi
            dsimp only; rw [hx2_eq]
            change Arm64.applySyscallResult s (if !isMadvBehaviorValid advice then _ else _) = _
            simp only [advice, hbv, ↓reduceIte]; rfl
          rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
            sys_guarded_same_retConc ps (-AsmCore.EINVAL)⟩
        · have hbvF := Bool.eq_false_iff.mpr hbv
          simp only [hbvF, Bool.false_eq_true, ↓reduceIte] at hstep
          by_cases hadv_t : ((ps.fs.readReg32 .x2).signExtend 64 != AsmCore.MADV_DONTNEED &&
              (ps.fs.readReg32 .x2).signExtend 64 != AsmCore.MADV_WIPEONFORK &&
              !isMadvNoopHint ((ps.fs.readReg32 .x2).signExtend 64)) = true
          · simp only [hadv_t, ↓reduceIte] at hstep; cases hstep
          have hadv_fB := Bool.eq_false_iff.mpr hadv_t
          simp only [hadv_fB, Bool.false_eq_true, ↓reduceIte] at hstep
          have hnotFree : ((ps.fs.readReg32 .x2).signExtend 64 == AsmCore.MADV_FREE) = false := by
            cases hfr : ((ps.fs.readReg32 .x2).signExtend 64 == AsmCore.MADV_FREE)
            · rfl
            · exfalso
              rw [beq_iff_eq.mp hfr] at hadv_fB
              cases hadv_fB
          have hadv_s : ((ps.fs.readReg32 .x2).signExtend 64 != AsmCore.MADV_DONTNEED &&
              (ps.fs.readReg32 .x2).signExtend 64 != AsmCore.MADV_FREE &&
              (ps.fs.readReg32 .x2).signExtend 64 != AsmCore.MADV_WIPEONFORK &&
              !isMadvNoopHint ((ps.fs.readReg32 .x2).signExtend 64)) = false := by
            cases h1 : ((ps.fs.readReg32 .x2).signExtend 64 != AsmCore.MADV_DONTNEED)
            · simp []
            · cases h2 : ((ps.fs.readReg32 .x2).signExtend 64 != AsmCore.MADV_WIPEONFORK)
              · simp []
              · cases h3 : (!isMadvNoopHint ((ps.fs.readReg32 .x2).signExtend 64))
                · simp []
                · rw [h1, h2, h3] at hadv_fB; cases hadv_fB
          split at hstep
          · cases hstep
          rename_i hchk
          simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, decide_eq_false_iff_not,
            not_or, Classical.not_not] at hchk
          obtain ⟨⟨hact_ne, haddr_eq⟩, hoff_le⟩ := hchk
          have hact0 : r0.active = true := Bool.eq_true_of_ne_false hact_ne
          obtain ⟨hr0_mem, hr0_id⟩ := lookupMmapRegion_mem hlu
          subst hr0_id
          have hr0_b := h.placementOk.2.2.2.2.1 r0 hr0_mem hact0
          have hx0_real : s.readReg64 .x0 = ρ r0.id + off := by
            have := h.readReg64_agrees .x0; rw [ht0] at this; exact this.2
          have hra_toNat : (ρ r0.id + off).toNat = (ρ r0.id).toNat + off.toNat := by
            unfold Arm64.USER_VA_LIMIT at hr0_b
            rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
          have hunt : Arm64.untaggedAddr (ρ r0.id + off) = ρ r0.id + off :=
            untaggedAddr_of_le_userVa (by omega)
          have hmod_eq : (ρ r0.id + off).toNat % AsmCore.PAGE_SIZE = off.toNat % AsmCore.PAGE_SIZE := by
            rw [hra_toNat, Nat.add_mod, hr0_b.2.2.2.1, Nat.zero_add, Nat.mod_mod]
          by_cases hbd : (off.toNat % AsmCore.PAGE_SIZE != 0 ||
              !decide ((ps.fs.readReg64 .x1).toNat ≤ 2 ^ 64 - AsmCore.PAGE_SIZE)) = true
          · simp only [hbd, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
            have hexec : Arm64.execMadvise s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
              unfold Arm64.execMadvise AsmCore.execMadvise Arm64.arm64Args Arm64.arm64Abi
              dsimp only; rw [hx0_real, hx1_eq, hx2_eq, hmod_eq]
              change Arm64.applySyscallResult s (if !isMadvBehaviorValid advice then _ else
                if advice != AsmCore.MADV_DONTNEED && advice != AsmCore.MADV_FREE &&
                    advice != AsmCore.MADV_WIPEONFORK && !isMadvNoopHint advice then _ else _) = _
              simp only [advice, hbvF, hadv_s, Bool.false_eq_true, ↓reduceIte, hbd, Bool.true_or]; rfl
            rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
              sys_guarded_same_retConc ps (-AsmCore.EINVAL)⟩
          · have hbdF := Bool.eq_false_iff.mpr hbd
            simp only [hbdF, Bool.false_eq_true, ↓reduceIte] at hstep
            have hbdF_parts : (off.toNat % AsmCore.PAGE_SIZE != 0) = false ∧
                (ps.fs.readReg64 .x1).toNat ≤ 2 ^ 64 - AsmCore.PAGE_SIZE := by
              simpa only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] using hbdF
            by_cases hlen0 : ((ps.fs.readReg64 .x1).toNat == 0) = true
            · simp only [hlen0, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
              have hsz0 : AsmCore.pageAlignUp len = 0 := by
                dsimp only [len]; rw [beq_iff_eq.mp hlen0]; decide
              have hbd_s : ((ρ r0.id + off).toNat % AsmCore.PAGE_SIZE != 0 ||
                  !decide (len ≤ 2 ^ 64 - AsmCore.PAGE_SIZE) ||
                  !decide ((ρ r0.id + off).toNat + AsmCore.pageAlignUp len < 2 ^ 64)) = false := by
                rw [hmod_eq, hsz0]
                simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]
                exact ⟨hbdF_parts, by unfold Arm64.USER_VA_LIMIT at hr0_b; omega⟩
              have hexec : Arm64.execMadvise s = (s.writeReg64 .x0 0#64).advancePC := by
                unfold Arm64.execMadvise AsmCore.execMadvise Arm64.arm64Args Arm64.arm64Abi
                dsimp only; rw [hx0_real, hx1_eq, hx2_eq]
                change Arm64.applySyscallResult s (if !isMadvBehaviorValid advice then _ else
                  if advice != AsmCore.MADV_DONTNEED && advice != AsmCore.MADV_FREE &&
                      advice != AsmCore.MADV_WIPEONFORK && !isMadvNoopHint advice then _ else _) = _
                dsimp only [len] at hbd_s
                simp only [advice, hbvF, hadv_s, hbd_s, Bool.false_eq_true, ↓reduceIte, hlen0]; rfl
              rw [hexec]; exact ⟨retSyscallConc_agrees h 0#64, keepsFrozen_refl s.mem, rfl,
                sys_guarded_same_retConc ps 0#64⟩
            · have hlen0F := Bool.eq_false_iff.mpr hlen0
              simp only [hlen0F, Bool.false_eq_true, ↓reduceIte] at hstep
              let size := AsmCore.pageAlignUp len
              by_cases hle_t : (!decide (off.toNat + AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat ≤ r0.len)) = true
              · simp only [hle_t, ↓reduceIte] at hstep; cases hstep
              have hleF := Bool.eq_false_iff.mpr hle_t
              simp only [hleF, Bool.false_eq_true, ↓reduceIte] at hstep
              have hle : off.toNat + size ≤ r0.len := by simpa using hleF
              have hr0_lim := hr0_b.2.2.2.2.2
              have hlim_s : (ρ r0.id + off).toNat + size ≤ Arm64.USER_VA_LIMIT := by
                dsimp only [size, len] at hle ⊢; omega
              have hbd_s : ((ρ r0.id + off).toNat % AsmCore.PAGE_SIZE != 0 ||
                  !decide (len ≤ 2 ^ 64 - AsmCore.PAGE_SIZE) ||
                  !decide ((ρ r0.id + off).toNat + size < 2 ^ 64)) = false := by
                rw [hmod_eq]
                simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]
                exact ⟨hbdF_parts, by unfold Arm64.USER_VA_LIMIT at hlim_s; omega⟩
              have hlimF : (!decide ((ρ r0.id + off).toNat + size ≤ Arm64.USER_VA_LIMIT)) = false := by
                simp only [hlim_s, decide_true, Bool.not_true]
              by_cases hnfrz_t : (!ps.fs.mem.fastAllNonFrozen (ps.fs.readReg64 .x0)
                  (AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat)) = true
              · simp only [hnfrz_t, ↓reduceIte] at hstep; cases hstep
              have hnfrzF := Bool.eq_false_iff.mpr hnfrz_t
              simp only [hnfrzF, Bool.false_eq_true, ↓reduceIte] at hstep
              have hnfrz : ps.fs.mem.fastAllNonFrozen (r0.shadowBase + off) size = true := by
                rw [MmapRegion.shadowBase, ← haddr_eq]; simpa using hnfrzF
              have hfq := rel_subrange_fastQueries_eq h hr0_mem hact0 hle
              have hnf_s : s.mem.allPerm (fun p => !p.frozen) (ρ r0.id + off) size = true := by
                rw [← hfq.1]; exact hnfrz
              have hmp_s : s.mem.allPerm (·.mapped) (ρ r0.id + off) size = true :=
                rel_subrange_allMapped_true h hr0_mem hact0 hle
              have han_eq : ps.fs.mem.fastAllAnon (ps.fs.readReg64 .x0) size =
                  s.mem.allAnon (ρ r0.id + off) size := by
                rw [haddr_eq, ← MmapRegion.shadowBase]; exact hfq.2.2.2.2
              by_cases hdn : ((ps.fs.readReg32 .x2).signExtend 64 == AsmCore.MADV_DONTNEED) = true
              · simp only [hdn, ↓reduceIte] at hstep
                by_cases han_t : (!ps.fs.mem.fastAllAnon (ps.fs.readReg64 .x0)
                    (AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat)) = true
                · simp only [han_t, ↓reduceIte] at hstep; cases hstep
                have hanF := Bool.eq_false_iff.mpr han_t
                simp only [hanF, Bool.false_eq_true, ↓reduceIte] at hstep
                have hanT : ps.fs.mem.fastAllAnon (ps.fs.readReg64 .x0) size = true := by simpa using hanF
                have han_s : s.mem.allAnon (ρ r0.id + off) size = true := by rw [← han_eq]; exact hanT
                injection hstep with hps'; subst hps'
                obtain ⟨hag1, hkf1⟩ := agrees_rel_subrange_zero h hlu hact0 hle hnfrz
                have hexec : Arm64.execMadvise s =
                    ((s.setMem (s.mem.zeroNonFrozen (ρ r0.id + off) size)).writeReg64 .x0 0#64).advancePC := by
                  unfold Arm64.execMadvise AsmCore.execMadvise Arm64.arm64Args Arm64.arm64Abi
                  dsimp only; rw [hx0_real, hx1_eq, hx2_eq, hunt]
                  change Arm64.applySyscallResult s (if !isMadvBehaviorValid advice then _ else
                    if advice != AsmCore.MADV_DONTNEED && advice != AsmCore.MADV_FREE &&
                        advice != AsmCore.MADV_WIPEONFORK && !isMadvNoopHint advice then _ else _) = _
                  dsimp only [size, len] at hbd_s hlimF hnf_s hmp_s han_s
                  simp only [advice, hva_eq, hbvF, hadv_s, hbd_s, hlen0F, hlimF, hnf_s, hmp_s, han_s,
                    Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hdn]; rfl
                rw [hexec, haddr_eq, ← MmapRegion.shadowBase]
                have hr0_v := h.mmapsWf.1 r0 hr0_mem
                have hstride : off.toNat + size ≤ SHADOW_MMAP_STRIDE := by
                  have := hr0_v.2.2.2; dsimp only [size, len] at *; unfold MAX_MMAP_LEN SHADOW_MMAP_STRIDE at *; omega
                exact ⟨retSyscallConc_agrees hag1 0#64, hkf1, rfl,
                  sys_guarded_vma_rel h hr0_mem hact0 hle (by simp)
                    (fun a ha => by
                      have hout := not_sub_lt_shadow_of_lt_userVa ha hr0_v.1 hstride
                      simp only [retSyscallConc_fs_mem, psWithMemTags_fs_mem, MmapRegion.shadowBase]
                      exact fastMem_perm_zeroNonFrozen_outside hout)
                    (fun a hout => zeroNonFrozen_cells_outside hout)⟩
              · have hdnF := Bool.eq_false_iff.mpr hdn
                simp only [hdnF, Bool.false_eq_true, ↓reduceIte] at hstep
                by_cases hwf : ((ps.fs.readReg32 .x2).signExtend 64 == AsmCore.MADV_WIPEONFORK) = true
                · simp only [hwf, ↓reduceIte] at hstep
                  by_cases han_f : (!ps.fs.mem.fastAllAnon (ps.fs.readReg64 .x0)
                      (AsmCore.pageAlignUp (ps.fs.readReg64 .x1).toNat)) = true
                  · simp only [han_f, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
                    have han_s : (!s.mem.allAnon (ρ r0.id + off) size) = true := by rw [← han_eq]; exact han_f
                    have hexec : Arm64.execMadvise s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
                      unfold Arm64.execMadvise AsmCore.execMadvise Arm64.arm64Args Arm64.arm64Abi
                      dsimp only; rw [hx0_real, hx1_eq, hx2_eq, hunt]
                      change Arm64.applySyscallResult s (if !isMadvBehaviorValid advice then _ else
                        if advice != AsmCore.MADV_DONTNEED && advice != AsmCore.MADV_FREE &&
                            advice != AsmCore.MADV_WIPEONFORK && !isMadvNoopHint advice then _ else _) = _
                      dsimp only [size, len] at hbd_s hlimF hnf_s hmp_s han_s
                      simp only [advice, hva_eq, hbvF, hadv_s, hbd_s, hlen0F, hlimF, hnf_s, hmp_s, hdnF,
                        hnotFree, Bool.or_self, Bool.false_and, Bool.not_true, Bool.false_eq_true,
                        ↓reduceIte, hwf, han_s, Bool.true_and]; rfl
                    rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
                      sys_guarded_same_retConc ps (-AsmCore.EINVAL)⟩
                  · have han_fF := Bool.eq_false_iff.mpr han_f
                    have han_s : (!s.mem.allAnon (ρ r0.id + off) size) = false := by rw [← han_eq]; exact han_fF
                    simp only [han_fF, Bool.false_eq_true, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
                    have hexec : Arm64.execMadvise s = (s.writeReg64 .x0 0#64).advancePC := by
                      unfold Arm64.execMadvise AsmCore.execMadvise Arm64.arm64Args Arm64.arm64Abi
                      dsimp only; rw [hx0_real, hx1_eq, hx2_eq, hunt]
                      change Arm64.applySyscallResult s (if !isMadvBehaviorValid advice then _ else
                        if advice != AsmCore.MADV_DONTNEED && advice != AsmCore.MADV_FREE &&
                            advice != AsmCore.MADV_WIPEONFORK && !isMadvNoopHint advice then _ else _) = _
                      dsimp only [size, len] at hbd_s hlimF hnf_s hmp_s han_s
                      simp only [advice, hva_eq, hbvF, hadv_s, hbd_s, hlen0F, hlimF, hnf_s, hmp_s, hdnF,
                        hnotFree, Bool.or_self, Bool.not_true, hwf, han_s,
                        Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rfl
                    rw [hexec]; exact ⟨retSyscallConc_agrees h 0#64, keepsFrozen_refl s.mem, rfl,
                      sys_guarded_same_retConc ps 0#64⟩
                · have hwfF := Bool.eq_false_iff.mpr hwf
                  simp only [hwfF, Bool.false_eq_true, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
                  have hexec : Arm64.execMadvise s = (s.writeReg64 .x0 0#64).advancePC := by
                    unfold Arm64.execMadvise AsmCore.execMadvise Arm64.arm64Args Arm64.arm64Abi
                    dsimp only; rw [hx0_real, hx1_eq, hx2_eq, hunt]
                    change Arm64.applySyscallResult s (if !isMadvBehaviorValid advice then _ else
                      if advice != AsmCore.MADV_DONTNEED && advice != AsmCore.MADV_FREE &&
                          advice != AsmCore.MADV_WIPEONFORK && !isMadvNoopHint advice then _ else _) = _
                    dsimp only [size, len] at hbd_s hlimF hnf_s hmp_s
                    simp only [advice, hva_eq, hbvF, hadv_s, hbd_s, hlen0F, hlimF, hnf_s, hmp_s, hdnF,
                      hnotFree, hwfF, Bool.or_self, Bool.false_and, Bool.not_true,
                      Bool.false_eq_true, ↓reduceIte]; rfl
                  rw [hexec]; exact ⟨retSyscallConc_agrees h 0#64, keepsFrozen_refl s.mem, rfl,
                    sys_guarded_same_retConc ps 0#64⟩
  · cases hstep

/-! ### 7.2 File-System & Stream I/O Syscall Soundness -/

private theorem checkBufAccessOk_sound {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} (h : ps.Agrees ρ s)
    {bufAddr actualBuf : BitVec 64} {bufTag : RegTag} {count : Nat} {ok : Bool}
    (htag : bufTag.agrees ρ bufAddr actualBuf)
    (hchk : checkBufAccessOk ps bufAddr bufTag count = some ok) :
    (ok = true → actualBuf.toNat + count ≤ Arm64.USER_VA_LIMIT) ∧
    (ok = false → actualBuf.toNat + count > Arm64.USER_VA_LIMIT) := by
  unfold checkBufAccessOk at hchk
  cases hres : ps.resolvePtr bufAddr bufTag count with
  | some ra =>
    rw [hres] at hchk
    dsimp only at hchk
    injection hchk with hok; subst hok
    obtain ⟨_, hre, hval⟩ := ps.resolvePtr_sound hres htag
    have hle := resolvedAddr_realEa_add_le_userVaLimit h hval
    rw [hre] at hle
    exact ⟨fun _ => hle, fun hc => nomatch hc⟩
  | none =>
    rw [hres] at hchk
    dsimp only at hchk
    split at hchk
    · rename_i hcond
      injection hchk with hok; subst hok
      simp only [Bool.and_eq_true, regTag_isConc_iff, decide_eq_true_eq] at hcond
      obtain ⟨hconc, hgt⟩ := hcond
      rw [hconc] at htag
      have heq : actualBuf = bufAddr := htag
      rw [heq]
      exact ⟨(fun hc => nomatch hc), fun _ => hgt⟩
    · cases hchk

private theorem writeBytesConcrete?_addr_le_userVaLimit {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State} (h : ps.Agrees ρ s)
    {addr actualAddr : BitVec 64} {tag : RegTag} {bs : List (BitVec 8)}
    (htag : tag.agrees ρ addr actualAddr)
    (hw : ps.writeBytesConcrete? addr tag bs = some ps') :
    actualAddr.toNat + bs.length ≤ Arm64.USER_VA_LIMIT := by
  unfold Arm64PartialFastState.writeBytesConcrete? at hw
  cases hres : ps.resolvePtr addr tag bs.length with
  | none => rw [hres] at hw; cases hw
  | some ra =>
    obtain ⟨_, hre, hval⟩ := ps.resolvePtr_sound hres htag
    have hle := resolvedAddr_realEa_add_le_userVaLimit h hval
    rwa [hre] at hle

private theorem fastExecReadPartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    (hstep : fastExecReadPartial ps = some ps') :
    ps'.Agrees ρ (Arm64.execRead s) ∧
      s.mem.KeepsFrozen (Arm64.execRead s).mem ∧
      (Arm64.execRead s).tpidrEl0 = s.tpidrEl0 ∧
      ps'.guardedStatic = ps.guardedStatic ∧
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem (Arm64.execRead s).mem) := by
  unfold fastExecReadPartial at hstep
  split at hstep
  · cases hstep
  rename_i htags_f
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or] at htags_f
  obtain ⟨ht0_ne, ht2⟩ := htags_f
  have ht0 : regTagLow32Conc (ps.getGprTag .x0) = true := Bool.eq_true_of_ne_false ht0_ne
  have hx0_eq : (s.readReg64 .x0).truncate 32 = ps.fs.readReg32 .x0 :=
    readReg32_eq_of_low32Conc h ht0
  have hx2_eq : s.readReg64 .x2 = ps.fs.readReg64 .x2 := by
    have := h.readReg64_agrees .x2; rwa [regTag_eq_conc_of_isConc_ne_false ht2] at this
  have hx1_ag : (ps.getGprTag .x1).agrees ρ (ps.fs.readReg64 .x1) (s.readReg64 .x1) :=
    h.readReg64_agrees .x1
  have hva_eq : (BitVec.ofNat 64 Arm64.USER_VA_LIMIT).toNat = Arm64.USER_VA_LIMIT := by decide
  dsimp only at hstep
  by_cases hslt : (ps.fs.readReg32 .x0).slt 0#32 = true
  · simp only [hslt, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
    have hexec : Arm64.execRead s = (s.writeReg64 .x0 (-AsmCore.EBADF)).advancePC := by
      unfold Arm64.execRead AsmCore.execRead AsmCore.execReadCommon Arm64.arm64Args Arm64.arm64Abi
      dsimp only; rw [hx0_eq, hslt]; rfl
    rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EBADF), keepsFrozen_refl s.mem, rfl,
      sys_guarded_same_retConc ps (-AsmCore.EBADF)⟩
  · have hsltF := Bool.eq_false_iff.mpr hslt
    simp only [hsltF, Bool.false_eq_true, ↓reduceIte] at hstep
    have hfd_eq : s.os.fs.fds ((ps.fs.readReg32 .x0).zeroExtend 64) =
        ps.fs.fs.getFd ((ps.fs.readReg32 .x0).zeroExtend 64) :=
      (FastFs.getFd_agrees h.fs _).symm
    cases hfd : ps.fs.fs.getFd ((ps.fs.readReg32 .x0).zeroExtend 64) with
    | none =>
      rw [hfd] at hstep; dsimp only [fastExecReadFdOpt] at hstep
      by_cases hlt3 : ((ps.fs.readReg32 .x0).zeroExtend 64) < 3#64
      · simp only [hlt3, ↓reduceIte] at hstep; cases hstep
      · simp only [hlt3, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
        have hexec : Arm64.execRead s = (s.writeReg64 .x0 (-AsmCore.EBADF)).advancePC := by
          unfold Arm64.execRead AsmCore.execRead AsmCore.execReadCommon Arm64.arm64Args Arm64.arm64Abi
          dsimp only; rw [hx0_eq, hsltF, hfd_eq, hfd]
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hlt3]; rfl
        rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EBADF), keepsFrozen_refl s.mem, rfl,
          sys_guarded_same_retConc ps (-AsmCore.EBADF)⟩
    | some desc =>
      rw [hfd] at hstep; dsimp only [fastExecReadFdOpt, fastExecReadDesc] at hstep
      by_cases hdir : (desc.kind == .localDir) = true
      · simp only [hdir, ↓reduceIte] at hstep
        by_cases hcr : (!desc.accMode.canRead) = true
        · simp only [hcr, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
          have hexec : Arm64.execRead s = (s.writeReg64 .x0 (-AsmCore.EBADF)).advancePC := by
            unfold Arm64.execRead AsmCore.execRead AsmCore.execReadCommon Arm64.arm64Args Arm64.arm64Abi
            dsimp only; rw [hx0_eq, hsltF, hfd_eq, hfd]
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
              Bool.true_and, hdir, hcr]; rfl
          rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EBADF), keepsFrozen_refl s.mem, rfl,
            sys_guarded_same_retConc ps (-AsmCore.EBADF)⟩
        · have hcrF := Bool.eq_false_iff.mpr hcr
          simp only [hcrF, Bool.false_eq_true, ↓reduceIte] at hstep
          cases hchk : checkBufAccessOk ps (ps.fs.readReg64 .x1) (ps.getGprTag .x1) (ps.fs.readReg64 .x2).toNat with
          | none => rw [hchk] at hstep; cases hstep
          | some ok =>
            rw [hchk] at hstep; dsimp only at hstep
            obtain ⟨hokT, hokF⟩ := checkBufAccessOk_sound h hx1_ag hchk
            cases ok with
            | false =>
              simp only [Bool.not_false, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
              have hgt := hokF rfl
              have hexec : Arm64.execRead s = (s.writeReg64 .x0 AsmCore.EFAULT_RET).advancePC := by
                unfold Arm64.execRead AsmCore.execRead AsmCore.execReadCommon Arm64.arm64Args Arm64.arm64Abi
                dsimp only; rw [hx0_eq, hx2_eq, hsltF, hfd_eq, hfd]
                simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                  Bool.true_and, hdir, hcrF, hva_eq, hgt]; rfl
              rw [hexec]; exact ⟨retSyscallConc_agrees h AsmCore.EFAULT_RET, keepsFrozen_refl s.mem, rfl,
                sys_guarded_same_retConc ps AsmCore.EFAULT_RET⟩
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
              have hle := hokT rfl
              have hngt : ¬ ((s.readReg64 .x1).toNat + (ps.fs.readReg64 .x2).toNat > Arm64.USER_VA_LIMIT) := by omega
              by_cases hlfs : decide (desc.offset + (ps.fs.readReg64 .x2).toNat > AsmCore.MAX_LFS_FILESIZE) = true
              · simp only [hlfs, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
                have hexec : Arm64.execRead s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
                  unfold Arm64.execRead AsmCore.execRead AsmCore.execReadCommon Arm64.arm64Args Arm64.arm64Abi
                  dsimp only; rw [hx0_eq, hx2_eq, hsltF, hfd_eq, hfd]
                  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                    Bool.true_and, hdir, hcrF, hva_eq, hngt, hlfs]; rfl
                rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
                  sys_guarded_same_retConc ps (-AsmCore.EINVAL)⟩
              · have hlfsF := Bool.eq_false_iff.mpr hlfs
                simp only [hlfsF, Bool.false_eq_true, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
                have hexec : Arm64.execRead s = (s.writeReg64 .x0 (-AsmCore.EISDIR)).advancePC := by
                  unfold Arm64.execRead AsmCore.execRead AsmCore.execReadCommon Arm64.arm64Args Arm64.arm64Abi
                  dsimp only; rw [hx0_eq, hx2_eq, hsltF, hfd_eq, hfd]
                  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                    Bool.true_and, hdir, hcrF, hva_eq, hngt, hlfsF]; rfl
                rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EISDIR), keepsFrozen_refl s.mem, rfl,
                  sys_guarded_same_retConc ps (-AsmCore.EISDIR)⟩
      · have hdirF := Bool.eq_false_iff.mpr hdir
        simp only [hdirF, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hkind : (!(desc.kind == .localFile || desc.kind == .stdio)) = true
        · simp only [hkind, ↓reduceIte] at hstep; cases hstep
        have hkindF := Bool.eq_false_iff.mpr hkind
        simp only [hkindF, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hcr : (!desc.accMode.canRead) = true
        · simp only [hcr, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
          have hexec : Arm64.execRead s = (s.writeReg64 .x0 (-AsmCore.EBADF)).advancePC := by
            unfold Arm64.execRead AsmCore.execRead AsmCore.execReadCommon Arm64.arm64Args Arm64.arm64Abi
            dsimp only; rw [hx0_eq, hsltF, hfd_eq, hfd]
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
              Bool.true_and, hdirF, hkindF, hcr]; rfl
          rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EBADF), keepsFrozen_refl s.mem, rfl,
            sys_guarded_same_retConc ps (-AsmCore.EBADF)⟩
        · have hcrF := Bool.eq_false_iff.mpr hcr
          simp only [hcrF, Bool.false_eq_true, ↓reduceIte] at hstep
          cases hchk : checkBufAccessOk ps (ps.fs.readReg64 .x1) (ps.getGprTag .x1) (ps.fs.readReg64 .x2).toNat with
          | none => rw [hchk] at hstep; cases hstep
          | some ok =>
            rw [hchk] at hstep; dsimp only at hstep
            obtain ⟨hokT, hokF⟩ := checkBufAccessOk_sound h hx1_ag hchk
            cases ok with
            | false =>
              simp only [Bool.not_false, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
              have hgt : decide ((s.readReg64 .x1).toNat + (ps.fs.readReg64 .x2).toNat > Arm64.USER_VA_LIMIT) = true :=
                decide_eq_true (hokF rfl)
              have hexec : Arm64.execRead s = (s.writeReg64 .x0 AsmCore.EFAULT_RET).advancePC := by
                unfold Arm64.execRead AsmCore.execRead AsmCore.execReadCommon Arm64.arm64Args Arm64.arm64Abi
                dsimp only; rw [hx0_eq, hx2_eq, hsltF, hfd_eq, hfd]
                simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                  Bool.true_and, hdirF, hkindF, hcrF, hva_eq, hgt]; rfl
              rw [hexec]; exact ⟨retSyscallConc_agrees h AsmCore.EFAULT_RET, keepsFrozen_refl s.mem, rfl,
                sys_guarded_same_retConc ps AsmCore.EFAULT_RET⟩
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
              have hle := hokT rfl
              have hngt : decide ((s.readReg64 .x1).toNat + (ps.fs.readReg64 .x2).toNat > Arm64.USER_VA_LIMIT) = false :=
                decide_eq_false (by omega)
              by_cases hstd : (desc.kind == .stdio) = true
              · simp only [hstd, ↓reduceIte] at hstep
                have hst_eq : s.os.fs.stdin = ps.fs.fs.stdin := h.fs.2.1.symm
                have hpos_eq : s.os.fs.stdinPos = ps.fs.fs.stdinPos := (FastFs.stdinPos_agrees h.fs).symm
                have hq_nil : s.os.fs.stdinQueue = [] := FastFs.stdinQueue_eq_nil h.fs
                by_cases hemp : ((ps.fs.fs.stdin.drop ps.fs.fs.stdinPos).isEmpty &&
                    decide (min (ps.fs.readReg64 .x2).toNat AsmCore.MAX_RW_COUNT > 0)) = true
                · simp only [hemp, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
                  have hexec : Arm64.execRead s = (s.writeReg64 .x0 0#64).advancePC := by
                    unfold Arm64.execRead AsmCore.execRead AsmCore.execReadCommon Arm64.arm64Args Arm64.arm64Abi
                    dsimp only; rw [hx0_eq, hx2_eq, hsltF, hfd_eq, hfd]
                    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                      Bool.true_and, hdirF, hkindF, hcrF, hva_eq, hngt]
                    simp only [hstd, ↓reduceIte, hst_eq, hpos_eq, hemp, hq_nil]; rfl
                  rw [hexec]; exact ⟨retSyscallConc_agrees h 0#64, keepsFrozen_refl s.mem, rfl,
                    sys_guarded_same_retConc ps 0#64⟩
                · have hempF := Bool.eq_false_iff.mpr hemp
                  simp only [hempF, Bool.false_eq_true, ↓reduceIte] at hstep
                  let chunk := (ps.fs.fs.stdin.drop ps.fs.fs.stdinPos).take
                    (min (ps.fs.readReg64 .x2).toNat AsmCore.MAX_RW_COUNT)
                  cases hw : ps.writeBytesConcrete? (ps.fs.readReg64 .x1) (ps.getGprTag .x1) chunk with
                  | none => rw [hw] at hstep; cases hstep
                  | some ps1 =>
                    rw [hw] at hstep; dsimp only at hstep
                    injection hstep with hps'; subst hps'
                    obtain ⟨hcw, hkf1, hag1⟩ := ps.writeBytesConcrete?_sound h hx1_ag hw
                    obtain ⟨hgs1, hperm1, hgp1⟩ := ps.writeBytesConcrete?_guarded h hx1_ag hw
                    let newPos := ps.fs.fs.stdinPos + chunk.length
                    have hfs1 := FastFs.setStdinPos_agrees hag1.fs newPos
                    have hfs' := FastFs.setFd_agrees hfs1 ((ps.fs.readReg32 .x0).zeroExtend 64)
                      (some { desc with offset := newPos })
                    have hag2 := psWithFs_agrees hag1 hfs'
                    have hag3 := psAppendTrace_agrees hag2 (AsmCore.TraceEvent.ofStdinBytes chunk)
                    have hag4 := retSyscallConc_agrees hag3 (BitVec.ofNat 64 chunk.length)
                    have hexec : Arm64.execRead s =
                        ((((s.setMem (s.mem.writeBytes (s.readReg64 .x1) chunk)).setFs
                          ({ s.os.fs with stdinPos := newPos }.setFd ((ps.fs.readReg32 .x0).zeroExtend 64)
                            (some { desc with offset := newPos }))).appendTrace
                          (AsmCore.TraceEvent.ofStdinBytes chunk)).writeReg64
                          .x0 (BitVec.ofNat 64 chunk.length)).advancePC := by
                      unfold Arm64.execRead AsmCore.execRead AsmCore.execReadCommon Arm64.arm64Args Arm64.arm64Abi
                      dsimp only; rw [hx0_eq, hx2_eq, hsltF, hfd_eq, hfd]
                      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                        Bool.true_and, hdirF, hkindF, hcrF, hva_eq, hngt]
                      simp only [hstd, ↓reduceIte, hst_eq, hpos_eq, hempF, Bool.false_eq_true]
                      dsimp only [chunk] at hcw ⊢
                      simp only [hcw, ↓reduceIte]; rfl
                    rw [hexec]
                    exact ⟨hag4, hkf1, rfl,
                      sys_guarded_write_post hgs1 hperm1 hgp1
                        (retSyscallConc_guardedStatic _ _)
                        ((retSyscallConc_fs_mem _ _).trans ((psAppendTrace_fs_mem _ _).trans (psWithFs_fs_mem ps1 _)))⟩
              · have hstdF := Bool.eq_false_iff.mpr hstd
                simp only [hstdF, Bool.false_eq_true, ↓reduceIte] at hstep
                by_cases hlfs : decide (desc.offset + (ps.fs.readReg64 .x2).toNat > AsmCore.MAX_LFS_FILESIZE) = true
                · simp only [hlfs, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
                  have hexec : Arm64.execRead s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
                    unfold Arm64.execRead AsmCore.execRead AsmCore.execReadCommon Arm64.arm64Args Arm64.arm64Abi
                    dsimp only; rw [hx0_eq, hx2_eq, hsltF, hfd_eq, hfd]
                    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                      Bool.true_and, hdirF, hkindF, hcrF, hva_eq, hngt]
                    simp only [hstdF, Bool.false_eq_true, ↓reduceIte, hlfs]; rfl
                  rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
                    sys_guarded_same_retConc ps (-AsmCore.EINVAL)⟩
                · have hlfsF := Bool.eq_false_iff.mpr hlfs
                  simp only [hlfsF, Bool.false_eq_true, ↓reduceIte] at hstep
                  have hfbytes := FastFs.fdBytes_agrees h.fs desc
                  cases hw : ps.writeBytesConcrete? (ps.fs.readReg64 .x1) (ps.getGprTag .x1)
                      (((ps.fs.fs.fdBytes desc).drop desc.offset).take
                        (min (ps.fs.readReg64 .x2).toNat AsmCore.MAX_RW_COUNT)) with
                  | none => rw [hw] at hstep; cases hstep
                  | some ps1 =>
                    rw [hw] at hstep; dsimp only at hstep
                    injection hstep with hps'; subst hps'
                    obtain ⟨hcw, hkf1, hag1⟩ := ps.writeBytesConcrete?_sound h hx1_ag hw
                    obtain ⟨hgs1, hperm1, hgp1⟩ := ps.writeBytesConcrete?_guarded h hx1_ag hw
                    have hfs' : (ps1.fs.fs.setFd ((ps.fs.readReg32 .x0).zeroExtend 64)
                        (some { desc with offset := desc.offset +
                          (((ps.fs.fs.fdBytes desc).drop desc.offset).take
                            (min (ps.fs.readReg64 .x2).toNat AsmCore.MAX_RW_COUNT)).length })).Agrees
                        (s.os.fs.setFd ((ps.fs.readReg32 .x0).zeroExtend 64)
                          (some { desc with offset := desc.offset +
                            (((s.os.fs.fdBytes desc).drop desc.offset).take
                              (min (ps.fs.readReg64 .x2).toNat AsmCore.MAX_RW_COUNT)).length })) := by
                      rw [← hfbytes]
                      exact FastFs.setFd_agrees hag1.fs _ _
                    have hag2 := psWithFs_agrees hag1 hfs'
                    have hag3 := retSyscallConc_agrees hag2 (BitVec.ofNat 64
                      (((ps.fs.fs.fdBytes desc).drop desc.offset).take
                        (min (ps.fs.readReg64 .x2).toNat AsmCore.MAX_RW_COUNT)).length)
                    have hexec : Arm64.execRead s =
                        ((((s.setMem (s.mem.writeBytes (s.readReg64 .x1)
                            (((ps.fs.fs.fdBytes desc).drop desc.offset).take
                              (min (ps.fs.readReg64 .x2).toNat AsmCore.MAX_RW_COUNT)))).setFs
                          (s.os.fs.setFd ((ps.fs.readReg32 .x0).zeroExtend 64)
                            (some { desc with offset := desc.offset +
                              (((s.os.fs.fdBytes desc).drop desc.offset).take
                                (min (ps.fs.readReg64 .x2).toNat AsmCore.MAX_RW_COUNT)).length }))).writeReg64
                          .x0 (BitVec.ofNat 64 (((ps.fs.fs.fdBytes desc).drop desc.offset).take
                            (min (ps.fs.readReg64 .x2).toNat AsmCore.MAX_RW_COUNT)).length)).advancePC) := by
                      unfold Arm64.execRead AsmCore.execRead AsmCore.execReadCommon Arm64.arm64Args Arm64.arm64Abi
                      dsimp only; rw [hx0_eq, hx2_eq, hsltF, hfd_eq, hfd]
                      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                        Bool.true_and, hdirF, hkindF, hcrF, hva_eq, hngt]
                      simp only [hstdF, Bool.false_eq_true, ↓reduceIte, hlfsF, ← hfbytes, hcw]
                      rfl
                    rw [hexec]
                    exact ⟨hag3, hkf1, rfl,
                      sys_guarded_write_post hgs1 hperm1 hgp1
                        (retSyscallConc_guardedStatic (psWithFs ps1 _) _)
                        ((retSyscallConc_fs_mem (psWithFs ps1 _) _).trans (psWithFs_fs_mem ps1 _))⟩

private theorem fastExecWriteArgs_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State} (h : ps.Agrees ρ s)
    {rawFd : BitVec 32} {bufAddr actualBuf count : BitVec 64} {bufTag : RegTag}
    {args : AsmCore.SyscallArgs}
    (ha0 : args.a0.truncate 32 = rawFd)
    (ha1 : args.a1 = actualBuf)
    (ha2 : args.a2 = count)
    (hbuf : bufTag.agrees ρ bufAddr actualBuf)
    (hstep : fastExecWriteArgs ps rawFd bufAddr bufTag count = some ps') :
    let res := AsmCore.execWrite Arm64.arm64Abi args s.mem s.os
    ps'.Agrees ρ (Arm64.applySyscallResult s res) ∧
      s.mem.KeepsFrozen (Arm64.applySyscallResult s res).mem ∧
      (Arm64.applySyscallResult s res).tpidrEl0 = s.tpidrEl0 ∧
      ps'.guardedStatic = ps.guardedStatic ∧
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps' ∧
        GuardedPreserved ps.guardedStatic s.mem (Arm64.applySyscallResult s res).mem) := by
  have hva_eq : (BitVec.ofNat 64 Arm64.USER_VA_LIMIT).toNat = Arm64.USER_VA_LIMIT := by decide
  unfold fastExecWriteArgs at hstep
  by_cases hslt : rawFd.slt 0#32 = true
  · simp only [hslt, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
    have hres : AsmCore.execWrite Arm64.arm64Abi args s.mem s.os =
        AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.EBADF) := by
      unfold AsmCore.execWrite; dsimp only; rw [ha0, hslt]; rfl
    dsimp only; rw [hres, applySyscallResult_retVal_same_eq]
    exact ⟨retSyscallConc_agrees h (-AsmCore.EBADF), keepsFrozen_refl s.mem, rfl,
      sys_guarded_same_retConc ps (-AsmCore.EBADF)⟩
  · have hsltF := Bool.eq_false_iff.mpr hslt
    simp only [hsltF, Bool.false_eq_true, ↓reduceIte] at hstep
    have hfd_eq : s.os.fs.fds (rawFd.zeroExtend 64) = ps.fs.fs.getFd (rawFd.zeroExtend 64) :=
      (FastFs.getFd_agrees h.fs _).symm
    cases hfd : ps.fs.fs.getFd (rawFd.zeroExtend 64) with
    | none =>
      rw [hfd] at hstep; dsimp only [fastExecWriteFdOpt] at hstep
      by_cases hlt3 : (rawFd.zeroExtend 64) < 3#64
      · simp only [hlt3, ↓reduceIte] at hstep; cases hstep
      · simp only [hlt3, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
        have hres : AsmCore.execWrite Arm64.arm64Abi args s.mem s.os =
            AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.EBADF) := by
          unfold AsmCore.execWrite Arm64.arm64Abi; dsimp only; rw [ha0, hsltF, hfd_eq, hfd]
          simp only [Bool.false_eq_true, ↓reduceIte, hlt3, decide_false, Bool.false_and]
        dsimp only; rw [hres, applySyscallResult_retVal_same_eq]
        exact ⟨retSyscallConc_agrees h (-AsmCore.EBADF), keepsFrozen_refl s.mem, rfl,
          sys_guarded_same_retConc ps (-AsmCore.EBADF)⟩
    | some desc =>
      rw [hfd] at hstep; dsimp only [fastExecWriteFdOpt, fastExecWriteDesc] at hstep
      by_cases hstd : ((rawFd.zeroExtend 64 == 1#64 || rawFd.zeroExtend 64 == 2#64) && desc.kind == .stdio) = true
      · simp only [hstd, ↓reduceIte] at hstep
        by_cases hcw : (!desc.accMode.canWrite) = true
        · simp only [hcw, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
          have hres : AsmCore.execWrite Arm64.arm64Abi args s.mem s.os =
              AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.EBADF) := by
            unfold AsmCore.execWrite Arm64.arm64Abi; dsimp only; rw [ha0, hsltF, hfd_eq, hfd]
            simp only [Bool.false_eq_true, ↓reduceIte, hstd, hcw]
          dsimp only; rw [hres, applySyscallResult_retVal_same_eq]
          exact ⟨retSyscallConc_agrees h (-AsmCore.EBADF), keepsFrozen_refl s.mem, rfl,
            sys_guarded_same_retConc ps (-AsmCore.EBADF)⟩
        · have hcwF := Bool.eq_false_iff.mpr hcw
          simp only [hcwF, Bool.false_eq_true, ↓reduceIte] at hstep
          cases hchk : checkBufAccessOk ps bufAddr bufTag count.toNat with
          | none => rw [hchk] at hstep; cases hstep
          | some ok =>
            rw [hchk] at hstep; dsimp only at hstep
            obtain ⟨hokT, hokF⟩ := checkBufAccessOk_sound h hbuf hchk
            cases ok with
            | false =>
              simp only [Bool.not_false, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
              have hgt : decide (actualBuf.toNat + count.toNat > Arm64.USER_VA_LIMIT) = true :=
                decide_eq_true (hokF rfl)
              have hres : AsmCore.execWrite Arm64.arm64Abi args s.mem s.os =
                  AsmCore.SyscallResult.retVal s.mem s.os AsmCore.EFAULT_RET := by
                unfold AsmCore.execWrite Arm64.arm64Abi; dsimp only; rw [ha0, ha1, ha2, hsltF, hfd_eq, hfd]
                simp only [Bool.false_eq_true, ↓reduceIte, hstd, hcwF, FastFs.isStdioClosed_eq_false h.fs, hva_eq, hgt]
              dsimp only; rw [hres, applySyscallResult_retVal_same_eq]
              exact ⟨retSyscallConc_agrees h AsmCore.EFAULT_RET, keepsFrozen_refl s.mem, rfl,
                sys_guarded_same_retConc ps AsmCore.EFAULT_RET⟩
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
              have hle := hokT rfl
              have hngt : decide (actualBuf.toNat + count.toNat > Arm64.USER_VA_LIMIT) = false :=
                decide_eq_false (by omega)
              by_cases hcnt0 : (count == 0#64) = true
              · simp only [hcnt0, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
                have hres : AsmCore.execWrite Arm64.arm64Abi args s.mem s.os =
                    AsmCore.SyscallResult.retVal s.mem s.os 0#64 := by
                  unfold AsmCore.execWrite Arm64.arm64Abi; dsimp only; rw [ha0, ha1, ha2, hsltF, hfd_eq, hfd]
                  simp only [Bool.false_eq_true, ↓reduceIte, hstd, hcwF, FastFs.isStdioClosed_eq_false h.fs, hva_eq, hngt, hcnt0]
                dsimp only; rw [hres, applySyscallResult_retVal_same_eq]
                exact ⟨retSyscallConc_agrees h 0#64, keepsFrozen_refl s.mem, rfl,
                  sys_guarded_same_retConc ps 0#64⟩
              · have hcnt0F := Bool.eq_false_iff.mpr hcnt0
                simp only [hcnt0F, Bool.false_eq_true, ↓reduceIte] at hstep
                cases hrd : ps.readBytesConcrete? bufAddr bufTag (min count.toNat AsmCore.MAX_RW_COUNT) with
                | none => rw [hrd] at hstep; cases hstep
                | some data =>
                  rw [hrd] at hstep; dsimp only at hstep
                  injection hstep with hps'; subst hps'
                  obtain ⟨hcr, hbytes⟩ := ps.readBytesConcrete?_sound h hbuf hrd
                  have hres : AsmCore.execWrite Arm64.arm64Abi args s.mem s.os =
                      AsmCore.SyscallResult.retVal s.mem
                        (s.os.appendTrace (AsmCore.TraceEvent.ofBytes (AsmCore.OutputStream.ofFd (rawFd.zeroExtend 64)) data))
                        (BitVec.ofNat 64 (min count.toNat AsmCore.MAX_RW_COUNT)) := by
                    unfold AsmCore.execWrite Arm64.arm64Abi; dsimp only; rw [ha0, ha1, ha2, hsltF, hfd_eq, hfd]
                    simp only [Bool.false_eq_true, ↓reduceIte, hstd, hcwF, FastFs.isStdioClosed_eq_false h.fs, hva_eq, hngt, hcnt0F, hcr, hbytes]
                  dsimp only; rw [hres]
                  exact ⟨retSyscallConc_agrees (psAppendTrace_agrees h _) _, keepsFrozen_refl s.mem, rfl,
                    sys_guarded_same (by simp) (by simp)⟩
      · have hstdF := Bool.eq_false_iff.mpr hstd
        simp only [hstdF, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hdir : (desc.kind == .localDir) = true
        · simp only [hdir, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
          have hres : AsmCore.execWrite Arm64.arm64Abi args s.mem s.os =
              AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.EBADF) := by
            unfold AsmCore.execWrite Arm64.arm64Abi; dsimp only; rw [ha0, hsltF, hfd_eq, hfd]
            simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hdir]
          dsimp only; rw [hres, applySyscallResult_retVal_same_eq]
          exact ⟨retSyscallConc_agrees h (-AsmCore.EBADF), keepsFrozen_refl s.mem, rfl,
            sys_guarded_same_retConc ps (-AsmCore.EBADF)⟩
        · have hdirF := Bool.eq_false_iff.mpr hdir
          simp only [hdirF, Bool.false_eq_true, ↓reduceIte] at hstep
          by_cases hnf : (desc.kind != .localFile) = true
          · simp only [hnf, ↓reduceIte] at hstep; cases hstep
          have hnfF := Bool.eq_false_iff.mpr hnf
          simp only [hnfF, Bool.false_eq_true, ↓reduceIte] at hstep
          by_cases hcw : (!desc.accMode.canWrite) = true
          · simp only [hcw, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
            have hres : AsmCore.execWrite Arm64.arm64Abi args s.mem s.os =
                AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.EBADF) := by
              unfold AsmCore.execWrite Arm64.arm64Abi; dsimp only; rw [ha0, hsltF, hfd_eq, hfd]
              simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hdirF, hnfF, hcw]
            dsimp only; rw [hres, applySyscallResult_retVal_same_eq]
            exact ⟨retSyscallConc_agrees h (-AsmCore.EBADF), keepsFrozen_refl s.mem, rfl,
              sys_guarded_same_retConc ps (-AsmCore.EBADF)⟩
          · have hcwF := Bool.eq_false_iff.mpr hcw
            simp only [hcwF, Bool.false_eq_true, ↓reduceIte] at hstep
            cases hchk : checkBufAccessOk ps bufAddr bufTag count.toNat with
            | none => rw [hchk] at hstep; cases hstep
            | some ok =>
              rw [hchk] at hstep; dsimp only at hstep
              obtain ⟨hokT, hokF⟩ := checkBufAccessOk_sound h hbuf hchk
              cases ok with
              | false =>
                simp only [Bool.not_false, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
                have hgt : decide (actualBuf.toNat + count.toNat > Arm64.USER_VA_LIMIT) = true :=
                  decide_eq_true (hokF rfl)
                have hres : AsmCore.execWrite Arm64.arm64Abi args s.mem s.os =
                    AsmCore.SyscallResult.retVal s.mem s.os AsmCore.EFAULT_RET := by
                  unfold AsmCore.execWrite Arm64.arm64Abi; dsimp only; rw [ha0, ha1, ha2, hsltF, hfd_eq, hfd]
                  simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hdirF, hnfF, hcwF, hva_eq, hgt]
                dsimp only; rw [hres, applySyscallResult_retVal_same_eq]
                exact ⟨retSyscallConc_agrees h AsmCore.EFAULT_RET, keepsFrozen_refl s.mem, rfl,
                  sys_guarded_same_retConc ps AsmCore.EFAULT_RET⟩
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
                have hle := hokT rfl
                have hngt : decide (actualBuf.toNat + count.toNat > Arm64.USER_VA_LIMIT) = false :=
                  decide_eq_false (by omega)
                by_cases hlfs : decide (desc.offset + count.toNat > AsmCore.MAX_LFS_FILESIZE) = true
                · simp only [hlfs, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
                  have hlfsP : desc.offset + count.toNat > AsmCore.MAX_LFS_FILESIZE := of_decide_eq_true hlfs
                  have hres : AsmCore.execWrite Arm64.arm64Abi args s.mem s.os =
                      AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.EINVAL) := by
                    unfold AsmCore.execWrite Arm64.arm64Abi; dsimp only; rw [ha0, ha1, ha2, hsltF, hfd_eq, hfd]
                    simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hdirF, hnfF, hcwF, hva_eq, hngt, hlfsP]
                  dsimp only; rw [hres, applySyscallResult_retVal_same_eq]
                  exact ⟨retSyscallConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
                    sys_guarded_same_retConc ps (-AsmCore.EINVAL)⟩
                · have hlfsF := Bool.eq_false_iff.mpr hlfs
                  have hlfsNP : ¬ (desc.offset + count.toNat > AsmCore.MAX_LFS_FILESIZE) := of_decide_eq_false hlfsF
                  simp only [hlfsF, Bool.false_eq_true, ↓reduceIte] at hstep
                  by_cases hcnt0 : (count == 0#64) = true
                  · simp only [hcnt0, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
                    have hres : AsmCore.execWrite Arm64.arm64Abi args s.mem s.os =
                        AsmCore.SyscallResult.retVal s.mem s.os 0#64 := by
                      unfold AsmCore.execWrite Arm64.arm64Abi; dsimp only; rw [ha0, ha1, ha2, hsltF, hfd_eq, hfd]
                      simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hdirF, hnfF, hcwF, hva_eq, hngt, hlfsNP, hcnt0]
                    dsimp only; rw [hres, applySyscallResult_retVal_same_eq]
                    exact ⟨retSyscallConc_agrees h 0#64, keepsFrozen_refl s.mem, rfl,
                      sys_guarded_same_retConc ps 0#64⟩
                  · have hcnt0F := Bool.eq_false_iff.mpr hcnt0
                    simp only [hcnt0F, Bool.false_eq_true, ↓reduceIte] at hstep
                    by_cases hov : (decide (ps.fs.fs.writePos desc + min count.toNat AsmCore.MAX_RW_COUNT > AsmCore.MAX_LFS_FILESIZE) ||
                        decide (ps.fs.fs.writePos desc + min count.toNat AsmCore.MAX_RW_COUNT > AsmCore.FS_SAFE_MAX_FILESIZE)) = true
                    · simp only [hov, ↓reduceIte] at hstep; cases hstep
                    have hovF := Bool.eq_false_iff.mpr hov
                    simp only [hovF, Bool.false_eq_true, ↓reduceIte] at hstep
                    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hovF
                    obtain ⟨hnlfs2, hnsafe⟩ := hovF
                    have hfb := FastFs.fileBytes_agrees h.fs desc.path
                    have hwp := FastFs.writePos_agrees h.fs desc
                    cases hrd : ps.readBytesConcrete? bufAddr bufTag (min count.toNat AsmCore.MAX_RW_COUNT) with
                    | none => rw [hrd] at hstep; cases hstep
                    | some data =>
                      rw [hrd] at hstep; dsimp only at hstep
                      injection hstep with hps'; subst hps'
                      obtain ⟨hcr, hbytes⟩ := ps.readBytesConcrete?_sound h hbuf hrd
                      let newOff := ps.fs.fs.writePos desc + min count.toNat AsmCore.MAX_RW_COUNT
                      have hfs' := FastFs.setFd_agrees
                        (FastFs.setFile_agrees h.fs desc.path
                          (some (.file (AsmCore.writeFileBytes (ps.fs.fs.fileBytes desc.path) (ps.fs.fs.writePos desc) data))))
                        (rawFd.zeroExtend 64)
                        (some { desc with offset := newOff })
                      have hag1 := psWithFs_agrees h hfs'
                      have hag2 := psAppendTrace_agrees hag1
                        (AsmCore.TraceEvent.ofBytes (AsmCore.OutputStream.fd (rawFd.zeroExtend 64)) data)
                      have hag3 := retSyscallConc_agrees hag2
                        (BitVec.ofNat 64 (min count.toNat AsmCore.MAX_RW_COUNT))
                      have hnsafeD : decide (ps.fs.fs.writePos desc + min count.toNat AsmCore.MAX_RW_COUNT >
                          AsmCore.FS_SAFE_MAX_FILESIZE) = false := decide_eq_false hnsafe
                      have hres : AsmCore.execWrite Arm64.arm64Abi args s.mem s.os =
                          AsmCore.SyscallResult.retVal s.mem
                            ((s.os.setFs ((s.os.fs.setFile desc.path
                                (some (.file (AsmCore.writeFileBytes (ps.fs.fs.fileBytes desc.path)
                                  (ps.fs.fs.writePos desc) data)))).setFd (rawFd.zeroExtend 64)
                                (some { desc with offset := newOff }))).appendTrace
                              (AsmCore.TraceEvent.ofBytes (AsmCore.OutputStream.fd (rawFd.zeroExtend 64)) data))
                            (BitVec.ofNat 64 (min count.toNat AsmCore.MAX_RW_COUNT)) := by
                        unfold AsmCore.execWrite Arm64.arm64Abi
                        dsimp only; rw [ha0, ha1, ha2, hsltF, hfd_eq, hfd, agrees_rlimFsize_none h]
                        simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hdirF, hnfF, hcwF, hva_eq, hngt,
                          hlfsNP, hcnt0F, ← hfb, ← hwp, hnlfs2, hnsafeD, hcr, hbytes, newOff]
                      dsimp only; rw [hres]
                      exact ⟨hag3, keepsFrozen_refl s.mem, rfl,
                        sys_guarded_same (by simp) (by simp)⟩

private theorem fastExecWritePartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    (hstep : fastExecWritePartial ps = some ps') :
    ps'.Agrees ρ (Arm64.execWrite s) ∧
      s.mem.KeepsFrozen (Arm64.execWrite s).mem ∧
      (Arm64.execWrite s).tpidrEl0 = s.tpidrEl0 ∧
      ps'.guardedStatic = ps.guardedStatic ∧
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem (Arm64.execWrite s).mem) := by
  unfold fastExecWritePartial at hstep
  split at hstep
  · cases hstep
  rename_i htags_f
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or] at htags_f
  obtain ⟨ht0_ne, ht2⟩ := htags_f
  have hx0_eq : (s.readReg64 .x0).truncate 32 = ps.fs.readReg32 .x0 :=
    readReg32_eq_of_low32Conc h (Bool.eq_true_of_ne_false ht0_ne)
  have hx2_eq : s.readReg64 .x2 = ps.fs.readReg64 .x2 := by
    have := h.readReg64_agrees .x2; rwa [regTag_eq_conc_of_isConc_ne_false ht2] at this
  exact fastExecWriteArgs_sound h (args := Arm64.arm64Args s)
    hx0_eq rfl hx2_eq (h.readReg64_agrees .x1) hstep

/-! #### `SYS_writev` Helpers & Soundness -/

private def TaggedIovecsAgree (ρ : Nat → BitVec 64) :
    List TaggedIovec → List (BitVec 64 × BitVec 64) → Prop
  | [], [] => True
  | seg :: rest, (ab, al) :: arest =>
      seg.baseTag.agrees ρ seg.base ab ∧ seg.len = al ∧ seg.len.slt 0#64 = false ∧
      TaggedIovecsAgree ρ rest arest
  | _, _ => False

private theorem readTaggedIovecsAux_sound {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} (h : ps.Agrees ρ s) :
    ∀ (n : Nat) (vecAddr actualVec : BitVec 64) (vecTag : RegTag) (segs : List TaggedIovec),
      vecTag.agrees ρ vecAddr actualVec →
      readTaggedIovecsAux ps vecAddr vecTag n = some segs →
      ∃ actualSegs : List (BitVec 64 × BitVec 64),
        AsmCore.readIovecs s.mem s.os actualVec n = .ok actualSegs ∧
        TaggedIovecsAgree ρ segs actualSegs
  | 0, _, _, _, segs, _, hstep => by
    unfold readTaggedIovecsAux at hstep
    injection hstep with hs; subst hs
    exact ⟨[], rfl, trivial⟩
  | n + 1, vecAddr, actualVec, vecTag, segs, hvec, hstep => by
    unfold readTaggedIovecsAux at hstep
    cases hres1 : ps.resolvePtr vecAddr vecTag 8 with
    | none => rw [hres1] at hstep; cases hstep
    | some raBase =>
      rw [hres1] at hstep; dsimp only at hstep
      cases hr1 : ps.readMemPartial8 raBase with
      | none => rw [hr1] at hstep; cases hstep
      | some bPair =>
        rw [hr1] at hstep; dsimp only at hstep
        cases hres2 : ps.resolveAddr vecAddr vecTag 8#64 8 with
        | none => rw [hres2] at hstep; cases hstep
        | some raLen =>
          rw [hres2] at hstep; dsimp only at hstep
          cases hr2 : ps.readMemPartial8 raLen with
          | none => rw [hr2] at hstep; cases hstep
          | some lPair =>
            rw [hr2] at hstep; dsimp only at hstep
            split at hstep
            · cases hstep
            rename_i hl_ok
            simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hl_ok
            obtain ⟨hl_conc_ne, hl_nslt⟩ := hl_ok
            have hl_conc : lPair.2 = .conc := regTag_eq_conc_of_isConc_ne_false hl_conc_ne
            have hl_sltF : lPair.1.slt 0#64 = false := Bool.eq_false_iff.mpr hl_nslt
            cases hrest : readTaggedIovecsAux ps (vecAddr + 16#64) (vecTag.addOff 16#64) n with
            | none => rw [hrest] at hstep; cases hstep
            | some rest =>
              rw [hrest] at hstep; dsimp only at hstep
              injection hstep with hs; subst hs
              obtain ⟨_, hre1, hval1⟩ := ps.resolvePtr_sound hres1 hvec
              obtain ⟨hcr1, hbag1, _⟩ := ps.readMemPartial8_sound h hval1 hr1
              rw [hre1] at hcr1 hbag1
              obtain ⟨_, hre2, hval2⟩ := ps.resolveAddr_sound hres2 hvec
              obtain ⟨hcr2, hlag2, _⟩ := ps.readMemPartial8_sound h hval2 hr2
              rw [hre2] at hcr2 hlag2
              rw [hl_conc] at hlag2
              have hlen_eq : s.mem.read64 (actualVec + 8#64) = lPair.1 := hlag2
              have hcr16 : s.mem.canRead actualVec 16 = true := canRead_append hcr1 hcr2
              have hr16 : s.mem.allPerm (·.r) actualVec 16 = true := by
                simp only [AsmCore.Mem.canRead, Bool.and_eq_true] at hcr16; exact hcr16.1
              obtain ⟨arest, hread_rest, hag_rest⟩ := readTaggedIovecsAux_sound h n
                (vecAddr + 16#64) (actualVec + 16#64) (vecTag.addOff 16#64) rest
                (RegTag.agrees_addOff hvec) hrest
              refine ⟨(s.mem.read64 actualVec, lPair.1) :: arest, ?_, hbag1, rfl, hl_sltF, hag_rest⟩
              unfold AsmCore.readIovecs
              simp only [hr16, hcr16, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                hlen_eq, hl_sltF, hread_rest]; rfl

private theorem taggedIovecsTotal_eq {ρ : Nat → BitVec 64} :
    ∀ {segs : List TaggedIovec} {actualSegs : List (BitVec 64 × BitVec 64)},
      TaggedIovecsAgree ρ segs actualSegs →
      taggedIovecsTotal segs = (actualSegs.map fun p => p.2.toNat).sum
  | [], [], _ => rfl
  | _ :: _, [], hf => False.elim hf
  | [], _ :: _, hf => False.elim hf
  | seg :: rest, (ab, al) :: arest, ⟨_, hlen, _, hrest⟩ => by
    simp only [taggedIovecsTotal, List.map_cons, List.sum_cons, hlen, taggedIovecsTotal_eq hrest]

private theorem taggedIovecsAllInBounds_sound {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} (h : ps.Agrees ρ s) :
    ∀ {segs : List TaggedIovec} {actualSegs : List (BitVec 64 × BitVec 64)},
      TaggedIovecsAgree ρ segs actualSegs →
      taggedIovecsAllInBounds ps segs = true →
      (actualSegs.any fun p => decide (p.1.toNat + p.2.toNat > Arm64.USER_VA_LIMIT)) = false ∧
      ∀ p ∈ actualSegs, p.1.toNat + p.2.toNat ≤ Arm64.USER_VA_LIMIT
  | [], [], _, _ => ⟨rfl, fun _ hm => nomatch hm⟩
  | _ :: _, [], hf, _ => False.elim hf
  | [], _ :: _, hf, _ => False.elim hf
  | seg :: rest, (ab, al) :: arest, ⟨hbag, hlen, _, hrest⟩, hall => by
    simp only [taggedIovecsAllInBounds, Bool.and_eq_true] at hall
    obtain ⟨hcur, hrestB⟩ := hall
    cases hres : ps.resolvePtr seg.base seg.baseTag seg.len.toNat with
    | none => rw [hres] at hcur; cases hcur
    | some ra =>
      obtain ⟨_, hre, hval⟩ := ps.resolvePtr_sound hres hbag
      have hle := resolvedAddr_realEa_add_le_userVaLimit h hval
      rw [hre, hlen] at hle
      obtain ⟨hany_rest, hall_rest⟩ := taggedIovecsAllInBounds_sound h hrest hrestB
      refine ⟨?_, ?_⟩
      · simp only [List.any_cons, decide_eq_false (show ¬ (ab.toNat + al.toNat > Arm64.USER_VA_LIMIT) by omega),
          Bool.false_or, hany_rest]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact hle
        · exact hall_rest p hmem

private theorem fastWritevProbe_sound {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} (h : ps.Agrees ρ s)
    {rawFd : BitVec 32} {args : AsmCore.SyscallArgs} {probeErr? : Option (BitVec 64)}
    (ha0 : args.a0.truncate 32 = rawFd)
    (hp : fastWritevProbe ps rawFd = some probeErr?) :
    let probe := AsmCore.execWrite Arm64.arm64Abi { args with a1 := 0#64, a2 := 0#64 } s.mem s.os
    match probeErr? with
    | some err => probe = AsmCore.SyscallResult.retVal s.mem s.os err ∧ err.slt 0#64 = true
    | none =>
      probe = AsmCore.SyscallResult.retVal s.mem s.os 0#64 ∧
      rawFd.slt 0#32 = false ∧
      ∃ desc, s.os.fs.fds (rawFd.zeroExtend 64) = some desc ∧
        (((rawFd.zeroExtend 64 == 1#64 || rawFd.zeroExtend 64 == 2#64) && desc.kind == .stdio) = true ∧
          desc.accMode.canWrite = true ∨
         desc.kind = .localFile ∧ desc.accMode.canWrite = true ∧
          desc.offset ≤ AsmCore.MAX_LFS_FILESIZE) := by
  have hva_eq : (BitVec.ofNat 64 Arm64.USER_VA_LIMIT).toNat = Arm64.USER_VA_LIMIT := by decide
  have h0_lim : decide ((0#64).toNat + (0#64).toNat > Arm64.USER_VA_LIMIT) = false := by decide
  have hEBADF_slt : (-AsmCore.EBADF).slt 0#64 = true := by decide
  have hEINVAL_slt : (-AsmCore.EINVAL).slt 0#64 = true := by decide
  unfold fastWritevProbe at hp
  by_cases hslt : rawFd.slt 0#32 = true
  · simp only [hslt, ↓reduceIte] at hp; injection hp with he; subst he
    refine ⟨?_, hEBADF_slt⟩
    unfold AsmCore.execWrite; dsimp only; rw [ha0, hslt]; rfl
  · have hsltF := Bool.eq_false_iff.mpr hslt
    simp only [hsltF, Bool.false_eq_true, ↓reduceIte] at hp
    have hfd_eq : s.os.fs.fds (rawFd.zeroExtend 64) = ps.fs.fs.getFd (rawFd.zeroExtend 64) :=
      (FastFs.getFd_agrees h.fs _).symm
    cases hfd : ps.fs.fs.getFd (rawFd.zeroExtend 64) with
    | none =>
      rw [hfd] at hp; dsimp only [fastWritevProbeFdOpt] at hp
      by_cases hlt3 : (rawFd.zeroExtend 64) < 3#64
      · simp only [hlt3, ↓reduceIte] at hp; cases hp
      · simp only [hlt3, ↓reduceIte] at hp; injection hp with he; subst he
        refine ⟨?_, hEBADF_slt⟩
        unfold AsmCore.execWrite Arm64.arm64Abi; dsimp only; rw [ha0, hsltF, hfd_eq, hfd]
        simp only [Bool.false_eq_true, ↓reduceIte, hlt3, decide_false, Bool.false_and]
    | some desc =>
      rw [hfd] at hp; dsimp only [fastWritevProbeFdOpt] at hp
      by_cases hstd : ((rawFd.zeroExtend 64 == 1#64 || rawFd.zeroExtend 64 == 2#64) && desc.kind == .stdio) = true
      · simp only [hstd, ↓reduceIte] at hp
        by_cases hcw : (!desc.accMode.canWrite) = true
        · simp only [hcw, ↓reduceIte] at hp; injection hp with he; subst he
          refine ⟨?_, hEBADF_slt⟩
          unfold AsmCore.execWrite Arm64.arm64Abi; dsimp only; rw [ha0, hsltF, hfd_eq, hfd]
          simp only [Bool.false_eq_true, ↓reduceIte, hstd, hcw]
        · have hcwF := Bool.eq_false_iff.mpr hcw
          have hcwT : desc.accMode.canWrite = true := by simpa using hcwF
          simp only [hcwF, Bool.false_eq_true, ↓reduceIte] at hp; injection hp with he; subst he
          refine ⟨?_, hsltF, ⟨desc, hfd_eq.trans hfd, Or.inl ⟨hstd, hcwT⟩⟩⟩
          unfold AsmCore.execWrite Arm64.arm64Abi; dsimp only; rw [ha0, hsltF, hfd_eq, hfd]
          simp only [Bool.false_eq_true, ↓reduceIte, hstd, hcwF, FastFs.isStdioClosed_eq_false h.fs, hva_eq, h0_lim, beq_self_eq_true]
      · have hstdF := Bool.eq_false_iff.mpr hstd
        simp only [hstdF, Bool.false_eq_true, ↓reduceIte] at hp
        by_cases hdir : (desc.kind == .localDir) = true
        · simp only [hdir, ↓reduceIte] at hp; injection hp with he; subst he
          refine ⟨?_, hEBADF_slt⟩
          unfold AsmCore.execWrite Arm64.arm64Abi; dsimp only; rw [ha0, hsltF, hfd_eq, hfd]
          simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hdir]
        · have hdirF := Bool.eq_false_iff.mpr hdir
          simp only [hdirF, Bool.false_eq_true, ↓reduceIte] at hp
          by_cases hnf : (desc.kind != .localFile) = true
          · simp only [hnf, ↓reduceIte] at hp; cases hp
          have hnfF := Bool.eq_false_iff.mpr hnf
          have hkind : desc.kind = .localFile := by
            cases hk : desc.kind with
            | localFile => rfl
            | _ => rw [hk] at hnfF; cases hnfF
          simp only [hnfF, Bool.false_eq_true, ↓reduceIte] at hp
          by_cases hcw : (!desc.accMode.canWrite) = true
          · simp only [hcw, ↓reduceIte] at hp; injection hp with he; subst he
            refine ⟨?_, hEBADF_slt⟩
            unfold AsmCore.execWrite Arm64.arm64Abi; dsimp only; rw [ha0, hsltF, hfd_eq, hfd]
            simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hdirF, hnfF, hcw]
          · have hcwF := Bool.eq_false_iff.mpr hcw
            have hcwT : desc.accMode.canWrite = true := by simpa using hcwF
            simp only [hcwF, Bool.false_eq_true, ↓reduceIte] at hp
            by_cases hlfs : decide (desc.offset > AsmCore.MAX_LFS_FILESIZE) = true
            · simp only [hlfs, ↓reduceIte] at hp; injection hp with he; subst he
              have hlfsP : desc.offset + (0#64).toNat > AsmCore.MAX_LFS_FILESIZE := by
                simpa using of_decide_eq_true hlfs
              refine ⟨?_, hEINVAL_slt⟩
              unfold AsmCore.execWrite Arm64.arm64Abi; dsimp only; rw [ha0, hsltF, hfd_eq, hfd]
              simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hdirF, hnfF, hcwF, hva_eq, h0_lim, hlfsP]
            · have hlfsF := Bool.eq_false_iff.mpr hlfs
              simp only [hlfsF, Bool.false_eq_true, ↓reduceIte] at hp
              injection hp with he; subst he
              have hlfsLe : desc.offset ≤ AsmCore.MAX_LFS_FILESIZE := by
                have := of_decide_eq_false hlfsF; omega
              have hlfsNP : ¬ (desc.offset + (0#64).toNat > AsmCore.MAX_LFS_FILESIZE) := by
                simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]; omega
              refine ⟨?_, hsltF, ⟨desc, hfd_eq.trans hfd, Or.inr ⟨hkind, hcwT, hlfsLe⟩⟩⟩
              unfold AsmCore.execWrite Arm64.arm64Abi; dsimp only; rw [ha0, hsltF, hfd_eq, hfd]
              simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hdirF, hnfF, hcwF, hva_eq, h0_lim,
                hlfsNP, beq_self_eq_true]

private theorem fastWritevSegStep_sound {ρ : Nat → BitVec 64}
    {ps ps1 : Arm64PartialFastState} {s : Arm64.State} (h : ps.Agrees ρ s)
    {rawFd : BitVec 32} {args : AsmCore.SyscallArgs} {seg : TaggedIovec} {ab : BitVec 64}
    (ha0 : args.a0.truncate 32 = rawFd)
    (hsltF : rawFd.slt 0#32 = false)
    (hfd_ok : ∃ desc, s.os.fs.fds (rawFd.zeroExtend 64) = some desc ∧
      (((rawFd.zeroExtend 64 == 1#64 || rawFd.zeroExtend 64 == 2#64) && desc.kind == .stdio) = true ∧
        desc.accMode.canWrite = true ∨
       desc.kind = .localFile ∧ desc.accMode.canWrite = true ∧
        desc.offset ≤ AsmCore.MAX_LFS_FILESIZE))
    (hbag : seg.baseTag.agrees ρ seg.base ab)
    (hlim : ab.toNat + seg.len.toNat ≤ Arm64.USER_VA_LIMIT)
    (hlen : seg.len.toNat ≤ AsmCore.MAX_RW_COUNT)
    (hstep : fastWritevSegStep ps (rawFd.zeroExtend 64) seg = some ps1) :
    ∃ os1 : AsmCore.LinuxOsState,
      AsmCore.execWrite Arm64.arm64Abi { args with a1 := ab, a2 := seg.len } s.mem s.os =
        AsmCore.SyscallResult.retVal s.mem os1 (BitVec.ofNat 64 seg.len.toNat) ∧
      ps1.Agrees ρ { s with os := os1 } ∧
      (∃ desc, os1.fs.fds (rawFd.zeroExtend 64) = some desc ∧
        (((rawFd.zeroExtend 64 == 1#64 || rawFd.zeroExtend 64 == 2#64) && desc.kind == .stdio) = true ∧
          desc.accMode.canWrite = true ∨
         desc.kind = .localFile ∧ desc.accMode.canWrite = true ∧
          desc.offset ≤ AsmCore.MAX_LFS_FILESIZE)) ∧
      ps1.guardedStatic = ps.guardedStatic ∧ ps1.fs.mem = ps.fs.mem := by
  have hva_eq : (BitVec.ofNat 64 Arm64.USER_VA_LIMIT).toNat = Arm64.USER_VA_LIMIT := by decide
  have hngt : decide (ab.toNat + seg.len.toNat > Arm64.USER_VA_LIMIT) = false :=
    decide_eq_false (by omega)
  have hmin : min seg.len.toNat AsmCore.MAX_RW_COUNT = seg.len.toNat := Nat.min_eq_left hlen
  unfold fastWritevSegStep at hstep
  by_cases hlen0 : (seg.len == 0#64) = true
  · simp only [hlen0, ↓reduceIte] at hstep; injection hstep with hps1; subst hps1
    have hlen0_eq : seg.len = 0#64 := beq_iff_eq.mp hlen0
    have hzero : BitVec.ofNat 64 seg.len.toNat = 0#64 := by rw [hlen0_eq]; rfl
    refine ⟨s.os, ?_, h, hfd_ok, rfl, rfl⟩
    rw [hzero]
    rcases hfd_ok with ⟨desc, hfd, ⟨hstd, hcw⟩ | ⟨hkind, hcw, hoff⟩⟩
    · have hcwF : (!desc.accMode.canWrite) = false := by rw [hcw]; rfl
      unfold AsmCore.execWrite Arm64.arm64Abi; dsimp only; rw [ha0, hsltF, hfd]
      simp only [Bool.false_eq_true, ↓reduceIte, hstd, hcwF, FastFs.isStdioClosed_eq_false h.fs, hva_eq, hngt, hlen0]
    · have hstdF : ((rawFd.zeroExtend 64 == 1#64 || rawFd.zeroExtend 64 == 2#64) && desc.kind == .stdio) = false := by
        rw [hkind]; simp only [show (AsmCore.FdKind.localFile == .stdio) = false from rfl, Bool.and_false]
      have hdirF : (desc.kind == .localDir) = false := by rw [hkind]; decide
      have hnfF : (desc.kind != .localFile) = false := by rw [hkind]; decide
      have hcwF : (!desc.accMode.canWrite) = false := by rw [hcw]; rfl
      have hlfsNP : ¬ (desc.offset + seg.len.toNat > AsmCore.MAX_LFS_FILESIZE) := by
        rw [hlen0_eq]; simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]; omega
      unfold AsmCore.execWrite Arm64.arm64Abi; dsimp only; rw [ha0, hsltF, hfd]
      simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hdirF, hnfF, hcwF, hva_eq, hngt, hlfsNP, hlen0]
  · have hlen0F := Bool.eq_false_iff.mpr hlen0
    simp only [hlen0F, Bool.false_eq_true, ↓reduceIte] at hstep
    have hfd_eq : s.os.fs.fds (rawFd.zeroExtend 64) = ps.fs.fs.getFd (rawFd.zeroExtend 64) :=
      (FastFs.getFd_agrees h.fs _).symm
    cases hfd : ps.fs.fs.getFd (rawFd.zeroExtend 64) with
    | none => rw [hfd] at hstep; cases hstep
    | some desc =>
      rw [hfd] at hstep; dsimp only at hstep
      by_cases hstd : ((rawFd.zeroExtend 64 == 1#64 || rawFd.zeroExtend 64 == 2#64) && desc.kind == .stdio) = true
      · simp only [hstd, ↓reduceIte] at hstep
        by_cases hcw : (!desc.accMode.canWrite) = true
        · simp only [hcw, ↓reduceIte] at hstep; cases hstep
        have hcwF := Bool.eq_false_iff.mpr hcw
        have hcwT : desc.accMode.canWrite = true := by simpa using hcwF
        simp only [hcwF, Bool.false_eq_true, ↓reduceIte] at hstep
        cases hrd : ps.readBytesConcrete? seg.base seg.baseTag seg.len.toNat with
        | none => rw [hrd] at hstep; cases hstep
        | some data =>
          rw [hrd] at hstep; dsimp only at hstep
          injection hstep with hps1; subst hps1
          obtain ⟨hcr, hbytes⟩ := ps.readBytesConcrete?_sound h hbag hrd
          refine ⟨s.os.appendTrace (AsmCore.TraceEvent.ofBytes (AsmCore.OutputStream.ofFd (rawFd.zeroExtend 64)) data),
            ?_, psAppendTrace_agrees h _, ⟨desc, hfd_eq.trans hfd, Or.inl ⟨hstd, hcwT⟩⟩, rfl, psAppendTrace_fs_mem ps _⟩
          unfold AsmCore.execWrite Arm64.arm64Abi; dsimp only; rw [ha0, hsltF, hfd_eq, hfd]
          simp only [Bool.false_eq_true, ↓reduceIte, hstd, hcwF, FastFs.isStdioClosed_eq_false h.fs, hva_eq, hngt, hlen0F, hmin, hcr, hbytes]
      · have hstdF := Bool.eq_false_iff.mpr hstd
        simp only [hstdF, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hkc : (desc.kind != .localFile || !desc.accMode.canWrite) = true
        · simp only [hkc, ↓reduceIte] at hstep; cases hstep
        have hkcF := Bool.eq_false_iff.mpr hkc
        simp only [hkcF, Bool.false_eq_true, ↓reduceIte] at hstep
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hkcF
        obtain ⟨hnfF, hcw⟩ := hkcF
        have hkind : desc.kind = .localFile := by
          cases hk : desc.kind with
          | localFile => rfl
          | _ => rw [hk] at hnfF; cases hnfF
        by_cases hlfs1 : decide (desc.offset + seg.len.toNat > AsmCore.MAX_LFS_FILESIZE) = true
        · simp only [hlfs1, ↓reduceIte] at hstep; cases hstep
        have hlfs1F := Bool.eq_false_iff.mpr hlfs1
        have hlfs1NP : ¬ (desc.offset + seg.len.toNat > AsmCore.MAX_LFS_FILESIZE) := of_decide_eq_false hlfs1F
        simp only [hlfs1F, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hov : (decide (ps.fs.fs.writePos desc + seg.len.toNat > AsmCore.MAX_LFS_FILESIZE) ||
            decide (ps.fs.fs.writePos desc + seg.len.toNat > AsmCore.FS_SAFE_MAX_FILESIZE)) = true
        · simp only [hov, ↓reduceIte] at hstep; cases hstep
        have hovF := Bool.eq_false_iff.mpr hov
        simp only [hovF, Bool.false_eq_true, ↓reduceIte] at hstep
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hovF
        obtain ⟨hnlfs2, hnsafe⟩ := hovF
        have hfb := FastFs.fileBytes_agrees h.fs desc.path
        have hwp := FastFs.writePos_agrees h.fs desc
        cases hrd : ps.readBytesConcrete? seg.base seg.baseTag seg.len.toNat with
        | none => rw [hrd] at hstep; cases hstep
        | some data =>
          rw [hrd] at hstep; dsimp only at hstep
          injection hstep with hps1; subst hps1
          obtain ⟨hcr, hbytes⟩ := ps.readBytesConcrete?_sound h hbag hrd
          let newDesc : AsmCore.FdEntry := { desc with offset := ps.fs.fs.writePos desc + seg.len.toNat }
          let fs' : AsmCore.FsState :=
            (s.os.fs.setFile desc.path
              (some (.file (AsmCore.writeFileBytes (ps.fs.fs.fileBytes desc.path) (ps.fs.fs.writePos desc) data)))).setFd
              (rawFd.zeroExtend 64) (some newDesc)
          let events := AsmCore.TraceEvent.ofBytes (AsmCore.OutputStream.fd (rawFd.zeroExtend 64)) data
          have hfs_ag := FastFs.setFd_agrees
            (FastFs.setFile_agrees h.fs desc.path
              (some (.file (AsmCore.writeFileBytes (ps.fs.fs.fileBytes desc.path) (ps.fs.fs.writePos desc) data))))
            (rawFd.zeroExtend 64) (some newDesc)
          have hag1 := psAppendTrace_agrees (psWithFs_agrees h hfs_ag) events
          have hdirF : (desc.kind == .localDir) = false := by rw [hkind]; decide
          have hcwF : (!desc.accMode.canWrite) = false := by rw [hcw]; rfl
          have hnsafeD : decide (ps.fs.fs.writePos desc + seg.len.toNat > AsmCore.FS_SAFE_MAX_FILESIZE) = false :=
            decide_eq_false hnsafe
          have hnew_fd : fs'.fds (rawFd.zeroExtend 64) = some newDesc := by
            dsimp only [fs', AsmCore.FsState.setFd]; simp
          refine ⟨(s.os.setFs fs').appendTrace events, ?_, hag1,
            ⟨newDesc, hnew_fd, Or.inr ⟨hkind, hcw, by dsimp only [newDesc]; omega⟩⟩,
            rfl, (psAppendTrace_fs_mem _ _).trans (psWithFs_fs_mem ps _)⟩
          unfold AsmCore.execWrite Arm64.arm64Abi
          dsimp only; rw [ha0, hsltF, hfd_eq, hfd, agrees_rlimFsize_none h]
          simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hdirF, hnfF, hcwF, hva_eq, hngt,
            hlfs1NP, hlen0F, hmin, ← hfb, ← hwp, hnlfs2, hnsafeD, hcr, hbytes, fs', newDesc, events]

private theorem fastWritevLoop_sound {ρ : Nat → BitVec 64}
    {rawFd : BitVec 32} {args : AsmCore.SyscallArgs}
    (ha0 : args.a0.truncate 32 = rawFd) (hsltF : rawFd.slt 0#32 = false) :
    ∀ (segs : List TaggedIovec) (actualSegs : List (BitVec 64 × BitVec 64))
      (ps psEnd : Arm64PartialFastState) (s : Arm64.State) (acc : Nat),
      ps.Agrees ρ s →
      (∃ desc, s.os.fs.fds (rawFd.zeroExtend 64) = some desc ∧
        (((rawFd.zeroExtend 64 == 1#64 || rawFd.zeroExtend 64 == 2#64) && desc.kind == .stdio) = true ∧
          desc.accMode.canWrite = true ∨
         desc.kind = .localFile ∧ desc.accMode.canWrite = true ∧
          desc.offset ≤ AsmCore.MAX_LFS_FILESIZE)) →
      TaggedIovecsAgree ρ segs actualSegs →
      (∀ p ∈ actualSegs, p.1.toNat + p.2.toNat ≤ Arm64.USER_VA_LIMIT) →
      taggedIovecsTotal segs ≤ AsmCore.MAX_RW_COUNT →
      fastWritevLoop ps (rawFd.zeroExtend 64) segs = some psEnd →
      ∃ osEnd : AsmCore.LinuxOsState,
        AsmCore.execIovLoop AsmCore.execWrite Arm64.arm64Abi args s.mem s.os acc actualSegs =
          AsmCore.SyscallResult.retVal s.mem osEnd (BitVec.ofNat 64 (acc + taggedIovecsTotal segs)) ∧
        psEnd.Agrees ρ { s with os := osEnd } ∧
        psEnd.guardedStatic = ps.guardedStatic ∧ psEnd.fs.mem = ps.fs.mem
  | [], [], ps, psEnd, s, acc, h, _, _, _, _, hloop => by
    unfold fastWritevLoop at hloop; injection hloop with he; subst he
    exact ⟨s.os, by simp [AsmCore.execIovLoop, taggedIovecsTotal], h, rfl, rfl⟩
  | _ :: _, [], _, _, _, _, _, _, hf, _, _, _ => False.elim hf
  | [], _ :: _, _, _, _, _, _, _, hf, _, _, _ => False.elim hf
  | seg :: rest, (ab, al) :: arest, ps, psEnd, s, acc, h, hfd_ok,
    ⟨hbag, hlen_eq, hslt_seg, hrest_ag⟩, hall_lim, htot_le, hloop => by
    unfold fastWritevLoop at hloop
    cases hst : fastWritevSegStep ps (rawFd.zeroExtend 64) seg with
    | none => rw [hst] at hloop; cases hloop
    | some ps1 =>
      rw [hst] at hloop; dsimp only at hloop
      have hseg_le : seg.len.toNat ≤ AsmCore.MAX_RW_COUNT := by
        simp only [taggedIovecsTotal] at htot_le; omega
      have hrest_le : taggedIovecsTotal rest ≤ AsmCore.MAX_RW_COUNT := by
        simp only [taggedIovecsTotal] at htot_le; omega
      have hseg_lim : ab.toNat + seg.len.toNat ≤ Arm64.USER_VA_LIMIT := by
        rw [hlen_eq]; exact hall_lim (ab, al) (List.mem_cons_self ..)
      obtain ⟨os1, hwr1, hag1, hfd1, hgs1, hfm1⟩ := fastWritevSegStep_sound h ha0 hsltF hfd_ok hbag hseg_lim hseg_le hst
      obtain ⟨osEnd, hloop_eq, hagEnd, hgs2, hfm2⟩ := fastWritevLoop_sound ha0 hsltF rest arest ps1 psEnd
        { s with os := os1 } (acc + seg.len.toNat) hag1 hfd1 hrest_ag
        (fun p hp => hall_lim p (List.mem_cons_of_mem _ hp)) hrest_le hloop
      have hret_nslt : (BitVec.ofNat 64 seg.len.toNat).slt 0#64 = false := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hslt_seg
      have hret_toNat : (BitVec.ofNat 64 seg.len.toNat).toNat = seg.len.toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold AsmCore.MAX_RW_COUNT at hseg_le; omega)]
      refine ⟨osEnd, ?_, hagEnd, hgs2.trans hgs1, hfm2.trans hfm1⟩
      unfold AsmCore.execIovLoop
      dsimp only
      rw [← hlen_eq, hwr1]
      simp only [AsmCore.SyscallResult.retVal, hret_nslt, Bool.false_eq_true, ↓reduceIte,
        hret_toNat, Nat.lt_irrefl, taggedIovecsTotal]
      rw [← Nat.add_assoc]
      exact hloop_eq

private theorem fastExecWritevPartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    (hstep : fastExecWritevPartial ps = some ps') :
    ps'.Agrees ρ (Arm64.execWritev s) ∧
      s.mem.KeepsFrozen (Arm64.execWritev s).mem ∧
      (Arm64.execWritev s).tpidrEl0 = s.tpidrEl0 ∧
      ps'.guardedStatic = ps.guardedStatic ∧
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem (Arm64.execWritev s).mem) := by
  have hva_eq : (BitVec.ofNat 64 Arm64.USER_VA_LIMIT).toNat = Arm64.USER_VA_LIMIT := by decide
  unfold fastExecWritevPartial at hstep
  split at hstep
  · cases hstep
  rename_i htags_f
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or] at htags_f
  have hx0_eq : (s.readReg64 .x0).truncate 32 = ps.fs.readReg32 .x0 :=
    readReg32_eq_of_low32Conc h (Bool.eq_true_of_ne_false htags_f.1)
  have hx2_eq : (s.readReg64 .x2).truncate 32 = ps.fs.readReg32 .x2 :=
    readReg32_eq_of_low32Conc h (Bool.eq_true_of_ne_false htags_f.2)
  have hx1_ag := h.readReg64_agrees .x1
  dsimp only at hstep
  cases hpr : fastWritevProbe ps (ps.fs.readReg32 .x0) with
  | none => rw [hpr] at hstep; cases hstep
  | some probeErr? =>
    rw [hpr] at hstep; dsimp only at hstep
    have hpr_s := fastWritevProbe_sound h (args := Arm64.arm64Args s) hx0_eq hpr
    cases probeErr? with
    | some err =>
      dsimp only at hstep hpr_s
      injection hstep with hps'; subst hps'
      obtain ⟨hprobe_eq, herr_slt⟩ := hpr_s
      have hexec : Arm64.execWritev s = (s.writeReg64 .x0 err).advancePC := by
        unfold Arm64.execWritev AsmCore.execWritev AsmCore.execRwvCommon
        dsimp only; rw [hprobe_eq]
        simp only [AsmCore.SyscallResult.retVal, herr_slt, Bool.false_and, Bool.not_false,
          Bool.and_self, ↓reduceIte]; rfl
      rw [hexec]; exact ⟨retSyscallConc_agrees h err, keepsFrozen_refl s.mem, rfl,
        sys_guarded_same_retConc ps err⟩
    | none =>
      dsimp only at hstep hpr_s
      obtain ⟨hprobe_eq, hsltF, hfd_ok⟩ := hpr_s
      have h0_nslt : (0#64).slt 0#64 = false := by decide
      by_cases hmax : (ps.fs.readReg32 .x2).toNat > AsmCore.UIO_MAXIOV
      · simp only [hmax, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
        have hexec : Arm64.execWritev s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
          unfold Arm64.execWritev AsmCore.execWritev AsmCore.execRwvCommon
          dsimp only; rw [hprobe_eq]; dsimp only [Arm64.arm64Args]; rw [hx2_eq]
          simp only [Bool.false_and, ↓reduceIte, hmax]; rfl
        rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
          sys_guarded_same_retConc ps (-AsmCore.EINVAL)⟩
      · simp only [hmax, ↓reduceIte] at hstep
        by_cases hnr0 : ((ps.fs.readReg32 .x2).toNat == 0) = true
        · simp only [hnr0, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
          have hnr0P : (ps.fs.readReg32 .x2).toNat = 0 := beq_iff_eq.mp hnr0
          have hexec : Arm64.execWritev s = (s.writeReg64 .x0 0#64).advancePC := by
            unfold Arm64.execWritev AsmCore.execWritev AsmCore.execRwvCommon
            dsimp only; rw [hprobe_eq]; dsimp only [Arm64.arm64Args]; rw [hx2_eq]
            simp only [Bool.false_and, ↓reduceIte, hnr0P]; rfl
          rw [hexec]; exact ⟨retSyscallConc_agrees h 0#64, keepsFrozen_refl s.mem, rfl,
            sys_guarded_same_retConc ps 0#64⟩
        · have hnr0F := Bool.eq_false_iff.mpr hnr0
          have hnr_ne : (ps.fs.readReg32 .x2).toNat ≠ 0 := by simpa [beq_iff_eq] using hnr0
          simp only [hnr0F, Bool.false_eq_true, ↓reduceIte] at hstep
          cases hchk : checkBufAccessOk ps (ps.fs.readReg64 .x1) (ps.getGprTag .x1)
              (16 * (ps.fs.readReg32 .x2).toNat) with
          | none => rw [hchk] at hstep; cases hstep
          | some vecOk =>
            rw [hchk] at hstep; dsimp only at hstep
            obtain ⟨hokT, hokF⟩ := checkBufAccessOk_sound h hx1_ag hchk
            cases vecOk with
            | false =>
              simp only [Bool.not_false, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
              have hgt := hokF rfl
              have hexec : Arm64.execWritev s = (s.writeReg64 .x0 AsmCore.EFAULT_RET).advancePC := by
                unfold Arm64.execWritev AsmCore.execWritev AsmCore.execRwvCommon
                dsimp only; rw [hprobe_eq]; dsimp only [Arm64.arm64Args, Arm64.arm64Abi]; rw [hx2_eq]
                simp only [Bool.false_and, ↓reduceIte, hmax, hnr_ne,
                  hva_eq, hgt]; rfl
              rw [hexec]; exact ⟨retSyscallConc_agrees h AsmCore.EFAULT_RET, keepsFrozen_refl s.mem, rfl,
                sys_guarded_same_retConc ps AsmCore.EFAULT_RET⟩
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
              have hle := hokT rfl
              have hngt : ¬ ((s.readReg64 .x1).toNat + 16 * (ps.fs.readReg32 .x2).toNat > Arm64.USER_VA_LIMIT) := by
                omega
              cases hri : readTaggedIovecsAux ps (ps.fs.readReg64 .x1) (ps.getGprTag .x1)
                  (ps.fs.readReg32 .x2).toNat with
              | none => rw [hri] at hstep; cases hstep
              | some segs =>
                rw [hri] at hstep; dsimp only at hstep
                obtain ⟨actualSegs, hread_s, hseg_ag⟩ :=
                  readTaggedIovecsAux_sound h _ _ _ _ _ hx1_ag hri
                have htot_eq := taggedIovecsTotal_eq hseg_ag
                by_cases htot_gt : taggedIovecsTotal segs > AsmCore.MAX_RW_COUNT
                · simp only [htot_gt, ↓reduceIte] at hstep; cases hstep
                simp only [htot_gt, ↓reduceIte] at hstep
                by_cases hib : (!taggedIovecsAllInBounds ps segs) = true
                · simp only [hib, ↓reduceIte] at hstep; cases hstep
                have hibF := Bool.eq_false_iff.mpr hib
                have hibT : taggedIovecsAllInBounds ps segs = true := by simpa using hibF
                simp only [hibF, Bool.false_eq_true, ↓reduceIte] at hstep
                obtain ⟨hanyF, hall_lim⟩ := taggedIovecsAllInBounds_sound h hseg_ag hibT
                by_cases htot0 : (taggedIovecsTotal segs == 0) = true
                · simp only [htot0, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
                  have htot0P : taggedIovecsTotal segs = 0 := beq_iff_eq.mp htot0
                  have hexec : Arm64.execWritev s = (s.writeReg64 .x0 0#64).advancePC := by
                    unfold Arm64.execWritev AsmCore.execWritev AsmCore.execRwvCommon
                    dsimp only; rw [hprobe_eq]; dsimp only [Arm64.arm64Args, Arm64.arm64Abi]
                    rw [hx2_eq, hread_s]; dsimp only
                    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hmax, hnr_ne,
                      hva_eq, hngt, ← htot_eq, hanyF, htot0P]; rfl
                  rw [hexec]; exact ⟨retSyscallConc_agrees h 0#64, keepsFrozen_refl s.mem, rfl,
                    sys_guarded_same_retConc ps 0#64⟩
                · have htot0F := Bool.eq_false_iff.mpr htot0
                  have htot_ne : taggedIovecsTotal segs ≠ 0 := by simpa [beq_iff_eq] using htot0
                  simp only [htot0F, Bool.false_eq_true, ↓reduceIte] at hstep
                  have hfd_eq : s.os.fs.fds ((ps.fs.readReg32 .x0).zeroExtend 64) =
                      ps.fs.fs.getFd ((ps.fs.readReg32 .x0).zeroExtend 64) :=
                    (FastFs.getFd_agrees h.fs _).symm
                  by_cases hpo : fastWritevPosOverflow (taggedIovecsTotal segs)
                      (ps.fs.fs.getFd ((ps.fs.readReg32 .x0).zeroExtend 64)) = true
                  · simp only [hpo, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
                    have hexec : Arm64.execWritev s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
                      unfold Arm64.execWritev AsmCore.execWritev AsmCore.execRwvCommon
                      dsimp only; rw [hprobe_eq]; dsimp only [Arm64.arm64Args, Arm64.arm64Abi, AsmCore.SyscallResult.retVal]
                      rw [hx0_eq, hx2_eq, hread_s]; dsimp only
                      simp only [h0_nslt, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hmax, hnr_ne,
                        hva_eq, hngt, ← htot_eq, htot_gt, hanyF, htot_ne, hfd_eq]
                      cases hfd2 : ps.fs.fs.getFd ((ps.fs.readReg32 .x0).zeroExtend 64) with
                      | none => rw [hfd2] at hpo; cases hpo
                      | some d =>
                        rw [hfd2] at hpo; dsimp only [fastWritevPosOverflow] at hpo
                        simp only [Bool.or_false, hpo, ↓reduceIte]; rfl
                    rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
                      sys_guarded_same_retConc ps (-AsmCore.EINVAL)⟩
                  · have hpoF := Bool.eq_false_iff.mpr hpo
                    simp only [hpoF, Bool.false_eq_true, ↓reduceIte] at hstep
                    cases hlp : fastWritevLoop ps ((ps.fs.readReg32 .x0).zeroExtend 64) segs with
                    | none => rw [hlp] at hstep; cases hstep
                    | some ps1 =>
                      rw [hlp] at hstep; dsimp only at hstep
                      injection hstep with hps'; subst hps'
                      obtain ⟨osEnd, hloop_eq, hagEnd, hgs1, hfm1⟩ := fastWritevLoop_sound (args := Arm64.arm64Args s)
                        hx0_eq hsltF segs actualSegs ps ps1 s 0 h hfd_ok hseg_ag hall_lim
                        (Nat.le_of_not_lt htot_gt) hlp
                      simp only [Nat.zero_add] at hloop_eq
                      have hexec : Arm64.execWritev s =
                          (({ s with os := osEnd }).writeReg64 .x0 (BitVec.ofNat 64 (taggedIovecsTotal segs))).advancePC := by
                        unfold Arm64.execWritev AsmCore.execWritev AsmCore.execRwvCommon
                        dsimp only; rw [hprobe_eq]; dsimp only [Arm64.arm64Abi, AsmCore.SyscallResult.retVal]
                        have ha2_eq : (Arm64.arm64Args s).a2.truncate 32 = ps.fs.readReg32 .x2 := hx2_eq
                        have ha0_eq : (Arm64.arm64Args s).a0.truncate 32 = ps.fs.readReg32 .x0 := hx0_eq
                        rw [ha2_eq, hread_s]; dsimp only
                        simp only [h0_nslt, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hmax, hnr_ne,
                          hva_eq, hngt, ← htot_eq, htot_gt, hanyF, htot_ne, ha0_eq, hfd_eq,
                          agrees_rlimFsize_none h, hloop_eq]
                        cases hfd2 : ps.fs.fs.getFd ((ps.fs.readReg32 .x0).zeroExtend 64) with
                        | none => simp only [Bool.false_eq_true, ↓reduceIte]; rfl
                        | some d =>
                          rw [hfd2] at hpoF; dsimp only [fastWritevPosOverflow] at hpoF
                          simp only [Bool.or_false, hpoF, Bool.false_eq_true, ↓reduceIte]; rfl
                      rw [hexec]
                      exact ⟨retSyscallConc_agrees hagEnd _, keepsFrozen_refl s.mem, rfl,
                        sys_guarded_same
                          ((retSyscallConc_guardedStatic ps1 _).trans hgs1)
                          ((retSyscallConc_fs_mem ps1 _).trans hfm1)⟩

/-! #### `SYS_openat` Helpers & Soundness -/

private theorem metaReadable_of_actual_isLazyFree_false {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} (h : ps.Agrees ρ s) (a : BitVec 64) :
    s.mem.metaReadable a = true := by
  have hlf := h.actual_isLazyFree_false a
  unfold AsmCore.Mem.metaReadable
  cases hc : s.mem.cells a with
  | none => rfl
  | some p =>
    rcases p with ⟨o, perm⟩
    cases o with
    | none => rfl
    | some bv =>
      rcases bv with ⟨b, v⟩
      unfold AsmCore.Mem.isLazyFree at hlf
      rw [hc] at hlf
      dsimp only at hlf
      show (!v.lazyFree) = true
      rw [hlf]; rfl

private theorem canRead1_of_perm_r {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} (h : ps.Agrees ρ s) {a : BitVec 64}
    (hr : (s.mem.perm a).r = true) : s.mem.canRead a 1 = true := by
  simp only [AsmCore.Mem.canRead, AsmCore.Mem.allPerm, AsmCore.Mem.allMetaReadable,
    hr, metaReadable_of_actual_isLazyFree_false h a, Bool.and_self]

private theorem readCStringStaticAux_sound {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} (h : ps.Agrees ρ s) :
    ∀ (fuel : Nat) (ptr : BitVec 64) (acc : List Char) (res : AsmCore.FsResolve String),
      readCStringStaticAux ps ptr fuel acc = some res →
      AsmCore.readCStringAux s.mem ptr fuel acc = res
  | 0, _, _, res, hstep => by
    unfold readCStringStaticAux at hstep; cases hstep; rfl
  | fuel + 1, ptr, acc, res, hstep => by
    unfold readCStringStaticAux at hstep
    by_cases hlim : ptr.toNat < Arm64.USER_VA_LIMIT
    · simp only [hlim, ↓reduceIte] at hstep
      by_cases hr : (ps.fs.mem.perm ptr).r = true
      · simp only [hr, ↓reduceIte] at hstep
        by_cases hc : (ps.memTags.get ptr).isConc = true
        · simp only [hc, ↓reduceIte] at hstep
          have hmp : (ps.fs.mem.perm ptr).mapped = true := by
            cases hp : ps.fs.mem.perm ptr with
            | none => rw [hp] at hr; cases hr
            | some p => rfl
          have hno : ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r ptr :=
            not_inActiveMmap_of_shadow_mapped h hmp
          obtain ⟨hperm, _, hbyte⟩ := h.staticMem ptr hlim hno
          have htag_c : ps.memTags.get ptr = .conc := by
            cases ht : ps.memTags.get ptr with
            | conc => rfl
            | _ => rw [ht] at hc; cases hc
          have hb_eq : s.mem.read8 ptr = ps.fs.mem.read8 ptr := by
            have := hbyte hmp; rw [htag_c] at this; exact this
          have hsr : (s.mem.perm ptr).r = true := by rw [hperm]; exact hr
          have hcr1 : s.mem.canRead ptr 1 = true := canRead1_of_perm_r h hsr
          by_cases hb0 : (ps.fs.mem.read8 ptr == 0#8) = true
          · simp only [hb0, ↓reduceIte] at hstep; injection hstep with hr'; subst hr'
            unfold AsmCore.readCStringAux
            simp only [hsr, hcr1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hb_eq, hb0]
          · have hb0F := Bool.eq_false_iff.mpr hb0
            simp only [hb0F, Bool.false_eq_true, ↓reduceIte] at hstep
            unfold AsmCore.readCStringAux
            simp only [hsr, hcr1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hb_eq, hb0F]
            exact readCStringStaticAux_sound h fuel (ptr + 1#64) _ res hstep
        · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
      · have hrF := Bool.eq_false_iff.mpr hr
        simp only [hrF, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hno : noActiveMmaps ps.mmaps = true
        · simp only [hno, ↓reduceIte] at hstep; injection hstep with hr'; subst hr'
          have hno_r : ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r ptr := by
            intro r hr_mem hact
            have := static_range_not_inActiveMmap h (addr := ptr) (len := 1) (Or.inl hno) 0 (by omega) r hr_mem
            rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
            exact this hact
          obtain ⟨hperm, _, _⟩ := h.staticMem ptr hlim hno_r
          have hsrF : (s.mem.perm ptr).r = false := by rw [hperm]; exact hrF
          unfold AsmCore.readCStringAux
          simp only [hsrF, Bool.not_false, ↓reduceIte]
        · simp only [Bool.eq_false_iff.mpr hno, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
    · simp only [hlim, ↓reduceIte] at hstep; cases hstep

private theorem readCStringRelAux_sound {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} (h : ps.Agrees ρ s)
    {r : MmapRegion} (hr_mem : r ∈ ps.mmaps) (hact : r.active = true) :
    ∀ (fuel : Nat) (off : Nat) (acc : List Char) (res : AsmCore.FsResolve String),
      readCStringRelAux ps r off fuel acc = some res →
      AsmCore.readCStringAux s.mem (ρ r.id + BitVec.ofNat 64 off) fuel acc = res
  | 0, _, _, res, hstep => by
    unfold readCStringRelAux at hstep; cases hstep; rfl
  | fuel + 1, off, acc, res, hstep => by
    unfold readCStringRelAux at hstep
    by_cases hoff : off < r.len
    · simp only [hoff, ↓reduceIte] at hstep
      obtain ⟨hperm, _, hbyte⟩ := h.mmapMem r hr_mem hact off hoff
      by_cases hr : (ps.fs.mem.perm (r.shadowBase + BitVec.ofNat 64 off)).r = true
      · simp only [hr, ↓reduceIte] at hstep
        by_cases hc : (ps.memTags.get (r.shadowBase + BitVec.ofNat 64 off)).isConc = true
        · simp only [hc, ↓reduceIte] at hstep
          have htag_c : ps.memTags.get (r.shadowBase + BitVec.ofNat 64 off) = .conc := by
            cases ht : ps.memTags.get (r.shadowBase + BitVec.ofNat 64 off) with
            | conc => rfl
            | _ => rw [ht] at hc; cases hc
          have hb_eq : s.mem.read8 (ρ r.id + BitVec.ofNat 64 off) =
              ps.fs.mem.read8 (r.shadowBase + BitVec.ofNat 64 off) := by
            rw [htag_c] at hbyte; exact hbyte
          have hsr : (s.mem.perm (ρ r.id + BitVec.ofNat 64 off)).r = true := by
            rw [hperm]; exact hr
          have hcr1 : s.mem.canRead (ρ r.id + BitVec.ofNat 64 off) 1 = true :=
            canRead1_of_perm_r h hsr
          by_cases hb0 : (ps.fs.mem.read8 (r.shadowBase + BitVec.ofNat 64 off) == 0#8) = true
          · simp only [hb0, ↓reduceIte] at hstep; injection hstep with hr'; subst hr'
            unfold AsmCore.readCStringAux
            simp only [hsr, hcr1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hb_eq, hb0]
          · have hb0F := Bool.eq_false_iff.mpr hb0
            simp only [hb0F, Bool.false_eq_true, ↓reduceIte] at hstep
            unfold AsmCore.readCStringAux
            simp only [hsr, hcr1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hb_eq, hb0F]
            have hstep_addr : ρ r.id + BitVec.ofNat 64 off + 1#64 = ρ r.id + BitVec.ofNat 64 (off + 1) := by
              rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            rw [hstep_addr]
            exact readCStringRelAux_sound h hr_mem hact fuel (off + 1) _ res hstep
        · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
      · have hrF := Bool.eq_false_iff.mpr hr
        simp only [hrF, Bool.false_eq_true, ↓reduceIte] at hstep
        injection hstep with hr'; subst hr'
        have hsrF : (s.mem.perm (ρ r.id + BitVec.ofNat 64 off)).r = false := by
          rw [hperm]; exact hrF
        unfold AsmCore.readCStringAux
        simp only [hsrF, Bool.not_false, ↓reduceIte]
    · simp only [hoff, ↓reduceIte] at hstep; cases hstep

private theorem readCStringPartial_sound {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} (h : ps.Agrees ρ s)
    {addr actualAddr : BitVec 64} {tag : RegTag} {res : AsmCore.FsResolve String}
    (htag : tag.agrees ρ addr actualAddr)
    (hr : readCStringPartial ps addr tag = some res) :
    AsmCore.readCString s.mem actualAddr = res := by
  cases tag with
  | unknown => cases hr
  | bytes _ => cases hr
  | negRelPtr _ _ => cases hr
  | conc =>
    have heq : actualAddr = addr := htag
    rw [heq]; exact readCStringStaticAux_sound h AsmCore.PATH_MAX addr [] res hr
  | relPtr id off =>
    unfold readCStringPartial at hr
    dsimp only at hr
    cases hlu : lookupMmapRegion ps.mmaps id with
    | none => rw [hlu] at hr; cases hr
    | some r0 =>
      rw [hlu] at hr; unfold readCStringRelOpt at hr; dsimp only at hr
      by_cases hcond : (r0.active && (addr == shadowBaseOfId id + off)) = true
      · simp only [hcond, ↓reduceIte] at hr
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨hr_mem, hr_id⟩ := lookupMmapRegion_mem hlu
        subst hr_id
        have heq : actualAddr = ρ r0.id + BitVec.ofNat 64 off.toNat := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact htag.2
        rw [heq]
        exact readCStringRelAux_sound h hr_mem hcond.1 AsmCore.PATH_MAX off.toNat [] res hr
      · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte] at hr; cases hr

private def OpenVerdictAgrees : FastOpenVerdict → AsmCore.OpenVerdict → Prop
  | .opened fd1 ff1 cp1, .opened fd2 fs2 cp2 => fd1 = fd2 ∧ ff1.Agrees fs2 ∧ cp1 = cp2
  | .errno e1, .errno e2 => e1 = e2
  | .trap m1, .trap m2 => m1 = m2
  | _, _ => False

private theorem fastCheckOpenFlags_agrees (flags : BitVec 32) :
    match fastCheckOpenFlags flags, AsmCore.checkOpenFlags Arm64.arm64Abi flags with
    | none, none => True
    | some fv, some v => OpenVerdictAgrees fv v
    | _, _ => False := by
  have hodir : Arm64.arm64Abi.oDirectory.truncate 32 = Arm64.O_DIRECTORY_W32 := by decide
  unfold fastCheckOpenFlags AsmCore.checkOpenFlags Arm64.OPENAT_KNOWN_MASK
  dsimp only; rw [hodir]
  by_cases h1 : ((flags &&& ~~~AsmCore.openatKnownMask Arm64.arm64Abi) != 0#32 || (flags &&& 3#32) == 3#32) = true
  · simp only [h1, ↓reduceIte]; exact rfl
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : ((flags &&& AsmCore.O_CREAT_W32) != 0#32 && (flags &&& Arm64.O_DIRECTORY_W32) != 0#32) = true
    · simp only [h2, ↓reduceIte]; exact rfl
    · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte]

private theorem fastOpenatPure_agrees {ff : FastFs} {fs : AsmCore.FsState} (hfs : ff.Agrees fs)
    (dfd : BitVec 32) (rawPath : String) (flags mode mode' : BitVec 32)
    (hmode : ((flags &&& AsmCore.O_CREAT_W32) != 0#32) = true → mode' = mode) :
    OpenVerdictAgrees (fastOpenatPure ff dfd rawPath flags mode)
      (AsmCore.openatPure Arm64.arm64Abi fs dfd rawPath flags mode') := by
  have hchk := fastCheckOpenFlags_agrees flags
  have hodir : Arm64.arm64Abi.oDirectory.truncate 32 = Arm64.O_DIRECTORY_W32 := by decide
  have hnoClosed : fs.hasClosedFreeStdioSlot = false := by
    simp only [AsmCore.FsState.hasClosedFreeStdioSlot, FastFs.isStdioClosed_eq_false hfs,
      Bool.false_and, Bool.or_self]
  unfold fastOpenatPure AsmCore.openatPure
  cases hf : fastCheckOpenFlags flags <;>
    cases hs : AsmCore.checkOpenFlags Arm64.arm64Abi flags <;>
    rw [hf, hs] at hchk
  · dsimp only; rw [hodir, hnoClosed]; simp only [Bool.false_eq_true, ↓reduceIte]
    cases hrc : AsmCore.resolveCwdPath dfd rawPath with
    | trap msg => exact rfl
    | errno err =>
      dsimp only [fastOpenatResolved, fastOpenatAllocErr]
      rw [FastFs.allocFd_agrees hfs]
      cases fs.allocFd <;> exact rfl
    | ok segs =>
      dsimp only [fastOpenatResolved, fastOpenatAllocOk]
      rw [FastFs.allocFd_agrees hfs]
      cases fs.allocFd with
      | none => exact rfl
      | some fd =>
        dsimp only [fastOpenatAfterWalk]
        rw [FastFs.strictAncestorWalkErrno?_agrees hfs rawPath]
        cases AsmCore.strictAncestorWalkErrno? fs rawPath with
        | some err => exact rfl
        | none =>
          dsimp only
          by_cases hc1 : (((flags &&& AsmCore.O_CREAT_W32) != 0#32) && AsmCore.trailingNormSlash rawPath) = true
          · simp only [hc1, ↓reduceIte]; exact rfl
          · simp only [Bool.eq_false_iff.mpr hc1, Bool.false_eq_true, ↓reduceIte]
            by_cases hc2 : (((AsmCore.splitSlash rawPath).filter (!·.isEmpty)).getLast?.any (·.length > AsmCore.NAME_MAX)) = true
            · simp only [hc2, ↓reduceIte]; exact rfl
            · simp only [Bool.eq_false_iff.mpr hc2, Bool.false_eq_true, ↓reduceIte]
              rw [FastFs.getEntry_agrees hfs segs]
              cases fs.getEntry segs with
              | some e =>
                cases e with
                | dir =>
                  dsimp only [fastOpenatEntry]
                  by_cases hd1 : (((flags &&& AsmCore.O_CREAT_W32) != 0#32) &&
                      ((flags &&& AsmCore.O_EXCL_W32) != 0#32) && !AsmCore.trailingNormSlash rawPath) = true
                  · simp only [hd1, ↓reduceIte]; exact rfl
                  · simp only [Bool.eq_false_iff.mpr hd1, Bool.false_eq_true, ↓reduceIte]
                    by_cases hd2 : ((if (flags &&& 3#32) == 0#32 then AsmCore.FdAccessMode.rdonly
                        else if (flags &&& 3#32) == 1#32 then .wronly else .rdwr) != .rdonly ||
                        ((flags &&& AsmCore.O_TRUNC_W32) != 0#32) || ((flags &&& AsmCore.O_CREAT_W32) != 0#32)) = true
                    · simp only [hd2, ↓reduceIte]; exact rfl
                    · simp only [Bool.eq_false_iff.mpr hd2, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨rfl, FastFs.setFd_agrees hfs _ _, rfl⟩
                | file oldBytes =>
                  dsimp only [fastOpenatEntry]
                  by_cases hf1 : (AsmCore.trailingDir rawPath || ((flags &&& Arm64.O_DIRECTORY_W32) != 0#32)) = true
                  · simp only [hf1, ↓reduceIte]; exact rfl
                  · simp only [Bool.eq_false_iff.mpr hf1, Bool.false_eq_true, ↓reduceIte]
                    by_cases hf2 : (((flags &&& AsmCore.O_CREAT_W32) != 0#32) && ((flags &&& AsmCore.O_EXCL_W32) != 0#32)) = true
                    · simp only [hf2, ↓reduceIte]; exact rfl
                    · simp only [Bool.eq_false_iff.mpr hf2, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨rfl, FastFs.setFd_agrees (FastFs.setEntry_agrees hfs _ _) _ _, rfl⟩
              | none =>
                dsimp only [fastOpenatEntry]
                by_cases hcr : (!((flags &&& AsmCore.O_CREAT_W32) != 0#32)) = true
                · simp only [hcr, ↓reduceIte]; exact rfl
                · have hcrF := Bool.eq_false_iff.mpr hcr
                  have hcrT : ((flags &&& AsmCore.O_CREAT_W32) != 0#32) = true := by simpa using hcrF
                  simp only [hcrF, Bool.false_eq_true, ↓reduceIte, hmode hcrT]
                  by_cases hm : ((mode &&& AsmCore.O_CREAT_OWNER_RW_MASK) != AsmCore.O_CREAT_OWNER_RW_MASK) = true
                  · simp only [hm, ↓reduceIte]; exact rfl
                  · simp only [Bool.eq_false_iff.mpr hm, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨rfl, FastFs.setFd_agrees (FastFs.setEntry_agrees hfs _ _) _ _, rfl⟩
  · exact False.elim hchk
  · exact False.elim hchk
  · exact hchk

private theorem fastApplyOpenVerdict_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State} (h : ps.Agrees ρ s)
    {fv : FastOpenVerdict} {v : AsmCore.OpenVerdict}
    (hag : OpenVerdictAgrees fv v)
    (hstep : fastApplyOpenVerdict ps fv = some ps') :
    ps'.Agrees ρ (Arm64.applySyscallResult s (AsmCore.applyOpenVerdict s.mem s.os v)) ∧
      s.mem.KeepsFrozen (Arm64.applySyscallResult s (AsmCore.applyOpenVerdict s.mem s.os v)).mem ∧
      (Arm64.applySyscallResult s (AsmCore.applyOpenVerdict s.mem s.os v)).tpidrEl0 = s.tpidrEl0 ∧
      ps'.guardedStatic = ps.guardedStatic ∧
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps' ∧
        GuardedPreserved ps.guardedStatic s.mem
          (Arm64.applySyscallResult s (AsmCore.applyOpenVerdict s.mem s.os v)).mem) := by
  cases fv with
  | trap _ => cases hstep
  | errno e1 =>
    cases v with
    | opened _ _ _ => exact False.elim hag
    | trap _ => exact False.elim hag
    | errno e2 =>
      have he : e1 = e2 := hag; subst he
      unfold fastApplyOpenVerdict at hstep; injection hstep with hps'; subst hps'
      exact ⟨retSyscallConc_agrees h (-e1), keepsFrozen_refl s.mem, rfl,
        sys_guarded_same_retConc ps (-e1)⟩
  | opened fd1 ff1 cp1 =>
    cases v with
    | errno _ => exact False.elim hag
    | trap _ => exact False.elim hag
    | opened fd2 fs2 cp2 =>
      obtain ⟨hfd, hfs, hcp⟩ := hag; subst hfd; subst hcp
      cases cp1 with
      | none =>
        unfold fastApplyOpenVerdict at hstep; injection hstep with hps'; subst hps'
        exact ⟨retSyscallConc_agrees (psWithFs_agrees h hfs) fd1, keepsFrozen_refl s.mem, rfl,
          sys_guarded_same (by simp) (by simp)⟩
      | some p =>
        unfold fastApplyOpenVerdict at hstep; injection hstep with hps'; subst hps'
        exact ⟨retSyscallConc_agrees (psAppendTrace_agrees (psWithFs_agrees h hfs) [.fileChanged p]) fd1,
          keepsFrozen_refl s.mem, rfl, sys_guarded_same (by simp) (by simp)⟩

private theorem fastExecOpenatPartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    (hstep : fastExecOpenatPartial ps = some ps') :
    ps'.Agrees ρ (Arm64.execOpenat s) ∧
      s.mem.KeepsFrozen (Arm64.execOpenat s).mem ∧
      (Arm64.execOpenat s).tpidrEl0 = s.tpidrEl0 ∧
      ps'.guardedStatic = ps.guardedStatic ∧
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem (Arm64.execOpenat s).mem) := by
  unfold fastExecOpenatPartial at hstep
  split at hstep
  · cases hstep
  rename_i htags_f
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or] at htags_f
  have hx0_eq : (s.readReg64 .x0).truncate 32 = ps.fs.readReg32 .x0 :=
    readReg32_eq_of_low32Conc h (Bool.eq_true_of_ne_false htags_f.1)
  have hx2_eq : (s.readReg64 .x2).truncate 32 = ps.fs.readReg32 .x2 :=
    readReg32_eq_of_low32Conc h (Bool.eq_true_of_ne_false htags_f.2)
  dsimp only at hstep
  split at hstep
  · cases hstep
  rename_i hcreat_mode
  have hmode : ((ps.fs.readReg32 .x2 &&& AsmCore.O_CREAT_W32) != 0#32) = true →
      (s.readReg64 .x3).truncate 32 = ps.fs.readReg32 .x3 := by
    intro hcr
    have ht3 : regTagLow32Conc (ps.getGprTag .x3) = true := by
      cases hb : regTagLow32Conc (ps.getGprTag .x3)
      · rw [hcr, hb] at hcreat_mode; simp at hcreat_mode
      · rfl
    exact readReg32_eq_of_low32Conc h ht3
  have hchk := fastCheckOpenFlags_agrees (ps.fs.readReg32 .x2)
  cases hf : fastCheckOpenFlags (ps.fs.readReg32 .x2) with
  | some fv =>
    rw [hf] at hstep hchk
    cases hs : AsmCore.checkOpenFlags Arm64.arm64Abi (ps.fs.readReg32 .x2) with
    | none => rw [hs] at hchk; exact False.elim hchk
    | some v =>
      rw [hs] at hchk
      have hexec : Arm64.execOpenat s = Arm64.applySyscallResult s (AsmCore.applyOpenVerdict s.mem s.os v) := by
        unfold Arm64.execOpenat AsmCore.execOpenat Arm64.arm64Args; dsimp only
        rw [hx2_eq, hs]
      rw [hexec]; exact fastApplyOpenVerdict_sound h hchk hstep
  | none =>
    rw [hf] at hstep hchk; dsimp only at hstep
    cases hs : AsmCore.checkOpenFlags Arm64.arm64Abi (ps.fs.readReg32 .x2) with
    | some _ => rw [hs] at hchk; exact False.elim hchk
    | none =>
      cases hcs : readCStringPartial ps (ps.fs.readReg64 .x1) (ps.getGprTag .x1) with
      | none => rw [hcs] at hstep; cases hstep
      | some cres =>
        rw [hcs] at hstep; dsimp only at hstep
        have hcs_s := readCStringPartial_sound h (h.readReg64_agrees .x1) hcs
        cases cres with
        | trap _ => cases hstep
        | errno err =>
          dsimp only [fastExecOpenatPath] at hstep
          have halloc := FastFs.allocFd_agrees h.fs
          have hnoClosed : s.os.fs.hasClosedFreeStdioSlot = false := by
            simp only [AsmCore.FsState.hasClosedFreeStdioSlot, FastFs.isStdioClosed_eq_false h.fs,
              Bool.false_and, Bool.or_self]
          cases haf : ps.fs.fs.allocFd with
          | none =>
            rw [haf] at hstep halloc; injection hstep with hps'; subst hps'
            have hexec : Arm64.execOpenat s = (s.writeReg64 .x0 (-AsmCore.EMFILE)).advancePC := by
              unfold Arm64.execOpenat AsmCore.execOpenat Arm64.arm64Args; dsimp only
              rw [hx2_eq, hs, hcs_s, hnoClosed, ← halloc]; rfl
            rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EMFILE), keepsFrozen_refl s.mem, rfl,
              sys_guarded_same_retConc ps (-AsmCore.EMFILE)⟩
          | some fd =>
            rw [haf] at hstep halloc; injection hstep with hps'; subst hps'
            have hexec : Arm64.execOpenat s = (s.writeReg64 .x0 (-err)).advancePC := by
              unfold Arm64.execOpenat AsmCore.execOpenat Arm64.arm64Args; dsimp only
              rw [hx2_eq, hs, hcs_s, hnoClosed, ← halloc]; rfl
            rw [hexec]; exact ⟨retSyscallConc_agrees h (-err), keepsFrozen_refl s.mem, rfl,
              sys_guarded_same_retConc ps (-err)⟩
        | ok rawPath =>
          dsimp only [fastExecOpenatPath] at hstep
          have hnoClosed : s.os.fs.hasClosedFreeStdioSlot = false := by
            simp only [AsmCore.FsState.hasClosedFreeStdioSlot, FastFs.isStdioClosed_eq_false h.fs,
              Bool.false_and, Bool.or_self]
          have hv_ag := fastOpenatPure_agrees h.fs (ps.fs.readReg32 .x0) rawPath
            (ps.fs.readReg32 .x2) (ps.fs.readReg32 .x3) ((s.readReg64 .x3).truncate 32) hmode
          have hexec : Arm64.execOpenat s =
              Arm64.applySyscallResult s (AsmCore.applyOpenVerdict s.mem s.os
                (AsmCore.openatPure Arm64.arm64Abi s.os.fs (ps.fs.readReg32 .x0) rawPath
                  (ps.fs.readReg32 .x2) ((s.readReg64 .x3).truncate 32))) := by
            unfold Arm64.execOpenat AsmCore.execOpenat Arm64.arm64Args; dsimp only
            rw [hx0_eq, hx2_eq, hs, hnoClosed, hcs_s]; rfl
          rw [hexec]; exact fastApplyOpenVerdict_sound h hv_ag hstep

/-! #### `SYS_close`, `SYS_lseek`, `SYS_fstat`, `SYS_ioctl`, `SYS_fcntl` Soundness -/

private theorem fastExecClosePartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    (hstep : fastExecClosePartial ps = some ps') :
    ps'.Agrees ρ (Arm64.execClose s) ∧
      s.mem.KeepsFrozen (Arm64.execClose s).mem ∧
      (Arm64.execClose s).tpidrEl0 = s.tpidrEl0 ∧
      ps'.guardedStatic = ps.guardedStatic ∧
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem (Arm64.execClose s).mem) := by
  unfold fastExecClosePartial at hstep
  split at hstep
  · cases hstep
  rename_i ht0_f
  have hx0_eq : (s.readReg64 .x0).truncate 32 = ps.fs.readReg32 .x0 :=
    readReg32_eq_of_low32Conc h (Bool.eq_true_of_ne_false (by simpa using ht0_f))
  dsimp only at hstep
  by_cases hslt : (ps.fs.readReg32 .x0).slt 0#32 = true
  · simp only [hslt, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
    have hexec : Arm64.execClose s = (s.writeReg64 .x0 (-AsmCore.EBADF)).advancePC := by
      unfold Arm64.execClose AsmCore.execClose Arm64.arm64Args; dsimp only; rw [hx0_eq, hslt]; rfl
    rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EBADF), keepsFrozen_refl s.mem, rfl,
      sys_guarded_same_retConc ps (-AsmCore.EBADF)⟩
  · have hsltF := Bool.eq_false_iff.mpr hslt
    simp only [hsltF, Bool.false_eq_true, ↓reduceIte] at hstep
    have hfd_eq : s.os.fs.fds ((ps.fs.readReg32 .x0).zeroExtend 64) =
        ps.fs.fs.getFd ((ps.fs.readReg32 .x0).zeroExtend 64) := (FastFs.getFd_agrees h.fs _).symm
    cases hfd : ps.fs.fs.getFd ((ps.fs.readReg32 .x0).zeroExtend 64) with
    | none =>
      rw [hfd] at hstep; dsimp only [fastExecCloseFdOpt] at hstep
      by_cases hlt3 : ((ps.fs.readReg32 .x0).zeroExtend 64) < 3#64
      · simp only [hlt3, ↓reduceIte] at hstep; cases hstep
      · simp only [hlt3, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
        have hexec : Arm64.execClose s = (s.writeReg64 .x0 (-AsmCore.EBADF)).advancePC := by
          unfold Arm64.execClose AsmCore.execClose Arm64.arm64Args; dsimp only
          rw [hx0_eq, hsltF, hfd_eq, hfd]; simp only [Bool.false_eq_true, ↓reduceIte, hlt3]; rfl
        rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EBADF), keepsFrozen_refl s.mem, rfl,
          sys_guarded_same_retConc ps (-AsmCore.EBADF)⟩
    | some desc =>
      rw [hfd] at hstep; dsimp only [fastExecCloseFdOpt] at hstep
      by_cases hnk : (desc.kind != .localFile && desc.kind != .localDir) = true
      · simp only [hnk, ↓reduceIte] at hstep; cases hstep
      have hnkF := Bool.eq_false_iff.mpr hnk
      have hstdF : (desc.kind == .stdio) = false := by
        cases hk : desc.kind <;> rw [hk] at hnkF <;> first | rfl | exact absurd hnkF (by decide)
      simp only [hnkF, Bool.false_eq_true, ↓reduceIte] at hstep
      injection hstep with hps'; subst hps'
      have hexec : Arm64.execClose s =
          ((s.setFs (s.os.fs.setFd ((ps.fs.readReg32 .x0).zeroExtend 64) none)).writeReg64 .x0 0#64).advancePC := by
        unfold Arm64.execClose AsmCore.execClose Arm64.arm64Args; dsimp only
        rw [hx0_eq, hsltF, hfd_eq, hfd]; simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hnkF]; rfl
      rw [hexec]
      exact ⟨retSyscallConc_agrees (psWithFs_agrees h (FastFs.setFd_agrees h.fs _ none)) 0#64,
        keepsFrozen_refl s.mem, rfl, sys_guarded_same (by simp) (by simp)⟩

private theorem fastExecLseekPartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    (hstep : fastExecLseekPartial ps = some ps') :
    ps'.Agrees ρ (Arm64.execLseek s) ∧
      s.mem.KeepsFrozen (Arm64.execLseek s).mem ∧
      (Arm64.execLseek s).tpidrEl0 = s.tpidrEl0 ∧
      ps'.guardedStatic = ps.guardedStatic ∧
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem (Arm64.execLseek s).mem) := by
  unfold fastExecLseekPartial at hstep
  split at hstep
  · cases hstep
  rename_i htags_f
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or] at htags_f
  obtain ⟨⟨ht0_ne, ht1⟩, ht2_ne⟩ := htags_f
  have hx0_eq : (s.readReg64 .x0).truncate 32 = ps.fs.readReg32 .x0 :=
    readReg32_eq_of_low32Conc h (Bool.eq_true_of_ne_false ht0_ne)
  have hx1_eq : s.readReg64 .x1 = ps.fs.readReg64 .x1 := by
    have := h.readReg64_agrees .x1; rwa [regTag_eq_conc_of_isConc_ne_false ht1] at this
  have hx2_eq : (s.readReg64 .x2).truncate 32 = ps.fs.readReg32 .x2 :=
    readReg32_eq_of_low32Conc h (Bool.eq_true_of_ne_false ht2_ne)
  dsimp only at hstep
  by_cases hslt : (ps.fs.readReg32 .x0).slt 0#32 = true
  · simp only [hslt, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
    have hexec : Arm64.execLseek s = (s.writeReg64 .x0 (-AsmCore.EBADF)).advancePC := by
      unfold Arm64.execLseek AsmCore.execLseek Arm64.arm64Args; dsimp only; rw [hx0_eq, hslt]; rfl
    rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EBADF), keepsFrozen_refl s.mem, rfl,
      sys_guarded_same_retConc ps (-AsmCore.EBADF)⟩
  · have hsltF := Bool.eq_false_iff.mpr hslt
    simp only [hsltF, Bool.false_eq_true, ↓reduceIte] at hstep
    have hfd_eq : s.os.fs.fds ((ps.fs.readReg32 .x0).zeroExtend 64) =
        ps.fs.fs.getFd ((ps.fs.readReg32 .x0).zeroExtend 64) := (FastFs.getFd_agrees h.fs _).symm
    cases hfd : ps.fs.fs.getFd ((ps.fs.readReg32 .x0).zeroExtend 64) with
    | none =>
      rw [hfd] at hstep; dsimp only [fastExecLseekFdOpt] at hstep
      by_cases hlt3 : ((ps.fs.readReg32 .x0).zeroExtend 64) < 3#64
      · simp only [hlt3, ↓reduceIte] at hstep; cases hstep
      · simp only [hlt3, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
        have hexec : Arm64.execLseek s = (s.writeReg64 .x0 (-AsmCore.EBADF)).advancePC := by
          unfold Arm64.execLseek AsmCore.execLseek Arm64.arm64Args; dsimp only
          rw [hx0_eq, hsltF, hfd_eq, hfd]; simp only [Bool.false_eq_true, ↓reduceIte, hlt3]; rfl
        rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EBADF), keepsFrozen_refl s.mem, rfl,
          sys_guarded_same_retConc ps (-AsmCore.EBADF)⟩
    | some desc =>
      rw [hfd] at hstep; dsimp only [fastExecLseekFdOpt] at hstep
      by_cases hnf : (desc.kind != .localFile) = true
      · simp only [hnf, ↓reduceIte] at hstep; cases hstep
      have hnfF := Bool.eq_false_iff.mpr hnf
      have hstdF : (desc.kind == .stdio) = false := by
        cases hk : desc.kind <;> rw [hk] at hnfF <;> first | rfl | exact absurd hnfF (by decide)
      have hdirF : (desc.kind == .localDir) = false := by
        cases hk : desc.kind <;> rw [hk] at hnfF <;> first | rfl | exact absurd hnfF (by decide)
      simp only [hnfF, Bool.false_eq_true, ↓reduceIte] at hstep
      have hfiles_eq : s.os.fs.files desc.path = ps.fs.fs.files desc.path :=
        (FastFs.files_agrees h.fs desc.path).symm
      by_cases hdh : (ps.fs.readReg32 .x2 == 3#32 || ps.fs.readReg32 .x2 == 4#32) = true
      · simp only [hdh, ↓reduceIte] at hstep
        by_cases hge : decide ((ps.fs.readReg64 .x1).toInt ≥ lseekEntryLen (ps.fs.fs.files desc.path)) = true
        · simp only [hge, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
          have hexec : Arm64.execLseek s = (s.writeReg64 .x0 (-AsmCore.ENXIO)).advancePC := by
            unfold Arm64.execLseek AsmCore.execLseek Arm64.arm64Args; dsimp only
            rw [hx0_eq, hx1_eq, hx2_eq, hsltF, hfd_eq, hfd]; dsimp only; rw [hfiles_eq]
            cases hfl : ps.fs.fs.files desc.path with
            | none =>
              rw [hfl] at hge; dsimp only [lseekEntryLen] at hge ⊢
              simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hdirF, hnfF, hdh]
              rw [decide_eq_true (of_decide_eq_true hge)]; rfl
            | some e =>
              cases e with
              | dir =>
                rw [hfl] at hge; dsimp only [lseekEntryLen] at hge ⊢
                simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hdirF, hnfF, hdh]
                rw [decide_eq_true (of_decide_eq_true hge)]; rfl
              | file bs =>
                rw [hfl] at hge; dsimp only [lseekEntryLen] at hge ⊢
                simp only [Int.ofNat_eq_natCast] at hge
                simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hdirF, hnfF, hdh]
                rw [decide_eq_true (of_decide_eq_true hge)]; rfl
          rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.ENXIO), keepsFrozen_refl s.mem, rfl,
            sys_guarded_same_retConc ps (-AsmCore.ENXIO)⟩
        · simp only [Bool.eq_false_iff.mpr hge, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
      · have hdhF := Bool.eq_false_iff.mpr hdh
        simp only [hdhF, Bool.false_eq_true, ↓reduceIte] at hstep
        cases hbo :
            (if ps.fs.readReg32 .x2 == 0#32 then some (0 : Int)
             else if ps.fs.readReg32 .x2 == 1#32 then some (Int.ofNat desc.offset)
             else if ps.fs.readReg32 .x2 == 2#32 then some (lseekEntryLen (ps.fs.fs.files desc.path))
             else none) with
        | none =>
          rw [hbo] at hstep; dsimp only at hstep; injection hstep with hps'; subst hps'
          have hexec : Arm64.execLseek s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
            unfold Arm64.execLseek AsmCore.execLseek Arm64.arm64Args; dsimp only
            rw [hx0_eq, hx1_eq, hx2_eq, hsltF, hfd_eq, hfd]; dsimp only; rw [hfiles_eq]
            cases hfl : ps.fs.fs.files desc.path with
            | none =>
              rw [hfl] at hbo; dsimp only [lseekEntryLen] at hbo ⊢
              simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hdirF, hnfF, hdhF]; rw [hbo]; rfl
            | some e =>
              cases e with
              | dir =>
                rw [hfl] at hbo; dsimp only [lseekEntryLen] at hbo ⊢
                simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hdirF, hnfF, hdhF]; rw [hbo]; rfl
              | file bs =>
                rw [hfl] at hbo; dsimp only [lseekEntryLen] at hbo ⊢
                simp only [Int.ofNat_eq_natCast] at hbo
                simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hdirF, hnfF, hdhF, Int.ofNat_eq_natCast]; rw [hbo]; rfl
          rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
            sys_guarded_same_retConc ps (-AsmCore.EINVAL)⟩
        | some base =>
          rw [hbo] at hstep; dsimp only at hstep
          by_cases hinv : (decide (base + (ps.fs.readReg64 .x1).toInt < 0) ||
              decide (base + (ps.fs.readReg64 .x1).toInt ≥ 2 ^ 63)) = true
          · simp only [hinv, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
            have hexec : Arm64.execLseek s = (s.writeReg64 .x0 (-AsmCore.EINVAL)).advancePC := by
              unfold Arm64.execLseek AsmCore.execLseek Arm64.arm64Args; dsimp only
              rw [hx0_eq, hx1_eq, hx2_eq, hsltF, hfd_eq, hfd]; dsimp only; rw [hfiles_eq]
              cases hfl : ps.fs.fs.files desc.path with
              | none =>
                rw [hfl] at hbo; dsimp only [lseekEntryLen] at hbo ⊢
                simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hdirF, hnfF, hdhF]; rw [hbo]
                simp only [hinv, ↓reduceIte]; rfl
              | some e =>
                cases e with
                | dir =>
                  rw [hfl] at hbo; dsimp only [lseekEntryLen] at hbo ⊢
                  simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hdirF, hnfF, hdhF]; rw [hbo]
                  simp only [hinv, ↓reduceIte]; rfl
                | file bs =>
                  rw [hfl] at hbo; dsimp only [lseekEntryLen] at hbo ⊢
                  simp only [Int.ofNat_eq_natCast] at hbo
                  simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hdirF, hnfF, hdhF, Int.ofNat_eq_natCast]; rw [hbo]
                  simp only [hinv, ↓reduceIte]; rfl
            rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EINVAL), keepsFrozen_refl s.mem, rfl,
              sys_guarded_same_retConc ps (-AsmCore.EINVAL)⟩
          · have hinvF := Bool.eq_false_iff.mpr hinv
            simp only [hinvF, Bool.false_eq_true, ↓reduceIte] at hstep
            by_cases hsafe : decide (base + (ps.fs.readReg64 .x1).toInt ≥
                Int.ofNat AsmCore.FS_SAFE_MAX_FILESIZE) = true
            · simp only [hsafe, ↓reduceIte] at hstep; cases hstep
            have hsafeF := Bool.eq_false_iff.mpr hsafe
            simp only [hsafeF, Bool.false_eq_true, ↓reduceIte] at hstep
            injection hstep with hps'; subst hps'
            have hexec : Arm64.execLseek s =
                ((s.setFs (s.os.fs.setFd ((ps.fs.readReg32 .x0).zeroExtend 64)
                  (some { desc with offset := (base + (ps.fs.readReg64 .x1).toInt).toNat }))).writeReg64
                  .x0 (BitVec.ofNat 64 (base + (ps.fs.readReg64 .x1).toInt).toNat)).advancePC := by
              unfold Arm64.execLseek AsmCore.execLseek Arm64.arm64Args; dsimp only
              rw [hx0_eq, hx1_eq, hx2_eq, hsltF, hfd_eq, hfd]; dsimp only; rw [hfiles_eq]
              cases hfl : ps.fs.fs.files desc.path with
              | none =>
                rw [hfl] at hbo; dsimp only [lseekEntryLen] at hbo ⊢
                simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hdirF, hnfF, hdhF]; rw [hbo]
                simp only [hinvF, hsafeF, Bool.false_eq_true, ↓reduceIte]; rfl
              | some e =>
                cases e with
                | dir =>
                  rw [hfl] at hbo; dsimp only [lseekEntryLen] at hbo ⊢
                  simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hdirF, hnfF, hdhF]; rw [hbo]
                  simp only [hinvF, hsafeF, Bool.false_eq_true, ↓reduceIte]; rfl
                | file bs =>
                  rw [hfl] at hbo; dsimp only [lseekEntryLen] at hbo ⊢
                  simp only [Int.ofNat_eq_natCast] at hbo hsafeF
                  simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hdirF, hnfF, hdhF, Int.ofNat_eq_natCast]; rw [hbo]
                  simp only [hinvF, hsafeF, Bool.false_eq_true, ↓reduceIte]; rfl
            rw [hexec]
            exact ⟨retSyscallConc_agrees (psWithFs_agrees h (FastFs.setFd_agrees h.fs _ _)) _,
              keepsFrozen_refl s.mem, rfl, sys_guarded_same (by simp) (by simp)⟩

private theorem fastExecFstatPartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    (hstep : fastExecFstatPartial ps = some ps') :
    ps'.Agrees ρ (Arm64.execFstat s) ∧
      s.mem.KeepsFrozen (Arm64.execFstat s).mem ∧
      (Arm64.execFstat s).tpidrEl0 = s.tpidrEl0 ∧
      ps'.guardedStatic = ps.guardedStatic ∧
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem (Arm64.execFstat s).mem) := by
  unfold fastExecFstatPartial at hstep
  split at hstep
  · cases hstep
  rename_i ht0_f
  have hx0_eq : (s.readReg64 .x0).truncate 32 = ps.fs.readReg32 .x0 :=
    readReg32_eq_of_low32Conc h (Bool.eq_true_of_ne_false (by simpa using ht0_f))
  dsimp only at hstep
  by_cases hslt : (ps.fs.readReg32 .x0).slt 0#32 = true
  · simp only [hslt, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
    have hexec : Arm64.execFstat s = (s.writeReg64 .x0 (-AsmCore.EBADF)).advancePC := by
      unfold Arm64.execFstat AsmCore.execFstat Arm64.arm64Args; dsimp only; rw [hx0_eq, hslt]; rfl
    rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EBADF), keepsFrozen_refl s.mem, rfl,
      sys_guarded_same_retConc ps (-AsmCore.EBADF)⟩
  · have hsltF := Bool.eq_false_iff.mpr hslt
    simp only [hsltF, Bool.false_eq_true, ↓reduceIte] at hstep
    have hfd_eq : s.os.fs.fds ((ps.fs.readReg32 .x0).zeroExtend 64) =
        ps.fs.fs.getFd ((ps.fs.readReg32 .x0).zeroExtend 64) := (FastFs.getFd_agrees h.fs _).symm
    cases hfd : ps.fs.fs.getFd ((ps.fs.readReg32 .x0).zeroExtend 64) with
    | none =>
      rw [hfd] at hstep; dsimp only [fastExecFstatFdOpt] at hstep
      by_cases hlt3 : ((ps.fs.readReg32 .x0).zeroExtend 64) < 3#64
      · simp only [hlt3, ↓reduceIte] at hstep; cases hstep
      · simp only [hlt3, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
        have hexec : Arm64.execFstat s = (s.writeReg64 .x0 (-AsmCore.EBADF)).advancePC := by
          unfold Arm64.execFstat AsmCore.execFstat Arm64.arm64Args; dsimp only
          rw [hx0_eq, hsltF, hfd_eq, hfd]; simp only [Bool.false_eq_true, ↓reduceIte, hlt3]; rfl
        rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EBADF), keepsFrozen_refl s.mem, rfl,
          sys_guarded_same_retConc ps (-AsmCore.EBADF)⟩
    | some desc =>
      rw [hfd] at hstep; dsimp only [fastExecFstatFdOpt] at hstep
      by_cases hnk : (desc.kind != .localFile && desc.kind != .localDir) = true
      · simp only [hnk, ↓reduceIte] at hstep; cases hstep
      have hnkF := Bool.eq_false_iff.mpr hnk
      have hstdF : (desc.kind == .stdio) = false := by
        cases hk : desc.kind <;> rw [hk] at hnkF <;> first | rfl | exact absurd hnkF (by decide)
      simp only [hnkF, Bool.false_eq_true, ↓reduceIte] at hstep
      have hfiles_eq : s.os.fs.files desc.path = ps.fs.fs.files desc.path :=
        (FastFs.files_agrees h.fs desc.path).symm
      generalize hentry_def :
        (if desc.kind == .localDir then AsmCore.FsEntry.dir
         else (ps.fs.fs.files desc.path).getD (.file [])) = entry at hstep
      generalize hstat_def : Arm64.encodeLinuxStat entry = statBytes at hstep
      cases hw : ps.writeBytesConcrete? (ps.fs.readReg64 .x1) (ps.getGprTag .x1) statBytes with
      | none => rw [hw] at hstep; cases hstep
      | some ps1 =>
        rw [hw] at hstep; dsimp only at hstep
        injection hstep with hps'; subst hps'
        obtain ⟨hcw, hkf1, hag1⟩ := ps.writeBytesConcrete?_sound h (h.readReg64_agrees .x1) hw
        obtain ⟨hgs1, hperm1, hgp1⟩ := ps.writeBytesConcrete?_guarded h (h.readReg64_agrees .x1) hw
        have hexec : Arm64.execFstat s =
            ((s.setMem (s.mem.writeBytes (s.readReg64 .x1) statBytes)).writeReg64
              .x0 0#64).advancePC := by
          unfold Arm64.execFstat AsmCore.execFstat Arm64.arm64Args Arm64.arm64Abi
          dsimp only; rw [hx0_eq, hsltF, hfd_eq, hfd]; dsimp only
          simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hnkF, hfiles_eq, hentry_def, hstat_def]
          simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
        rw [hexec]
        exact ⟨retSyscallConc_agrees hag1 0#64, hkf1, rfl,
          sys_guarded_write_post hgs1 hperm1 hgp1
            (retSyscallConc_guardedStatic ps1 0#64) (retSyscallConc_fs_mem ps1 0#64)⟩

private theorem fastExecIoctlPartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    (hstep : fastExecIoctlPartial ps = some ps') :
    ps'.Agrees ρ (Arm64.execIoctl s) ∧
      s.mem.KeepsFrozen (Arm64.execIoctl s).mem ∧
      (Arm64.execIoctl s).tpidrEl0 = s.tpidrEl0 ∧
      ps'.guardedStatic = ps.guardedStatic ∧
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem (Arm64.execIoctl s).mem) := by
  unfold fastExecIoctlPartial at hstep
  split at hstep
  · cases hstep
  rename_i htags_f
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or] at htags_f
  have hx0_eq : (s.readReg64 .x0).truncate 32 = ps.fs.readReg32 .x0 :=
    readReg32_eq_of_low32Conc h (Bool.eq_true_of_ne_false htags_f.1)
  have hx1_eq : (s.readReg64 .x1).truncate 32 = ps.fs.readReg32 .x1 :=
    readReg32_eq_of_low32Conc h (Bool.eq_true_of_ne_false htags_f.2)
  dsimp only at hstep
  by_cases hslt : (ps.fs.readReg32 .x0).slt 0#32 = true
  · simp only [hslt, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
    have hexec : Arm64.execIoctl s = (s.writeReg64 .x0 (-AsmCore.EBADF)).advancePC := by
      unfold Arm64.execIoctl AsmCore.execIoctl Arm64.arm64Args; dsimp only; rw [hx0_eq, hslt]; rfl
    rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EBADF), keepsFrozen_refl s.mem, rfl,
      sys_guarded_same_retConc ps (-AsmCore.EBADF)⟩
  · have hsltF := Bool.eq_false_iff.mpr hslt
    simp only [hsltF, Bool.false_eq_true, ↓reduceIte] at hstep
    have hfd_eq : s.os.fs.fds ((ps.fs.readReg32 .x0).zeroExtend 64) =
        ps.fs.fs.getFd ((ps.fs.readReg32 .x0).zeroExtend 64) := (FastFs.getFd_agrees h.fs _).symm
    cases hfd : ps.fs.fs.getFd ((ps.fs.readReg32 .x0).zeroExtend 64) with
    | none =>
      rw [hfd] at hstep; dsimp only [fastExecIoctlFdOpt] at hstep
      by_cases hlt3 : ((ps.fs.readReg32 .x0).zeroExtend 64) < 3#64
      · simp only [hlt3, ↓reduceIte] at hstep; cases hstep
      · simp only [hlt3, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
        have hexec : Arm64.execIoctl s = (s.writeReg64 .x0 (-AsmCore.EBADF)).advancePC := by
          unfold Arm64.execIoctl AsmCore.execIoctl Arm64.arm64Args; dsimp only
          rw [hx0_eq, hsltF, hfd_eq, hfd]; simp only [Bool.false_eq_true, ↓reduceIte, hlt3]; rfl
        rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EBADF), keepsFrozen_refl s.mem, rfl,
          sys_guarded_same_retConc ps (-AsmCore.EBADF)⟩
    | some desc =>
      rw [hfd] at hstep; dsimp only [fastExecIoctlFdOpt] at hstep
      by_cases hclx : ((desc.kind == .localFile || desc.kind == .localDir) &&
          (ps.fs.readReg32 .x1 == AsmCore.FIOCLEX_W32 || ps.fs.readReg32 .x1 == AsmCore.FIONCLEX_W32)) = true
      · simp only [hclx, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
        have hclx3 : ((desc.kind == .localFile || desc.kind == .localDir || desc.kind == .stdio) &&
            (ps.fs.readReg32 .x1 == AsmCore.FIOCLEX_W32 || ps.fs.readReg32 .x1 == AsmCore.FIONCLEX_W32)) = true := by
          cases hk : desc.kind <;> simp_all
        have hexec : Arm64.execIoctl s =
            ((s.setFs (s.os.fs.setFd ((ps.fs.readReg32 .x0).zeroExtend 64)
              (some { desc with cloexec := ps.fs.readReg32 .x1 == AsmCore.FIOCLEX_W32 }))).writeReg64
              .x0 0#64).advancePC := by
          unfold Arm64.execIoctl AsmCore.execIoctl Arm64.arm64Args; dsimp only
          rw [hx0_eq, hx1_eq, hsltF, hfd_eq, hfd]; simp only [Bool.false_eq_true, ↓reduceIte, hclx3]; rfl
        rw [hexec]
        exact ⟨retSyscallConc_agrees (psWithFs_agrees h (FastFs.setFd_agrees h.fs _ _)) 0#64,
          keepsFrozen_refl s.mem, rfl, sys_guarded_same (by simp) (by simp)⟩
      · have hclxF := Bool.eq_false_iff.mpr hclx
        simp only [hclxF, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hnf : (desc.kind != .localFile) = true
        · simp only [hnf, ↓reduceIte] at hstep; cases hstep
        have hnfF := Bool.eq_false_iff.mpr hnf
        have hstdF : (desc.kind == .stdio) = false := by
          cases hk : desc.kind <;> rw [hk] at hnfF <;> first | rfl | exact absurd hnfF (by decide)
        have hclx3F : ((desc.kind == .localFile || desc.kind == .localDir || desc.kind == .stdio) &&
            (ps.fs.readReg32 .x1 == AsmCore.FIOCLEX_W32 || ps.fs.readReg32 .x1 == AsmCore.FIONCLEX_W32)) = false := by
          rw [hstdF, Bool.or_false]; exact hclxF
        simp only [hnfF, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hfr : (ps.fs.readReg32 .x1 == AsmCore.FIONREAD_W32) = true
        · simp only [hfr, ↓reduceIte] at hstep
          have hfbytes := FastFs.fdBytes_agrees h.fs desc
          let avail : BitVec 32 :=
            BitVec.ofNat 32 (ps.fs.fs.fdBytes desc).length - BitVec.ofNat 32 desc.offset
          have hlen4 : (AsmCore.leBytes32 avail).length = 4 := rfl
          cases hw : ps.writeBytesConcrete? (ps.fs.readReg64 .x2) (ps.getGprTag .x2)
              (AsmCore.leBytes32 avail) with
          | none => rw [hw] at hstep; cases hstep
          | some ps1 =>
            rw [hw] at hstep; dsimp only at hstep
            injection hstep with hps'; subst hps'
            obtain ⟨hcw, hkf1, hag1⟩ := ps.writeBytesConcrete?_sound h (h.readReg64_agrees .x2) hw
            obtain ⟨hgs1, hperm1, hgp1⟩ := ps.writeBytesConcrete?_guarded h (h.readReg64_agrees .x2) hw
            have hlim := writeBytesConcrete?_addr_le_userVaLimit h (h.readReg64_agrees .x2) hw
            rw [hlen4] at hcw hlim
            have hwrap : decide ((s.readReg64 .x2).toNat + 4 ≤ 2 ^ 64) = true := by
              apply decide_eq_true; unfold Arm64.USER_VA_LIMIT at hlim; omega
            have hexec : Arm64.execIoctl s =
                ((s.setMem (s.mem.writeBytes (s.readReg64 .x2) (AsmCore.leBytes32 avail))).writeReg64
                  .x0 0#64).advancePC := by
              unfold Arm64.execIoctl AsmCore.execIoctl Arm64.arm64Args; dsimp only
              rw [hx0_eq, hx1_eq, hsltF, hfd_eq, hfd]
              simp only [Bool.false_eq_true, ↓reduceIte, hclx3F]
              simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hnfF, hfr, hwrap, hcw,
                Bool.not_true, Bool.or_self, ← hfbytes]; rfl
            rw [hexec]
            exact ⟨retSyscallConc_agrees hag1 0#64, hkf1, rfl,
              sys_guarded_write_post hgs1 hperm1 hgp1
                (retSyscallConc_guardedStatic ps1 0#64) (retSyscallConc_fs_mem ps1 0#64)⟩
        · have hfrF := Bool.eq_false_iff.mpr hfr
          simp only [hfrF, Bool.false_eq_true, ↓reduceIte] at hstep
          by_cases htty : AsmCore.isTtyOnlyIoctl (ps.fs.readReg32 .x1) = true
          · simp only [htty, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
            have hexec : Arm64.execIoctl s = (s.writeReg64 .x0 (-AsmCore.ENOTTY)).advancePC := by
              unfold Arm64.execIoctl AsmCore.execIoctl Arm64.arm64Args; dsimp only
              rw [hx0_eq, hx1_eq, hsltF, hfd_eq, hfd]
              simp only [Bool.false_eq_true, ↓reduceIte, hclx3F]
              simp only [Bool.false_eq_true, ↓reduceIte, hstdF, hnfF, hfrF, htty]; rfl
            rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.ENOTTY), keepsFrozen_refl s.mem, rfl,
              sys_guarded_same_retConc ps (-AsmCore.ENOTTY)⟩
          · simp only [Bool.eq_false_iff.mpr htty, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep

private theorem fastExecFcntlPartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s)
    (hstep : fastExecFcntlPartial ps = some ps') :
    ps'.Agrees ρ (Arm64.execFcntl s) ∧
      s.mem.KeepsFrozen (Arm64.execFcntl s).mem ∧
      (Arm64.execFcntl s).tpidrEl0 = s.tpidrEl0 ∧
      ps'.guardedStatic = ps.guardedStatic ∧
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem (Arm64.execFcntl s).mem) := by
  unfold fastExecFcntlPartial at hstep
  split at hstep
  · cases hstep
  rename_i htags_f
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or] at htags_f
  have hx0_eq : (s.readReg64 .x0).truncate 32 = ps.fs.readReg32 .x0 :=
    readReg32_eq_of_low32Conc h (Bool.eq_true_of_ne_false htags_f.1)
  have hx1_eq : (s.readReg64 .x1).truncate 32 = ps.fs.readReg32 .x1 :=
    readReg32_eq_of_low32Conc h (Bool.eq_true_of_ne_false htags_f.2)
  dsimp only at hstep
  by_cases hslt : (ps.fs.readReg32 .x0).slt 0#32 = true
  · simp only [hslt, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
    have hexec : Arm64.execFcntl s = (s.writeReg64 .x0 (-AsmCore.EBADF)).advancePC := by
      unfold Arm64.execFcntl AsmCore.execFcntl Arm64.arm64Args; dsimp only; rw [hx0_eq, hslt]; rfl
    rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EBADF), keepsFrozen_refl s.mem, rfl,
      sys_guarded_same_retConc ps (-AsmCore.EBADF)⟩
  · have hsltF := Bool.eq_false_iff.mpr hslt
    simp only [hsltF, Bool.false_eq_true, ↓reduceIte] at hstep
    have hfd_eq : s.os.fs.fds ((ps.fs.readReg32 .x0).zeroExtend 64) =
        ps.fs.fs.getFd ((ps.fs.readReg32 .x0).zeroExtend 64) := (FastFs.getFd_agrees h.fs _).symm
    cases hfd : ps.fs.fs.getFd ((ps.fs.readReg32 .x0).zeroExtend 64) with
    | none =>
      rw [hfd] at hstep; dsimp only [fastExecFcntlFdOpt] at hstep
      by_cases hlt3 : ((ps.fs.readReg32 .x0).zeroExtend 64) < 3#64
      · simp only [hlt3, ↓reduceIte] at hstep; cases hstep
      · simp only [hlt3, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
        have hexec : Arm64.execFcntl s = (s.writeReg64 .x0 (-AsmCore.EBADF)).advancePC := by
          unfold Arm64.execFcntl AsmCore.execFcntl Arm64.arm64Args; dsimp only
          rw [hx0_eq, hsltF, hfd_eq, hfd]; simp only [Bool.false_eq_true, ↓reduceIte, hlt3]; rfl
        rw [hexec]; exact ⟨retSyscallConc_agrees h (-AsmCore.EBADF), keepsFrozen_refl s.mem, rfl,
          sys_guarded_same_retConc ps (-AsmCore.EBADF)⟩
    | some desc =>
      rw [hfd] at hstep; dsimp only [fastExecFcntlFdOpt] at hstep
      by_cases hnk : (!(desc.kind == .localFile || desc.kind == .localDir)) = true
      · simp only [hnk, ↓reduceIte] at hstep; cases hstep
      have hnkF := Bool.eq_false_iff.mpr hnk
      have hnk3F : (!(desc.kind == .localFile || desc.kind == .localDir || desc.kind == .stdio)) = false := by
        cases hk : desc.kind <;> simp_all
      simp only [hnkF, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hget : (ps.fs.readReg32 .x1 == AsmCore.F_GETFD_W32) = true
      · simp only [hget, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
        have hexec : Arm64.execFcntl s =
            (s.writeReg64 .x0 (if desc.cloexec then 1#64 else 0#64)).advancePC := by
          unfold Arm64.execFcntl AsmCore.execFcntl Arm64.arm64Args; dsimp only
          rw [hx0_eq, hx1_eq, hsltF, hfd_eq, hfd]; simp only [Bool.false_eq_true, ↓reduceIte, hnk3F, hget]; rfl
        rw [hexec]; exact ⟨retSyscallConc_agrees h _, keepsFrozen_refl s.mem, rfl,
          sys_guarded_same_retConc ps _⟩
      · have hgetF := Bool.eq_false_iff.mpr hget
        simp only [hgetF, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hset : (ps.fs.readReg32 .x1 == AsmCore.F_SETFD_W32) = true
        · simp only [hset, ↓reduceIte] at hstep
          split at hstep
          · cases hstep
          rename_i ht2_f
          have ht2 : ps.getGprTag .x2 = .conc := by
            simp only [Bool.not_eq_true'] at ht2_f
            exact regTag_eq_conc_of_isConc_ne_false ht2_f
          have hx2_eq : s.readReg64 .x2 = ps.fs.readReg64 .x2 := by
            have := h.readReg64_agrees .x2; rwa [ht2] at this
          injection hstep with hps'; subst hps'
          have hexec : Arm64.execFcntl s =
              ((s.setFs (s.os.fs.setFd ((ps.fs.readReg32 .x0).zeroExtend 64)
                (some { desc with cloexec := (ps.fs.readReg64 .x2 &&& 1#64) != 0#64 }))).writeReg64
                .x0 0#64).advancePC := by
            unfold Arm64.execFcntl AsmCore.execFcntl Arm64.arm64Args; dsimp only
            rw [hx0_eq, hx1_eq, hx2_eq, hsltF, hfd_eq, hfd]
            simp only [Bool.false_eq_true, ↓reduceIte, hnk3F, hgetF, hset]; rfl
          rw [hexec]
          exact ⟨retSyscallConc_agrees (psWithFs_agrees h (FastFs.setFd_agrees h.fs _ _)) 0#64,
            keepsFrozen_refl s.mem, rfl, sys_guarded_same (by simp) (by simp)⟩
        · simp only [Bool.eq_false_iff.mpr hset, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep

/-! ## 8. Master Soundness & Constant-Time Soundness Theorems -/

/-- Guarded single-step soundness theorem for `fastExecSyscallPartial`: in addition to
    `Agrees` and `KeepsFrozen`, preserves `guardedStatic`, `GuardedStaticMapped`, and
    `GuardedPreserved` across all 25 modeled syscalls (including demonic `SYS_mmap`). -/
theorem fastExecSyscallPartial_guarded_step_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hfetch : Arm64.Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16))
    (hstep : fastExecSyscallPartial ps = some ps') :
    s.status = .Running ∧
    (∃ s', Arm64.Step Arm64.Program.pureMem s s') ∧
    (∀ s', Arm64.Step Arm64.Program.pureMem s s' →
      ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) := by
  unfold fastExecSyscallPartial at hstep
  by_cases hpre : (!isRunningStatus ps.fs.status || !(ps.getGprTag .x8).isConc) = true
  · simp only [hpre, ↓reduceIte] at hstep; cases hstep
  have hpreF := Bool.eq_false_iff.mpr hpre
  simp only [hpreF, Bool.false_eq_true, ↓reduceIte] at hstep
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hpreF
  obtain ⟨hrun_b, ht8_f⟩ := hpreF
  have ht8 : ps.getGprTag .x8 = .conc := by
    cases htg : ps.getGprTag .x8 with
    | conc => rfl
    | _ => simp [htg, RegTag.isConc] at ht8_f
  have hrun : s.status = .Running := by
    rw [hag.status]
    exact (isRunningStatus_eq_true_iff _).mp hrun_b
  have hx8_eq : s.readReg64 .x8 = ps.fs.readReg64 .x8 := by
    have := hag.readReg64_agrees .x8; rwa [ht8] at this
  by_cases h1 : (ps.fs.readReg64 .x8 == Arm64.SYS_READ) = true
  · simp only [h1, ↓reduceIte] at hstep
    obtain ⟨hag', hkf, htp, hgs, hgm⟩ := fastExecReadPartial_sound hag hstep
    exact step_of_evalSvcRel_det_guarded hrun hfetch
      (fun _ => standard_dispatch_read (hx8_eq.trans (beq_iff_eq.mp h1))) hag' hkf htp hgs hgm
  simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases h2 : (ps.fs.readReg64 .x8 == Arm64.SYS_WRITE) = true
  · simp only [h2, ↓reduceIte] at hstep
    obtain ⟨hag', hkf, htp, hgs, hgm⟩ := fastExecWritePartial_sound hag hstep
    exact step_of_evalSvcRel_det_guarded hrun hfetch
      (fun _ => standard_dispatch_write (hx8_eq.trans (beq_iff_eq.mp h2))) hag' hkf htp hgs hgm
  simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases h3 : (ps.fs.readReg64 .x8 == Arm64.SYS_WRITEV) = true
  · simp only [h3, ↓reduceIte] at hstep
    obtain ⟨hag', hkf, htp, hgs, hgm⟩ := fastExecWritevPartial_sound hag hstep
    exact step_of_evalSvcRel_det_guarded hrun hfetch
      (fun _ => standard_dispatch_writev (hx8_eq.trans (beq_iff_eq.mp h3))) hag' hkf htp hgs hgm
  simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases h4 : (ps.fs.readReg64 .x8 == Arm64.SYS_MMAP) = true
  · simp only [h4, ↓reduceIte] at hstep
    exact fastExecMmapPartial_sound hag hrun hfetch (hx8_eq.trans (beq_iff_eq.mp h4)) hstep
  simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases h5 : (ps.fs.readReg64 .x8 == Arm64.SYS_MUNMAP) = true
  · simp only [h5, ↓reduceIte] at hstep
    obtain ⟨hag', hkf, htp, hgs, hgm⟩ := fastExecMunmapPartial_sound hag hstep
    exact step_of_evalSvcRel_det_guarded hrun hfetch
      (fun _ => standard_dispatch_munmap (hx8_eq.trans (beq_iff_eq.mp h5))) hag' hkf htp hgs hgm
  simp only [Bool.eq_false_iff.mpr h5, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases h6 : (ps.fs.readReg64 .x8 == Arm64.SYS_BRK) = true
  · simp only [h6, ↓reduceIte] at hstep
    obtain ⟨hag', hkf, htp, hgs, hgm⟩ := fastExecBrkPartial_sound hag hstep
    exact step_of_evalSvcRel_det_guarded hrun hfetch
      (fun _ => standard_dispatch_brk (hx8_eq.trans (beq_iff_eq.mp h6))) hag' hkf htp hgs hgm
  simp only [Bool.eq_false_iff.mpr h6, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases h7 : (ps.fs.readReg64 .x8 == Arm64.SYS_MPROTECT) = true
  · simp only [h7, ↓reduceIte] at hstep
    obtain ⟨hag', hkf, htp, hgs, hgm⟩ := fastExecMprotectPartial_sound hag hstep
    exact step_of_evalSvcRel_det_guarded hrun hfetch
      (fun _ => standard_dispatch_mprotect (hx8_eq.trans (beq_iff_eq.mp h7))) hag' hkf htp hgs hgm
  simp only [Bool.eq_false_iff.mpr h7, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases h8 : (ps.fs.readReg64 .x8 == Arm64.SYS_MADVISE) = true
  · simp only [h8, ↓reduceIte] at hstep
    obtain ⟨hag', hkf, htp, hgs, hgm⟩ := fastExecMadvisePartial_sound hag hstep
    exact step_of_evalSvcRel_det_guarded hrun hfetch
      (fun _ => standard_dispatch_madvise (hx8_eq.trans (beq_iff_eq.mp h8))) hag' hkf htp hgs hgm
  simp only [Bool.eq_false_iff.mpr h8, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases h9 : (ps.fs.readReg64 .x8 == Arm64.SYS_OPENAT) = true
  · simp only [h9, ↓reduceIte] at hstep
    obtain ⟨hag', hkf, htp, hgs, hgm⟩ := fastExecOpenatPartial_sound hag hstep
    exact step_of_evalSvcRel_det_guarded hrun hfetch
      (fun _ => standard_dispatch_openat (hx8_eq.trans (beq_iff_eq.mp h9))) hag' hkf htp hgs hgm
  simp only [Bool.eq_false_iff.mpr h9, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases h10 : (ps.fs.readReg64 .x8 == Arm64.SYS_CLOSE) = true
  · simp only [h10, ↓reduceIte] at hstep
    obtain ⟨hag', hkf, htp, hgs, hgm⟩ := fastExecClosePartial_sound hag hstep
    exact step_of_evalSvcRel_det_guarded hrun hfetch
      (fun _ => standard_dispatch_close (hx8_eq.trans (beq_iff_eq.mp h10))) hag' hkf htp hgs hgm
  simp only [Bool.eq_false_iff.mpr h10, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases h11 : (ps.fs.readReg64 .x8 == Arm64.SYS_LSEEK) = true
  · simp only [h11, ↓reduceIte] at hstep
    obtain ⟨hag', hkf, htp, hgs, hgm⟩ := fastExecLseekPartial_sound hag hstep
    exact step_of_evalSvcRel_det_guarded hrun hfetch
      (fun _ => standard_dispatch_lseek (hx8_eq.trans (beq_iff_eq.mp h11))) hag' hkf htp hgs hgm
  simp only [Bool.eq_false_iff.mpr h11, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases h12 : (ps.fs.readReg64 .x8 == Arm64.SYS_FSTAT) = true
  · simp only [h12, ↓reduceIte] at hstep
    obtain ⟨hag', hkf, htp, hgs, hgm⟩ := fastExecFstatPartial_sound hag hstep
    exact step_of_evalSvcRel_det_guarded hrun hfetch
      (fun _ => standard_dispatch_fstat (hx8_eq.trans (beq_iff_eq.mp h12))) hag' hkf htp hgs hgm
  simp only [Bool.eq_false_iff.mpr h12, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases h13 : (ps.fs.readReg64 .x8 == Arm64.SYS_IOCTL) = true
  · simp only [h13, ↓reduceIte] at hstep
    obtain ⟨hag', hkf, htp, hgs, hgm⟩ := fastExecIoctlPartial_sound hag hstep
    exact step_of_evalSvcRel_det_guarded hrun hfetch
      (fun _ => standard_dispatch_ioctl (hx8_eq.trans (beq_iff_eq.mp h13))) hag' hkf htp hgs hgm
  simp only [Bool.eq_false_iff.mpr h13, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases h14 : (ps.fs.readReg64 .x8 == Arm64.SYS_FCNTL) = true
  · simp only [h14, ↓reduceIte] at hstep
    obtain ⟨hag', hkf, htp, hgs, hgm⟩ := fastExecFcntlPartial_sound hag hstep
    exact step_of_evalSvcRel_det_guarded hrun hfetch
      (fun _ => standard_dispatch_fcntl (hx8_eq.trans (beq_iff_eq.mp h14))) hag' hkf htp hgs hgm
  simp only [Bool.eq_false_iff.mpr h14, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases h15 : (ps.fs.readReg64 .x8 == Arm64.SYS_SET_TID_ADDRESS) = true
  · simp only [h15, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
    have hexec : Arm64.execSetTidAddress s = (s.writeReg64 .x0 AsmCore.SIM_TID).advancePC := rfl
    have ⟨hgs, hgm⟩ := sys_guarded_same_retConc ps AsmCore.SIM_TID (m := s.mem)
    exact step_of_evalSvcRel_det_guarded hrun hfetch
      (fun _ => standard_dispatch_set_tid_address (hx8_eq.trans (beq_iff_eq.mp h15)))
      (by rw [hexec]; exact retSyscallConc_agrees hag AsmCore.SIM_TID)
      (by rw [hexec]; exact keepsFrozen_refl s.mem)
      (by rw [hexec]; rfl) hgs (by rw [hexec]; exact hgm)
  simp only [Bool.eq_false_iff.mpr h15, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases h16 : (ps.fs.readReg64 .x8 == Arm64.SYS_GETPID || ps.fs.readReg64 .x8 == Arm64.SYS_GETTID) = true
  · simp only [h16, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
    have hexec : Arm64.execGetpid s = (s.writeReg64 .x0 AsmCore.SIM_TID).advancePC := rfl
    have ⟨hgs, hgm⟩ := sys_guarded_same_retConc ps AsmCore.SIM_TID (m := s.mem)
    simp only [Bool.or_eq_true, beq_iff_eq] at h16
    rcases h16 with hpid | htid
    · exact step_of_evalSvcRel_det_guarded hrun hfetch
        (fun _ => standard_dispatch_getpid (hx8_eq.trans hpid))
        (by rw [hexec]; exact retSyscallConc_agrees hag AsmCore.SIM_TID)
        (by rw [hexec]; exact keepsFrozen_refl s.mem)
        (by rw [hexec]; rfl) hgs (by rw [hexec]; exact hgm)
    · exact step_of_evalSvcRel_det_guarded hrun hfetch
        (fun _ => standard_dispatch_gettid (hx8_eq.trans htid))
        (by rw [hexec]; exact retSyscallConc_agrees hag AsmCore.SIM_TID)
        (by rw [hexec]; exact keepsFrozen_refl s.mem)
        (by rw [hexec]; rfl) hgs (by rw [hexec]; exact hgm)
  simp only [Bool.eq_false_iff.mpr h16, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases h17 : (ps.fs.readReg64 .x8 == Arm64.SYS_EXIT || ps.fs.readReg64 .x8 == Arm64.SYS_EXIT_GROUP) = true
  · simp only [h17, ↓reduceIte] at hstep
    by_cases ht0 : (ps.getGprTag .x0).isConc = true
    · simp only [ht0, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
      have hx0_eq : s.readReg64 .x0 = ps.fs.readReg64 .x0 := by
        have ht0' : ps.getGprTag .x0 = .conc := by
          cases htg : ps.getGprTag .x0 with
          | conc => rfl
          | _ => simp [htg, RegTag.isConc] at ht0
        have := hag.readReg64_agrees .x0; rwa [ht0'] at this
      have hexec : Arm64.execExit s = s.setStatus (.Exited (ps.fs.readReg64 .x0 &&& 0xff#64)) := by
        unfold Arm64.execExit AsmCore.execExit Arm64.arm64Args; dsimp only; rw [hx0_eq]; rfl
      have ⟨hgs, hgm⟩ := sys_guarded_same_setStatus ps (.Exited (ps.fs.readReg64 .x0 &&& 0xff#64)) (m := s.mem)
      simp only [Bool.or_eq_true, beq_iff_eq] at h17
      rcases h17 with hex | hexg
      · exact step_of_evalSvcRel_det_guarded hrun hfetch
          (fun _ => standard_dispatch_exit (hx8_eq.trans hex))
          (by rw [hexec]; exact Arm64PartialFastState.setStatus_agrees hag _)
          (by rw [hexec]; exact keepsFrozen_refl s.mem)
          (by rw [hexec]; rfl) hgs (by rw [hexec]; exact hgm)
      · exact step_of_evalSvcRel_det_guarded hrun hfetch
          (fun _ => standard_dispatch_exit_group (hx8_eq.trans hexg))
          (by rw [hexec]; exact Arm64PartialFastState.setStatus_agrees hag _)
          (by rw [hexec]; exact keepsFrozen_refl s.mem)
          (by rw [hexec]; rfl) hgs (by rw [hexec]; exact hgm)
    · simp only [Bool.eq_false_iff.mpr ht0, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
  simp only [Bool.eq_false_iff.mpr h17, Bool.false_eq_true, ↓reduceIte] at hstep
  have ⟨hstep1, hstep2⟩ := fastExecSignalSyscallPartial_guarded_step_sound hag hrun hfetch ht8 hstep
  exact ⟨hrun, hstep1, hstep2⟩

/-- Single-step soundness theorem for `fastExecSyscallPartial`: whenever `ps.Agrees ρ s`, the
    current instruction is `SVC #0` (`.system false 0#16`), and
    `fastExecSyscallPartial ps = some ps'`, `s` is `.Running`, admits at least one `Arm64.Step`
    transition under `Arm64.Syscall.standard`, and every 1-step successor (including all demonic
    base addresses chosen by `Arm64.execMmapRel`) preserves frozen memory and admits an updated
    relocation map `ρ'` with `ps'.Agrees ρ' s'`. -/
theorem fastExecSyscallPartial_step_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hfetch : Arm64.Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16))
    (hstep : fastExecSyscallPartial ps = some ps') :
    s.status = .Running ∧
    (∃ s', Arm64.Step Arm64.Program.pureMem s s') ∧
    (∀ s', Arm64.Step Arm64.Program.pureMem s s' →
      ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) := by
  obtain ⟨hrun, hprog, hnext⟩ := fastExecSyscallPartial_guarded_step_sound hag hfetch hstep
  exact ⟨hrun, hprog, fun s' hs' => by
    obtain ⟨ρ', hag', hkf, _, _⟩ := hnext s' hs'
    exact ⟨ρ', hag', hkf⟩⟩

/-- Guarded master soundness theorem for `fastExecSyscallPartial`: lifts
    `fastExecSyscallPartial_guarded_step_sound` into `Arm64.StepReaches`. -/
theorem fastExecSyscallPartial_guarded_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hfetch : Arm64.Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16))
    (hstep : fastExecSyscallPartial ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) s := by
  obtain ⟨hrun, hprog, hnext⟩ := fastExecSyscallPartial_guarded_step_sound hag hfetch hstep
  exact Arm64.StepReaches.step hrun hprog fun s' hs' => Arm64.StepReaches.here (hnext s' hs')

/-- Master soundness theorem for `fastExecSyscallPartial`: whenever `ps.Agrees ρ s`, the current
    instruction is `SVC #0` (`.system false 0#16`), and `fastExecSyscallPartial ps = some ps'`,
    every successor state reachable in one `Arm64.Step` under `Arm64.Syscall.standard` (including
    all demonic base addresses chosen by `Arm64.execMmapRel`) preserves frozen memory and admits
    an updated relocation map `ρ'` with `ps'.Agrees ρ' s'`. -/
theorem fastExecSyscallPartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hfetch : Arm64.Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16))
    (hstep : fastExecSyscallPartial ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s := by
  obtain ⟨hrun, hprog, hnext⟩ := fastExecSyscallPartial_step_sound hag hfetch hstep
  exact Arm64.StepReaches.step hrun hprog fun s' hs' => Arm64.StepReaches.here (hnext s' hs')

/-! ### 8.1 Constant-Time Trace Soundness (`svcIsNoVarTime` & `svcStepIsNoVarTime`) -/

private theorem ctEffect?_isSome_of_ne_varTime {DivW : Type} {e : AsmCore.Effect DivW}
    (hne : e ≠ .varTime) : (AsmCore.ctEffect? e).isSome = true := by
  cases e with
  | varTime => exact absurd rfl hne
  | syscall ev =>
    cases ev with
    | write _ d _ => cases d <;> rfl
    | _ => rfl
  | _ => rfl

private theorem ctTrace?_isSome_of_forall_ne_varTime {DivW : Type} :
    ∀ {tr : List (AsmCore.Effect DivW)},
      (∀ e ∈ tr, e ≠ .varTime) → (AsmCore.ctTrace? tr).isSome = true
  | [], _ => rfl
  | e :: es, hall => by
    have he : (AsmCore.ctEffect? e).isSome = true :=
      ctEffect?_isSome_of_ne_varTime (hall e (List.mem_cons_self ..))
    have hes : (AsmCore.ctTrace? es).isSome = true :=
      ctTrace?_isSome_of_forall_ne_varTime (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp he
    obtain ⟨es', hes'⟩ := Option.isSome_iff_exists.mp hes
    unfold AsmCore.ctTrace? at hes' ⊢
    simp only [List.mapM_cons, he', hes', pure, bind, Option.bind_some, Option.isSome_some]

private theorem ctTrace?_cons_pc_isSome (pc : BitVec 64) {tr : List Arm64.Effect}
    (h : (AsmCore.ctTrace? tr).isSome = true) :
    (AsmCore.ctTrace? (.pc pc :: tr)).isSome = true := by
  obtain ⟨ts, hts⟩ := Option.isSome_iff_exists.mp h
  unfold AsmCore.ctTrace? at hts ⊢
  simp only [List.mapM_cons, AsmCore.ctEffect?, hts, pure, bind, Option.bind_some, Option.isSome_some]

private theorem instEffects_svc_eq (s s' : Arm64.State) :
    Arm64.instEffects s s' (.system false 0#16) = Arm64.linuxSvcEffects s s' := by
  unfold Arm64.instEffects Arm64.instEffectsBase Arm64.isDitCovered Arm64.nonDitDataVals
  cases s.dit <;> rfl

/-- When `s'.status = .Running` and `svcIsNoVarTime (s.readReg64 .x8) = true`, `Arm64.linuxSvcEffects`
    emits zero `.varTime` events (`(AsmCore.ctTrace? _).isSome = true`). -/
theorem ctTrace?_linuxSvcEffects_of_svcIsNoVarTime (s s' : Arm64.State)
    (hrun : s'.status = .Running)
    (hnr : svcIsNoVarTime (s.readReg64 .x8) = true) :
    (AsmCore.ctTrace? (Arm64.linuxSvcEffects s s')).isSome = true := by
  unfold svcIsNoVarTime at hnr
  simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hnr
  apply ctTrace?_isSome_of_forall_ne_varTime
  rintro e he rfl
  unfold Arm64.linuxSvcEffects at he
  rw [hrun] at he
  dsimp only at he
  rcases hnr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    rw [h] at he
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at he
    try split at he
    all_goals simp at he

/-- Generalization of `ctTrace?_linuxSvcEffects_of_svcIsNoVarTime` covering `.Exited` (`exit` /
    `exit_group`) and `.Signaled` (`tkill` / `tgkill`) in addition to `.Running`. -/
theorem ctTrace?_linuxSvcEffects_of_svcStepIsNoVarTime (s s' : Arm64.State)
    (hok : svcStepIsNoVarTime (s.readReg64 .x8) s'.status = true) :
    (AsmCore.ctTrace? (Arm64.linuxSvcEffects s s')).isSome = true := by
  cases hst : s'.status with
  | Running =>
    rw [hst] at hok
    exact ctTrace?_linuxSvcEffects_of_svcIsNoVarTime s s' hst hok
  | Exited code =>
    rw [hst] at hok
    unfold svcStepIsNoVarTime at hok
    simp only [Bool.or_eq_true, beq_iff_eq] at hok
    unfold Arm64.linuxSvcEffects; rw [hst]
    rcases hok with h | h <;> (rw [h]; rfl)
  | Signaled sig =>
    rw [hst] at hok
    unfold svcStepIsNoVarTime at hok
    simp only [Bool.or_eq_true, beq_iff_eq] at hok
    unfold Arm64.linuxSvcEffects; rw [hst]
    rcases hok with h | h <;> (rw [h]; rfl)
  | Halted => rw [hst] at hok; cases hok
  | Panicked => rw [hst] at hok; cases hok
  | OutOfMemory => rw [hst] at hok; cases hok
  | Exception _ => rw [hst] at hok; cases hok

/-- Zero-allocation constant-time soundness for `Arm64.stepEffects` on `SVC #0` when `s'` remains
    `.Running` and `svcIsNoVarTime (s.readReg64 .x8) = true`. -/
theorem ctTrace?_stepEffects_of_svcIsNoVarTime (prog : Arm64.Program) (s s' : Arm64.State)
    (hfetch : prog.fetchMem s.mem s.pc = some (.system false 0#16))
    (hrun : s'.status = .Running)
    (hnr : svcIsNoVarTime (s.readReg64 .x8) = true) :
    (AsmCore.ctTrace? (Arm64.stepEffects prog s s')).isSome = true := by
  unfold Arm64.stepEffects
  rw [hfetch]; dsimp only; rw [instEffects_svc_eq]
  exact ctTrace?_cons_pc_isSome s.pc (ctTrace?_linuxSvcEffects_of_svcIsNoVarTime s s' hrun hnr)

/-- Zero-allocation constant-time soundness for `Arm64.stepEffects` on `SVC #0` covering `.Running`,
    `.Exited` (`exit`/`exit_group`), and `.Signaled` (`tkill`/`tgkill`). -/
theorem ctTrace?_stepEffects_of_svcStepIsNoVarTime (prog : Arm64.Program) (s s' : Arm64.State)
    (hfetch : prog.fetchMem s.mem s.pc = some (.system false 0#16))
    (hok : svcStepIsNoVarTime (s.readReg64 .x8) s'.status = true) :
    (AsmCore.ctTrace? (Arm64.stepEffects prog s s')).isSome = true := by
  unfold Arm64.stepEffects
  rw [hfetch]; dsimp only; rw [instEffects_svc_eq]
  exact ctTrace?_cons_pc_isSome s.pc (ctTrace?_linuxSvcEffects_of_svcStepIsNoVarTime s s' hok)

end ProofLib.Arm64.FastExec

end
