/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Syscalls
public import ProofLib.Arm64.V4.Arm64Loc
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Core.V4.Core.IR

/-!
# Linux AArch64 Syscall Contract (`ProofLib.Arm64.V4.Arm64Syscall`)

- **Layer / Role**: AArch64 ProofLib V4 backend (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
- **Scope**: Complete 5-part Linux AArch64 `svc #0` ABI contract (`SyscallContract Arm64Loc`):
  - Syscall number register (`x8`), 6 ordered argument registers (`x0..x5`), return register (`x0`),
    and ISA-killed register set (`[x0]`; per the Linux AArch64 `svc #0` ABI, `x1..x30`, `sp`,
    `v0..v31`, and `tpidr_el0` are preserved across the kernel boundary while `x8` carries the
    syscall number).
  - Bijective 28-entry whitelist mapping Linux AArch64 `Arm64.SYS_*` numbers to
    `ProofLib.V4.SyscallId`, rejecting thread/process/signal-frame-mutating syscalls (`clone`,
    `execve`, `rt_sigreturn`, `clone3`, ...).
  - Lightweight TLS-preservation lemmas connecting `Arm64.evalSvcRel` / `Arm64.Syscall.standard`
    to `tpidrEl0` preservation without pulling in heavy Hoare-logic modules.
-/

open _root_.Arm64
open ProofLib.V4

namespace ProofLib.Arm64.V4

public section

/-- Linux AArch64 `svc #0` syscall number register (`x8`). -/
@[expose, reducible] def arm64SyscallNrLoc : Arm64Loc := Arm64Loc.x8

/-- Linux AArch64 `svc #0` ordered 6-register argument list (`x0..x5`). -/
@[expose, reducible] def arm64SyscallArgLocs : List Arm64Loc :=
  [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x5]

/-- Linux AArch64 `svc #0` 64-bit return value register (`x0`). -/
@[expose, reducible] def arm64SyscallRetLoc : Arm64Loc := Arm64Loc.x0

/-- Linux AArch64 `svc #0` ISA-killed registers (`[x0]`).
    Per the Linux AArch64 syscall ABI, `x0` receives the syscall return value, `x8` carries the
    syscall number, and `x1..x30`, `sp`, `v0..v31`, and `tpidr_el0` are preserved by the kernel
    syscall boundary. -/
@[expose, reducible] def arm64SyscallKilledLocs : List Arm64Loc := [Arm64Loc.x0]

/-- Canonical 28-entry correspondence table between Linux AArch64 `Arm64.SYS_*` numbers and
    ISA-neutral `ProofLib.V4.SyscallId` constructors. -/
@[expose] def arm64SyscallTable : List (BitVec 64 × SyscallId) :=
  [ (SYS_READ,             .read)
  , (SYS_WRITE,            .write)
  , (SYS_PREAD64,          .pread64)
  , (SYS_READV,            .readv)
  , (SYS_WRITEV,           .writev)
  , (SYS_OPENAT,           .openat)
  , (SYS_CLOSE,            .close)
  , (SYS_LSEEK,            .lseek)
  , (SYS_FSTAT,            .fstat)
  , (SYS_PPOLL,            .ppoll)
  , (SYS_BRK,              .brk)
  , (SYS_MMAP,             .mmap)
  , (SYS_MUNMAP,           .munmap)
  , (SYS_MPROTECT,         .mprotect)
  , (SYS_MREMAP,           .mremap)
  , (SYS_MADVISE,          .madvise)
  , (SYS_CLOCK_GETTIME,    .clockGettime)
  , (SYS_GETRANDOM,        .getrandom)
  , (SYS_GETPID,           .getpid)
  , (SYS_GETTID,           .gettid)
  , (SYS_SET_TID_ADDRESS,  .setTidAddress)
  , (SYS_FUTEX,            .futex)
  , (SYS_SCHED_GETAFFINITY, .schedGetaffinity)
  , (SYS_RT_SIGACTION,     .rtSigaction)
  , (SYS_RT_SIGPROCMASK,   .rtSigprocmask)
  , (SYS_SIGALTSTACK,      .sigaltstack)
  , (SYS_EXIT,             .exit)
  , (SYS_EXIT_GROUP,       .exitGroup)
  ]

/-- Maps Linux AArch64 syscall numbers to the whitelisted 28-syscall `SyscallId` subset,
    returning `none` for all other syscall numbers (including `clone`, `execve`, `rt_sigreturn`,
    and `clone3`). -/
@[expose] def arm64SyscallWhitelist (nr : BitVec 64) : Option SyscallId :=
  arm64SyscallTable.lookup nr

/-- Inverse map from a whitelisted `SyscallId` to its Linux AArch64 `Arm64.SYS_*` number. -/
@[expose] def arm64SyscallNrOf : SyscallId → BitVec 64
  | .read             => SYS_READ
  | .write            => SYS_WRITE
  | .pread64          => SYS_PREAD64
  | .readv            => SYS_READV
  | .writev           => SYS_WRITEV
  | .openat           => SYS_OPENAT
  | .close            => SYS_CLOSE
  | .lseek            => SYS_LSEEK
  | .fstat            => SYS_FSTAT
  | .ppoll            => SYS_PPOLL
  | .brk              => SYS_BRK
  | .mmap             => SYS_MMAP
  | .munmap           => SYS_MUNMAP
  | .mprotect         => SYS_MPROTECT
  | .mremap           => SYS_MREMAP
  | .madvise          => SYS_MADVISE
  | .clockGettime     => SYS_CLOCK_GETTIME
  | .getrandom        => SYS_GETRANDOM
  | .getpid           => SYS_GETPID
  | .gettid           => SYS_GETTID
  | .setTidAddress    => SYS_SET_TID_ADDRESS
  | .futex            => SYS_FUTEX
  | .schedGetaffinity => SYS_SCHED_GETAFFINITY
  | .rtSigaction      => SYS_RT_SIGACTION
  | .rtSigprocmask    => SYS_RT_SIGPROCMASK
  | .sigaltstack      => SYS_SIGALTSTACK
  | .exit             => SYS_EXIT
  | .exitGroup        => SYS_EXIT_GROUP

/-- Complete 5-part Linux AArch64 `SyscallContract Arm64Loc` for ProofLib V4.
    The syscall number itself is passed in `arm64SyscallNrLoc` (`x8`). -/
@[expose] def arm64SyscallContract : SyscallContract Arm64Loc where
  whitelist := arm64SyscallWhitelist
  argLocs := arm64SyscallArgLocs
  argLocs_len := rfl
  retLoc := arm64SyscallRetLoc
  killedLocs := arm64SyscallKilledLocs
  preservesTlsBase := true

private theorem lookup_eq_some_mem {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} {v : β} (h : l.lookup k = some v) :
    (k, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.lookup] at h
    cases hEq : (k == a)
    · rw [hEq] at h
      exact List.mem_cons_of_mem _ (ih h)
    · rw [hEq] at h
      have hka : k = a := beq_iff_eq.mp hEq
      have hbv : b = v := Option.some.inj h
      subst hka; subst hbv
      exact List.mem_cons_self

private theorem arm64SyscallTable_sound :
    arm64SyscallTable.all (fun p => arm64SyscallNrOf p.2 == p.1) = true := rfl

/-- Roundtrip: looking up `arm64SyscallNrOf id` in `arm64SyscallWhitelist` recovers `some id`. -/
theorem arm64SyscallWhitelist_nrOf (id : SyscallId) :
    arm64SyscallWhitelist (arm64SyscallNrOf id) = some id := by
  cases id <;> rfl

/-- Exact inverse: any number accepted by `arm64SyscallWhitelist` equals `arm64SyscallNrOf id`. -/
theorem arm64SyscallNrOf_of_whitelist {nr : BitVec 64} {id : SyscallId}
    (h : arm64SyscallWhitelist nr = some id) :
    arm64SyscallNrOf id = nr := by
  have hMem : (nr, id) ∈ arm64SyscallTable := lookup_eq_some_mem h
  have hAll := List.all_eq_true.mp arm64SyscallTable_sound (nr, id) hMem
  exact beq_iff_eq.mp hAll

/-- Bidirectional characterization of `arm64SyscallWhitelist`. -/
theorem arm64SyscallWhitelist_eq_some_iff {nr : BitVec 64} {id : SyscallId} :
    arm64SyscallWhitelist nr = some id ↔ arm64SyscallNrOf id = nr := by
  constructor
  · exact arm64SyscallNrOf_of_whitelist
  · intro h
    rw [← h]
    exact arm64SyscallWhitelist_nrOf id

/-- `arm64SyscallNrOf` is injective across all 28 `SyscallId` constructors. -/
theorem arm64SyscallNrOf_injective {id₁ id₂ : SyscallId}
    (h : arm64SyscallNrOf id₁ = arm64SyscallNrOf id₂) :
    id₁ = id₂ := by
  have h1 := arm64SyscallWhitelist_nrOf id₁
  rw [h, arm64SyscallWhitelist_nrOf id₂] at h1
  exact (Option.some.inj h1).symm

/-- Disallowed syscall `clone` (`220`) is excluded from the whitelist. -/
theorem arm64SyscallWhitelist_clone_none : arm64SyscallWhitelist 220#64 = none := rfl

/-- Disallowed syscall `execve` (`221`) is excluded from the whitelist. -/
theorem arm64SyscallWhitelist_execve_none : arm64SyscallWhitelist 221#64 = none := rfl

/-- Disallowed syscall `rt_sigreturn` (`139`) is excluded from the whitelist. -/
theorem arm64SyscallWhitelist_rt_sigreturn_none : arm64SyscallWhitelist 139#64 = none := rfl

/-- Disallowed syscall `clone3` (`435`) is excluded from the whitelist. -/
theorem arm64SyscallWhitelist_clone3_none : arm64SyscallWhitelist 435#64 = none := rfl

/-- Every syscall argument location has static V4 type `.int .w64`. -/
theorem arm64SyscallContract_argLocs_ty :
    arm64SyscallContract.argLocs.map Arm64Loc.ty = List.replicate 6 (.int .w64) := rfl

/-- The syscall return location (`x0`) has static V4 type `.int .w64`. -/
theorem arm64SyscallContract_retLoc_ty :
    arm64SyscallContract.retLoc.ty = .int .w64 := rfl

/-- The syscall number location (`x8`) has static V4 type `.int .w64`. -/
theorem arm64SyscallContract_nrLoc_ty :
    arm64SyscallNrLoc.ty = .int .w64 := rfl

/-- Every ISA-killed location under Linux AArch64 `svc #0` has static V4 type `.int .w64`. -/
theorem arm64SyscallContract_killedLocs_ty :
    arm64SyscallContract.killedLocs.map Arm64Loc.ty = [.int .w64] := rfl

/-- Linux AArch64 whitelisted syscalls preserve the thread-local storage base (`tpidr_el0`). -/
theorem arm64SyscallContract_preservesTlsBase :
    arm64SyscallContract.preservesTlsBase = true := rfl

/-- The syscall number register (`x8`) is disjoint from the 6 argument registers (`x0..x5`). -/
theorem arm64SyscallContract_nrLoc_not_in_args :
    arm64SyscallNrLoc ∉ arm64SyscallContract.argLocs := by
  simp [arm64SyscallContract, arm64SyscallNrLoc, arm64SyscallArgLocs,
    Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x5, Arm64Loc.x8]

/-- The 6 Linux AArch64 syscall argument registers (`x0..x5`) are pairwise distinct. -/
theorem arm64SyscallContract_argLocs_nodup :
    arm64SyscallContract.argLocs.Nodup := by
  simp [arm64SyscallContract, arm64SyscallArgLocs,
    Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x5]

/-- The ISA-killed register list (`[x0]`) contains no duplicates. -/
theorem arm64SyscallContract_killedLocs_nodup :
    arm64SyscallContract.killedLocs.Nodup := by
  simp [arm64SyscallContract, arm64SyscallKilledLocs]

/-- Every whitelisted `SyscallId` has a handler entry in the trusted `Arm64.Syscall.standardTable`. -/
theorem arm64SyscallNrOf_mem_standardTable (id : SyscallId) :
    arm64SyscallNrOf id ∈ Syscall.standardTable.map Prod.fst := by
  cases id <;> decide

/-- Architectural TLS-preservation hook: every supervisor-call transition evaluated via
    `Arm64.evalSvcRel` preserves `tpidrEl0` unconditionally (enforced by `Arm64.wrapSvcState`). -/
theorem arm64Svc_preserves_tpidrEl0 {OsExt VmExt : Type}
    (svc : SvcRel OsExt VmExt) {s s' : CpuState OsExt VmExt}
    (h : evalSvcRel svc s s') :
    s'.tpidrEl0 = s.tpidrEl0 := by
  rcases h with ⟨_, _, _, _, rfl⟩
  rfl

/-- Linux standard-syscall TLS-preservation hook: any `SVC #0` dispatched through
    `Arm64.Syscall.standard` preserves `tpidrEl0`, backing `arm64SyscallContract.preservesTlsBase`
    for `tpidrOwn`-based framing in `Arm64V4Arch`. -/
theorem arm64StandardSyscall_preserves_tpidrEl0 {s s' : State}
    (h : evalSvcRel Syscall.standard s s') :
    s'.tpidrEl0 = s.tpidrEl0 :=
  arm64Svc_preserves_tpidrEl0 Syscall.standard h

end

end ProofLib.Arm64.V4
