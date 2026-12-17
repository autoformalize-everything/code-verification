/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.SyscallFsDefs
public import ProofLib.Core.ModelFsHelpers
import ProofLib.Core.LinuxMemHelpers
import ProofLib.Core.ModelBasicSyscallsCore
import ProofLib.Core.ModelFileSyscallsCore

/-!
# Raw Linux AArch64 VFS File & Vectored I/O Syscall Soundness (`ProofLib.Core.ModelFileSyscalls`)

- **Layer / Role**: Internal engine syscall model (`ProofLib:Proof`, imported privately by `ProofLib.Logic.Core`).
- **Purpose**: Delegates `RawStepAt4` soundness for `SYS_openat` (`56`), `.localFile` `SYS_read` (`63`) and
  `SYS_write` (`64`), and `SYS_writev` (`66`) on `stdout`, `stderr`, and `.localFile` descriptors to the
  architecture-neutral `LinuxSyscallStep` rules in `ProofLib.Core.ModelFileSyscallsCore`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open Arm64 Arm64.Process

local infixr:65 " ⊙ " => Iris.ORA.op
private local instance : Std.Associative (α := MachineFrag) Iris.ORA.op := ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
private local instance : Std.Commutative (α := MachineFrag) Iris.ORA.op := ⟨fun _ _ => Iris.ORA.comm⟩

/-! ## 1. `struct iovec` Fragment Ownership (`RawIovecReadable`) -/

/-- Every `(base, bs)` segment in `segs` lies within `USER_VA_LIMIT` and is backed by a readable
    `fragPtsTo base dq bs` sub-fragment of `fBufs` (supporting disjoint, `.discard`, or sub-slices). -/
@[expose] def RawIovecReadable (fBufs : MachineFrag) (segs : List (BitVec 64 × List (BitVec 8))) : Prop :=
  ∀ seg ∈ segs, seg.1.toNat + seg.2.length ≤ USER_VA_LIMIT ∧ ∃ dq : Iris.DFrac, ∃ rest : MachineFrag, fBufs = fragPtsTo seg.1 dq seg.2 • rest
theorem RawIovecReadable.nil (fBufs : MachineFrag) : RawIovecReadable fBufs [] := fun _ h => nomatch h
theorem RawIovecReadable.frame_right {fBufs : MachineFrag} {segs : List (BitVec 64 × List (BitVec 8))}
    (g : MachineFrag) (h : RawIovecReadable fBufs segs) : RawIovecReadable (fBufs • g) segs := fun seg hmem => by
  obtain ⟨hva, dq, rest, hf⟩ := h seg hmem; exact ⟨hva, dq, rest • g, by rw [hf]; ac_rfl⟩
theorem RawIovecReadable.frame_left {fBufs : MachineFrag} {segs : List (BitVec 64 × List (BitVec 8))}
    (g : MachineFrag) (h : RawIovecReadable fBufs segs) : RawIovecReadable (g • fBufs) segs := by
  rw [show g • fBufs = fBufs • g by ac_rfl]; exact h.frame_right g
theorem RawIovecReadable.cons {fRest : MachineFrag} {base : BitVec 64} {dq : Iris.DFrac} {bs : List (BitVec 8)}
    {rest : List (BitVec 64 × List (BitVec 8))} (hva : base.toNat + bs.length ≤ USER_VA_LIMIT) (hrest : RawIovecReadable fRest rest) :
    RawIovecReadable (fragPtsTo base dq bs • fRest) ((base, bs) :: rest) := fun seg hmem => by
  rcases List.mem_cons.mp hmem with rfl | hm; · exact ⟨hva, dq, fRest, rfl⟩
  · exact (hrest.frame_left (fragPtsTo base dq bs)) seg hm
theorem RawIovecReadable.append {f1 f2 : MachineFrag} {s1 s2 : List (BitVec 64 × List (BitVec 8))}
    (h1 : RawIovecReadable f1 s1) (h2 : RawIovecReadable f2 s2) : RawIovecReadable (f1 • f2) (s1 ++ s2) := fun seg hmem => by
  rcases List.mem_append.mp hmem with hm1 | hm2; · exact (h1.frame_right f2) seg hm1
  · exact (h2.frame_left f1) seg hm2
/-- Separated `MachineFrag` bundle of `(base, dq, bytes)` segment buffers for `SYS_writev`. -/
@[expose] def fragIovecBufs : List (BitVec 64 × Iris.DFrac × List (BitVec 8)) → MachineFrag
  | [] => {}
  | (base, dq, bs) :: rest => fragPtsTo base dq bs • fragIovecBufs rest
theorem rawIovecReadable_fragIovecBufs {iovs : List (BitVec 64 × Iris.DFrac × List (BitVec 8))}
    (hva : ∀ e ∈ iovs, e.1.toNat + e.2.2.length ≤ USER_VA_LIMIT) :
    RawIovecReadable (fragIovecBufs iovs) (iovs.map fun e => (e.1, e.2.2)) := by
  induction iovs with
  | nil => exact RawIovecReadable.nil _
  | cons e rest ih => exact RawIovecReadable.cons (hva _ List.mem_cons_self) (ih fun x hx => hva x (List.mem_cons_of_mem _ hx))

/-! ## 2. Public Compatibility & `LinuxMemFrag` Bridge Helpers -/

theorem ancestorWalkErrno_congr {fs1 fs2 : FsState} (h : fs1.entries = fs2.entries) (rawPath : String) :
    ancestorWalkErrno? fs1 rawPath = ancestorWalkErrno? fs2 rawPath :=
  ancestorWalkErrno_congr_core h rawPath

theorem readCString_of_fragPtsTo {s : State} {ptr : BitVec 64} {dq : Iris.DFrac} {pathBytes : List (BitVec 8)} {bf : MachineFrag}
    (hrel : MachineRelProp s (fragPtsTo ptr dq (pathBytes ++ [0#8]) ⊙ bf)) (hnul : 0#8 ∉ pathBytes) (hplen : pathBytes.length < PATH_MAX) :
    readCString s.mem ptr = .ok (cStringOfBytes pathBytes) := by
  have hlin := ((machineRelProp_iff_linux s _).mp hrel).2.2.2
  rw [toLinux_op] at hlin
  exact readCString_of_linuxMemRel (linuxMemRel_mono_left hlin) hnul hplen

theorem allocFd_of_fragFdCredit {s : State} {bf : MachineFrag} (hrel : MachineRelProp s (fragFdCredit 1 ⊙ bf)) :
    ∃ fd : Nat, (3 ≤ fd ∧ fd < FsState.maxOpenFds) ∧ s.fs.allocFd = some (BitVec.ofNat 64 fd) ∧ s.fs.fds (BitVec.ofNat 64 fd) = none := by
  have hlin := ((machineRelProp_iff_linux s _).mp hrel).2.2.2
  rw [toLinux_op] at hlin
  exact linuxMemRel_allocFd_of_fdCredit (linuxMemRel_mono_left hlin)

theorem machineRelProp_alloc_fdOwn {s : State} {fdNat : Nat} {desc : FdEntry} {bf : MachineFrag}
    (hrange : 3 ≤ fdNat ∧ fdNat < FsState.maxOpenFds) (hnone : s.fs.fds (BitVec.ofNat 64 fdNat) = none)
    (hrel : MachineRelProp s (fragFdCredit 1 ⊙ bf)) :
    MachineRelProp (s.setFs (s.fs.setFd (BitVec.ofNat 64 fdNat) (some desc))) (fragFdOwn (BitVec.ofNat 64 fdNat) (.own 1) desc ⊙ bf) := by
  rw [machineRelProp_iff_linux] at hrel ⊢
  refine ⟨hrel.1, hrel.2.1, hrel.2.2.1, ?_⟩
  have hlin := hrel.2.2.2
  rw [toLinux_op] at hlin ⊢
  exact linuxMemRel_alloc_fd hrange hnone hlin

private def cpuOnly (f : MachineFrag) : MachineFrag :=
  { regs := f.regs, tpidr := f.tpidr, exclBound := f.exclBound, os := {} }

private theorem eq_ofLinux_op_cpuOnly (f : MachineFrag) :
    f = ofLinux (toLinux f) • cpuOnly f := by
  cases f with
  | mk regs tpidr dataMem codeMem exclBound os =>
    refine MachineFragFor.ext ?_ ?_ ?_ ?_ ?_ ?_
    · exact Iris.UORA.unit_left_id.symm
    · exact Iris.UORA.unit_left_id.symm
    · exact Iris.UORA.unit_left_id.symm.trans Iris.ORA.comm
    · exact Iris.UORA.unit_left_id.symm.trans Iris.ORA.comm
    · exact Iris.UORA.unit_left_id.symm
    · exact Iris.UORA.unit_left_id.symm.trans Iris.ORA.comm

private theorem linuxIovecReadable_of_raw {fBufs : MachineFrag} {segs : List (BitVec 64 × List (BitVec 8))}
    (h : RawIovecReadable fBufs segs) :
    LinuxIovecReadable arm64SyscallEnv.cfg.vaLimit (toLinux fBufs) segs := fun seg hmem => by
  obtain ⟨hva, dq, rest, hf⟩ := h seg hmem
  exact ⟨hva, dq, toLinux rest, by rw [hf, toLinux_op]; rfl⟩

private theorem rawStepAt4_conseq {word : BitVec 32} {pc : BitVec 64}
    {P P' Q Q' : Iris.UPred WorldUR} (hP : P' ⊢ P) (hQ : Q ⊢ Q') (hstep : RawStepAt4 word pc P Q) :
    RawStepAt4 word pc P' Q' := by
  obtain ⟨halign, inst, hdec, htr⟩ := hstep
  refine ⟨halign, inst, hdec, fun s hrun hpc hfetch s' hmstep => ?_⟩
  refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hP)).trans ?_
  refine (htr s hrun hpc hfetch s' hmstep).trans (Iris.BIUpdate.mono ?_)
  refine Iris.BI.exists_elim fun nextPc => Iris.BI.exists_intro_trans nextPc ?_
  exact Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hQ))

private theorem rawStepAt4_frame_right {word : BitVec 32} {pc : BitVec 64}
    {P Q R : Iris.UPred WorldUR} (hstep : RawStepAt4 word pc P Q) :
    RawStepAt4 word pc iprop(P ∗ R) iprop(Q ∗ R) := by
  obtain ⟨halign, inst, hdec, htr⟩ := hstep
  refine ⟨halign, inst, hdec, fun s hrun hpc hfetch s' hmstep => ?_⟩
  have h1 : iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ (P ∗ R)) ⊢
      iprop((StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ∗ R) :=
    (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr).trans Iris.BI.sep_assoc.mpr
  have h2 := h1.trans (Iris.BI.sep_mono (htr s hrun hpc hfetch s' hmstep) .rfl)
  refine h2.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_))
  refine Iris.BI.sep_exists_right.mp.trans (Iris.BI.exists_elim fun nextPc => ?_)
  refine Iris.BI.exists_intro_trans nextPc ?_
  exact Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl
    (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)))

private theorem rawStepAt4_of_linuxSyscallStep_frame
    {nr : BitVec 64} {h : AsmCore.SyscallHandlerRel}
    {pc : BitVec 64} {rb : MachineRegs} {fPre : LinuxMemFrag} {fFrame : MachineFrag}
    {retVal : BitVec 64} {fPost : LinuxMemFrag} {P Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = nr)
    (hdisp : ∀ s s' : State, s.readReg64 .x8 = nr → Syscall.standard s s' →
      h Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os (fun r => s' = Arm64.applySyscallResult s r))
    (hstep : LinuxSyscallStep arm64SyscallEnv h (arm64ArgsOfRegs rb) fPre
      (fun _ => False) (fun _ _ => False) (fun ret f => ret = retVal ∧ f = fPost))
    (hP : P ⊢ iprop(ownFrag (fragRegs rb • ofLinux fPre) ∗ ownFrag fFrame))
    (hQ : iprop(ownFrag (fragRegs { rb with x0 := retVal } • ofLinux fPost) ∗ ownFrag fFrame) ⊢ Q) :
    RawStepAt4 0xd4000001#32 pc P Q :=
  rawStepAt4_conseq hP hQ (rawStepAt4_frame_right (R := ownFrag fFrame)
    (rawStepAt4_of_linuxSyscallStep_eq halign .rfl hnr hdisp hstep
      (by rintro ret f ⟨rfl, rfl⟩; exact .rfl)))

/-! ## 3. `SYS_openat` (`56`, `AT_FDCWD`) -/

/-- `SYS_openat` (`56`, `AT_FDCWD`) read-only open of an existing regular file (`O_RDONLY` plus `OPEN_AUX_MASK` flags). -/
theorem step_sys_openat_rdonly_raw {pc : BitVec 64} {rb : MachineRegs} {dqFs dqPath : Iris.DFrac}
    {entries : FsPath → Option FsEntry} {pathBytes rem content : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_OPENAT) (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32) (hnul : 0#8 ∉ pathBytes) (hplen : pathBytes.length < PATH_MAX)
    (hpath : ValidRelFilePath (cStringOfBytes pathBytes)) (hfile : entries (normalizePath (cStringOfBytes pathBytes)) = some (.file content))
    (hanc : ancestorWalkErrno? { entries := entries } (cStringOfBytes pathBytes) = none := by rfl) :
    let rawPath := cStringOfBytes pathBytes; let cloexec := (rb.x2.truncate 32 &&& O_CLOEXEC_W32) != 0#32
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragStdin rem) ∗ ownFrag (fragFdCredit 1) ∗ ownFrag (fragFsEntries dqFs entries) ∗ ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8])))
      iprop(∃ fd : Nat, ⌜3 ≤ fd ∧ fd < FsState.maxOpenFds⌝ ∗ ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 fd }) ∗
        ownFrag (fragStdin rem) ∗
        ownFrag (fragFdOwn (BitVec.ofNat 64 fd) (.own 1) { path := rawPath, accMode := .rdonly, append := false, cloexec := cloexec, offset := 0 }) ∗
        ownFrag (fragFsEntries dqFs entries) ∗ ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8]))) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragStdin, ofLinux_fragFdCredit, ofLinux_fragFsEntries, ofLinux_fragPtsTo, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_openat_rdonly (rem := rem) hdfd hflags hnul hplen hpath hfile hanc)
    (by rintro ret fPost ⟨fd, hge, hlt, rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragStdin, ofLinux_fragFdOwn, ofLinux_fragFsEntries, ofLinux_fragPtsTo, ownFrag_op]
        exact Iris.BI.exists_intro_trans fd (Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono (Iris.BI.pure_intro ⟨hge, hlt⟩) .rfl)))

/-- `SYS_openat` (`56`, `AT_FDCWD`) on a missing pathname without `O_CREAT` returns `-ENOENT`. -/
theorem step_sys_openat_enoent_raw {pc : BitVec 64} {rb : MachineRegs} {dqFs dqPath : Iris.DFrac}
    {entries : FsPath → Option FsEntry} {pathBytes rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_OPENAT) (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags_ok : checkOpenFlags (rb.x2.truncate 32) = none) (hnocreat : rb.x2.truncate 32 &&& O_CREAT_W32 = 0#32)
    (hnul : 0#8 ∉ pathBytes) (hplen : pathBytes.length < PATH_MAX) (hpath : ValidRelFilePath (cStringOfBytes pathBytes))
    (hmiss : entries (normalizePath (cStringOfBytes pathBytes)) = none)
    (hanc : ancestorWalkErrno? { entries := entries } (cStringOfBytes pathBytes) = none := by rfl) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragStdin rem) ∗ ownFrag (fragFdCredit 1) ∗ ownFrag (fragFsEntries dqFs entries) ∗ ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8])))
      iprop(ownFrag (fragRegs { rb with x0 := -ENOENT }) ∗ ownFrag (fragStdin rem) ∗ ownFrag (fragFdCredit 1) ∗ ownFrag (fragFsEntries dqFs entries) ∗ ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8]))) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragStdin, ofLinux_fragFdCredit, ofLinux_fragFsEntries, ofLinux_fragPtsTo, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_openat_enoent (rem := rem) hdfd hflags_ok hnocreat hnul hplen hpath hmiss hanc)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragStdin, ofLinux_fragFdCredit, ofLinux_fragFsEntries, ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-- `SYS_openat` (`56`, `AT_FDCWD`) with `O_WRONLY | O_CREAT | O_TRUNC` (plus `OPEN_AUX_MASK` flags). -/
theorem step_sys_openat_wronly_creat_trunc_raw {pc : BitVec 64} {rb : MachineRegs} {dqPath : Iris.DFrac}
    {entries : FsPath → Option FsEntry} {pathBytes rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_OPENAT) (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = OPEN_WRONLY_CREAT_TRUNC_BASE)
    (hnul : 0#8 ∉ pathBytes) (hplen : pathBytes.length < PATH_MAX) (hpath : ValidRelFilePath (cStringOfBytes pathBytes))
    (hnotdir : entries (normalizePath (cStringOfBytes pathBytes)) ≠ some .dir)
    (hanc : ancestorWalkErrno? { entries := entries } (cStringOfBytes pathBytes) = none := by rfl)
    (hmode : rb.x3.truncate 32 &&& O_CREAT_OWNER_RW_MASK = O_CREAT_OWNER_RW_MASK := by decide) :
    let rawPath := cStringOfBytes pathBytes; let normPath := normalizePath rawPath; let cloexec := (rb.x2.truncate 32 &&& O_CLOEXEC_W32) != 0#32
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragStdin rem) ∗ ownFrag (fragFdCredit 1) ∗ ownFrag (fragFsEntries (.own 1) entries) ∗ ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8])))
      iprop(∃ fd : Nat, ⌜3 ≤ fd ∧ fd < FsState.maxOpenFds⌝ ∗ ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 fd }) ∗
        ownFrag (fragStdin rem) ∗
        ownFrag (fragFdOwn (BitVec.ofNat 64 fd) (.own 1) { path := rawPath, accMode := .wronly, append := false, cloexec := cloexec, offset := 0 }) ∗
        ownFrag (fragFsEntries (.own 1) (updateFsEntries entries normPath (some (.file [])))) ∗ ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8]))) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragStdin, ofLinux_fragFdCredit, ofLinux_fragFsEntries, ofLinux_fragPtsTo, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_openat_wronly_creat_trunc (rem := rem) hdfd hflags hnul hplen hpath hnotdir hanc hmode)
    (by rintro ret fPost ⟨fd, hge, hlt, rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragStdin, ofLinux_fragFdOwn, ofLinux_fragFsEntries, ofLinux_fragPtsTo, ownFrag_op]
        exact Iris.BI.exists_intro_trans fd (Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono (Iris.BI.pure_intro ⟨hge, hlt⟩) .rfl)))

/-! ## 4. `SYS_read` (`63`) & `SYS_write` (`64`) on `.localFile` -/

/-- `SYS_read` (`63`) on an open readable `.localFile` descriptor into `fragPtsToUninit rb.x1 rb.x2.toNat`. -/
theorem step_sys_read_file_uninit_raw {pc : BitVec 64} {rb : MachineRegs} {fd : BitVec 64} {dqFs : Iris.DFrac}
    {desc : FdEntry} {entries : FsPath → Option FsEntry} {content : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_READ) (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat) (hfd_lt : fd.toNat < FsState.maxOpenFds) (hkind : desc.kind = .localFile)
    (hreadable : desc.accMode.canRead = true) (hpath : (normalizePath desc.path).isEmpty = false)
    (hfile : entries (normalizePath desc.path) = some (.file content))
    (hlfs : desc.offset + rb.x2.toNat ≤ MAX_LFS_FILESIZE := by omega)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := (content.drop desc.offset).take rb.x2.toNat
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd (.own 1) desc) ∗ ownFrag (fragFsEntries dqFs entries) ∗ ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat))
      iprop(ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗ ownFrag (fragFdOwn fd (.own 1) { desc with offset := desc.offset + chunk.length }) ∗
            ownFrag (fragFsEntries dqFs entries) ∗ ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
            ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length))) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragFsEntries, ofLinux_fragPtsToUninit, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_read_file_uninit hfd hfd_3 hfd_lt hkind hreadable hpath hfile hlfs hmax hzero)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragFsEntries, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ownFrag_op]
        exact .rfl)

/-- `SYS_read` (`63`) on `.localFile` overwriting initialized `fragPtsTo rb.x1 (.own 1) oldBuf`. -/
theorem step_sys_read_file_raw {pc : BitVec 64} {rb : MachineRegs} {fd : BitVec 64} {dqFs : Iris.DFrac}
    {desc : FdEntry} {entries : FsPath → Option FsEntry} {content oldBuf : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_READ) (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat) (hfd_lt : fd.toNat < FsState.maxOpenFds) (hkind : desc.kind = .localFile)
    (hreadable : desc.accMode.canRead = true) (hpath : (normalizePath desc.path).isEmpty = false)
    (hfile : entries (normalizePath desc.path) = some (.file content)) (hlen : oldBuf.length = rb.x2.toNat)
    (hlfs : desc.offset + rb.x2.toNat ≤ MAX_LFS_FILESIZE := by omega)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := (content.drop desc.offset).take rb.x2.toNat
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd (.own 1) desc) ∗ ownFrag (fragFsEntries dqFs entries) ∗ ownFrag (fragPtsTo rb.x1 (.own 1) oldBuf))
      iprop(ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗ ownFrag (fragFdOwn fd (.own 1) { desc with offset := desc.offset + chunk.length }) ∗
            ownFrag (fragFsEntries dqFs entries) ∗ ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
            ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length))) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragFsEntries, ofLinux_fragPtsTo, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_read_file hfd hfd_3 hfd_lt hkind hreadable hpath hfile hlen hlfs hmax hzero)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragFsEntries, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ownFrag_op]
        exact .rfl)

/-- `SYS_write` (`64`) on an open writable non-append `.localFile` descriptor. -/
theorem step_sys_write_file_raw {pc : BitVec 64} {rb : MachineRegs} {fd : BitVec 64} {dqBuf : Iris.DFrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry} {content writeBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_WRITE) (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat) (hfd_lt : fd.toNat < FsState.maxOpenFds) (hkind : desc.kind = .localFile)
    (hwritable : desc.accMode.canWrite = true) (happend : desc.append = false) (hpath : (normalizePath desc.path).isEmpty = false)
    (hfile : entries (normalizePath desc.path) = some (.file content)) (hlen : writeBytes.length = rb.x2.toNat)
    (hsafe : desc.offset + writeBytes.length ≤ FS_SAFE_MAX_FILESIZE := by omega)
    (hmax : writeBytes.length ≤ MAX_RW_COUNT := by omega)
    (hzero : writeBytes = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let normPath := normalizePath desc.path; let newContent := spliceFileWrite content desc.offset writeBytes
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd (.own 1) desc) ∗ ownFrag (fragFsEntries (.own 1) entries) ∗ ownFrag (fragPtsTo rb.x1 dqBuf writeBytes))
      iprop(ownFrag (fragRegs { rb with x0 := rb.x2 }) ∗ ownFrag (fragFdOwn fd (.own 1) { desc with offset := desc.offset + writeBytes.length }) ∗
            ownFrag (fragFsEntries (.own 1) (updateFsEntries entries normPath (some (.file newContent)))) ∗ ownFrag (fragPtsTo rb.x1 dqBuf writeBytes)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragFsEntries, ofLinux_fragPtsTo, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_write_file hfd hfd_3 hfd_lt hkind hwritable happend hpath hfile hlen hsafe hmax hzero)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragFsEntries, ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-! ## 5. `SYS_writev` (`66`) on `stdout`, `stderr`, & `.localFile` -/

/-- `SYS_writev` (`66`) on `stdout` (`W0 = 1`) over `segs` backed by `RawIovecReadable fBufs segs`. -/
theorem step_sys_writev_stdout_raw {pc : BitVec 64} {rb : MachineRegs} {dqFd dqIov : Iris.DFrac} {desc : FdEntry}
    {outBytes : List (BitVec 8)} {segs : List (BitVec 64 × List (BitVec 8))} {fBufs : MachineFrag}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_WRITEV) (hfd : rb.x0.truncate 32 = 1#32)
    (hiovcnt : (rb.x2.truncate 32).toNat = segs.length) (hmax_iov : segs.length ≤ UIO_MAXIOV)
    (hvec_va : segs ≠ [] → rb.x1.toNat + 16 * segs.length ≤ USER_VA_LIMIT) (htotal : (concatIovecBytes segs).length ≤ MAX_RW_COUNT)
    (hbufs : RawIovecReadable fBufs segs) (hdesc : desc.kind ≠ .localFile ∨ desc.offset + (concatIovecBytes segs).length ≤ MAX_LFS_FILESIZE := by decide) :
    let written := concatIovecBytes segs
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn 1#64 dqFd desc) ∗ ownFrag (fragStdout outBytes) ∗ ownFrag (fragPtsTo rb.x1 dqIov (encodeIovecs segs)) ∗ ownFrag fBufs)
      iprop(ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 written.length }) ∗ ownFrag (fragFdOwn 1#64 dqFd desc) ∗ ownFrag (fragStdout (outBytes ++ written)) ∗ ownFrag (fragPtsTo rb.x1 dqIov (encodeIovecs segs)) ∗ ownFrag fBufs) := by
  refine rawStepAt4_of_linuxSyscallStep_frame (fFrame := cpuOnly fBufs) halign
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_writev_stdout (dqFd := dqFd) (dqIov := dqIov) (outBytes := outBytes)
      hfd hiovcnt hmax_iov hvec_va htotal (linuxIovecReadable_of_raw hbufs) hdesc)
    (by simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragStdout, ofLinux_fragPtsTo, ← ownFrag_op, ← Iris.ORA.assoc, ← eq_ofLinux_op_cpuOnly]; exact .rfl)
    (by simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragStdout, ofLinux_fragPtsTo, ← ownFrag_op, ← Iris.ORA.assoc, ← eq_ofLinux_op_cpuOnly]; exact .rfl)

/-- `SYS_writev` (`66`) on `stderr` (`W0 = 2`) over `segs` backed by `RawIovecReadable fBufs segs`. -/
theorem step_sys_writev_stderr_raw {pc : BitVec 64} {rb : MachineRegs} {dqFd dqIov : Iris.DFrac} {desc : FdEntry}
    {errBytes : List (BitVec 8)} {segs : List (BitVec 64 × List (BitVec 8))} {fBufs : MachineFrag}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_WRITEV) (hfd : rb.x0.truncate 32 = 2#32)
    (hiovcnt : (rb.x2.truncate 32).toNat = segs.length) (hmax_iov : segs.length ≤ UIO_MAXIOV)
    (hvec_va : segs ≠ [] → rb.x1.toNat + 16 * segs.length ≤ USER_VA_LIMIT) (htotal : (concatIovecBytes segs).length ≤ MAX_RW_COUNT)
    (hbufs : RawIovecReadable fBufs segs) (hdesc : desc.kind ≠ .localFile ∨ desc.offset + (concatIovecBytes segs).length ≤ MAX_LFS_FILESIZE := by decide) :
    let written := concatIovecBytes segs
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn 2#64 dqFd desc) ∗ ownFrag (fragStderr errBytes) ∗ ownFrag (fragPtsTo rb.x1 dqIov (encodeIovecs segs)) ∗ ownFrag fBufs)
      iprop(ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 written.length }) ∗ ownFrag (fragFdOwn 2#64 dqFd desc) ∗ ownFrag (fragStderr (errBytes ++ written)) ∗ ownFrag (fragPtsTo rb.x1 dqIov (encodeIovecs segs)) ∗ ownFrag fBufs) := by
  refine rawStepAt4_of_linuxSyscallStep_frame (fFrame := cpuOnly fBufs) halign
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_writev_stderr (dqFd := dqFd) (dqIov := dqIov) (errBytes := errBytes)
      hfd hiovcnt hmax_iov hvec_va htotal (linuxIovecReadable_of_raw hbufs) hdesc)
    (by simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragStderr, ofLinux_fragPtsTo, ← ownFrag_op, ← Iris.ORA.assoc, ← eq_ofLinux_op_cpuOnly]; exact .rfl)
    (by simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragStderr, ofLinux_fragPtsTo, ← ownFrag_op, ← Iris.ORA.assoc, ← eq_ofLinux_op_cpuOnly]; exact .rfl)

/-- `SYS_writev` (`66`) on open `stdout` (`W0 = 1`) in interactive channel mode over `segs`
    backed by `RawIovecReadable fBufs segs`: appends `(concatIovecBytes segs).map .stdoutByte`
    to `fragChannelTrace evs`. -/
theorem step_sys_writev_stdout_channel_raw {pc : BitVec 64} {rb : MachineRegs}
    {dqFd dqIov : Iris.DFrac} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    {allBytes : Option (List (BitVec 8))}
    {segs : List (BitVec 64 × List (BitVec 8))} {fBufs : MachineFrag}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_WRITEV) (hfd : rb.x0.truncate 32 = 1#32)
    (hopen : (closed &&& 2#3) = 0#3 := by decide)
    (hiovcnt : (rb.x2.truncate 32).toNat = segs.length) (hmax_iov : segs.length ≤ UIO_MAXIOV)
    (hvec_va : segs ≠ [] → rb.x1.toNat + 16 * segs.length ≤ USER_VA_LIMIT)
    (htotal : (concatIovecBytes segs).length ≤ MAX_RW_COUNT)
    (hbufs : RawIovecReadable fBufs segs)
    (hdesc : desc.kind ≠ .localFile ∨ desc.offset + (concatIovecBytes segs).length ≤ MAX_LFS_FILESIZE := by decide) :
    let written := concatIovecBytes segs
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn 1#64 dqFd desc) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗
        ownFrag (fragChannelTrace evs) ∗ ownFrag (fragPtsTo rb.x1 dqIov (encodeIovecs segs)) ∗ ownFrag fBufs)
      iprop(ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 written.length }) ∗ ownFrag (fragFdOwn 1#64 dqFd desc) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗
        ownFrag (fragChannelTrace (evs ++ written.map .stdoutByte)) ∗ ownFrag (fragPtsTo rb.x1 dqIov (encodeIovecs segs)) ∗ ownFrag fBufs) := by
  refine rawStepAt4_of_linuxSyscallStep_frame (fFrame := cpuOnly fBufs) halign
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_writev_stdout_channel (dqFd := dqFd) (dqIov := dqIov) (pos := pos) (avail := avail)
      (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr) (closed := closed) (evs := evs)
      (allBytes := allBytes)
      hfd hopen hiovcnt hmax_iov hvec_va htotal (linuxIovecReadable_of_raw hbufs) hdesc)
    (by simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragStdinInteractive, ofLinux_fragChannelTrace,
          ofLinux_fragPtsTo, ← ownFrag_op, ← Iris.ORA.assoc, ← eq_ofLinux_op_cpuOnly]; exact .rfl)
    (by simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragStdinInteractive, ofLinux_fragChannelTrace,
          ofLinux_fragPtsTo, ← ownFrag_op, ← Iris.ORA.assoc, ← eq_ofLinux_op_cpuOnly]; exact .rfl)

/-- `SYS_writev` (`66`) on open `stderr` (`W0 = 2`) in interactive channel mode over `segs`
    backed by `RawIovecReadable fBufs segs`: appends `(concatIovecBytes segs).map .stderrByte`
    to `fragChannelTrace evs`. -/
theorem step_sys_writev_stderr_channel_raw {pc : BitVec 64} {rb : MachineRegs}
    {dqFd dqIov : Iris.DFrac} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    {allBytes : Option (List (BitVec 8))}
    {segs : List (BitVec 64 × List (BitVec 8))} {fBufs : MachineFrag}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_WRITEV) (hfd : rb.x0.truncate 32 = 2#32)
    (hopen : (closed &&& 4#3) = 0#3 := by decide)
    (hiovcnt : (rb.x2.truncate 32).toNat = segs.length) (hmax_iov : segs.length ≤ UIO_MAXIOV)
    (hvec_va : segs ≠ [] → rb.x1.toNat + 16 * segs.length ≤ USER_VA_LIMIT)
    (htotal : (concatIovecBytes segs).length ≤ MAX_RW_COUNT)
    (hbufs : RawIovecReadable fBufs segs)
    (hdesc : desc.kind ≠ .localFile ∨ desc.offset + (concatIovecBytes segs).length ≤ MAX_LFS_FILESIZE := by decide) :
    let written := concatIovecBytes segs
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn 2#64 dqFd desc) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗
        ownFrag (fragChannelTrace evs) ∗ ownFrag (fragPtsTo rb.x1 dqIov (encodeIovecs segs)) ∗ ownFrag fBufs)
      iprop(ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 written.length }) ∗ ownFrag (fragFdOwn 2#64 dqFd desc) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗
        ownFrag (fragChannelTrace (evs ++ written.map .stderrByte)) ∗ ownFrag (fragPtsTo rb.x1 dqIov (encodeIovecs segs)) ∗ ownFrag fBufs) := by
  refine rawStepAt4_of_linuxSyscallStep_frame (fFrame := cpuOnly fBufs) halign
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_writev_stderr_channel (dqFd := dqFd) (dqIov := dqIov) (pos := pos) (avail := avail)
      (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr) (closed := closed) (evs := evs)
      (allBytes := allBytes)
      hfd hopen hiovcnt hmax_iov hvec_va htotal (linuxIovecReadable_of_raw hbufs) hdesc)
    (by simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragStdinInteractive, ofLinux_fragChannelTrace,
          ofLinux_fragPtsTo, ← ownFrag_op, ← Iris.ORA.assoc, ← eq_ofLinux_op_cpuOnly]; exact .rfl)
    (by simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragStdinInteractive, ofLinux_fragChannelTrace,
          ofLinux_fragPtsTo, ← ownFrag_op, ← Iris.ORA.assoc, ← eq_ofLinux_op_cpuOnly]; exact .rfl)

/-- `SYS_writev` (`66`) on an open writable non-append `.localFile` descriptor. -/
theorem step_sys_writev_file_raw {pc : BitVec 64} {rb : MachineRegs} {fd : BitVec 64} {dqIov : Iris.DFrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry} {content : List (BitVec 8)} {segs : List (BitVec 64 × List (BitVec 8))} {fBufs : MachineFrag}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_WRITEV) (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat) (hfd_lt : fd.toNat < FsState.maxOpenFds) (hkind : desc.kind = .localFile)
    (hwritable : desc.accMode.canWrite = true) (happend : desc.append = false) (hpath : (normalizePath desc.path).isEmpty = false)
    (hfile : entries (normalizePath desc.path) = some (.file content)) (hiovcnt : (rb.x2.truncate 32).toNat = segs.length)
    (hmax_iov : segs.length ≤ UIO_MAXIOV) (hvec_va : segs ≠ [] → rb.x1.toNat + 16 * segs.length ≤ USER_VA_LIMIT)
    (htotal : (concatIovecBytes segs).length ≤ MAX_RW_COUNT) (hsafe : desc.offset + (concatIovecBytes segs).length ≤ FS_SAFE_MAX_FILESIZE)
    (hbufs : RawIovecReadable fBufs segs) :
    let written := concatIovecBytes segs; let normPath := normalizePath desc.path; let newContent := spliceFileWrite content desc.offset written
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd (.own 1) desc) ∗ ownFrag (fragFsEntries (.own 1) entries) ∗ ownFrag (fragPtsTo rb.x1 dqIov (encodeIovecs segs)) ∗ ownFrag fBufs)
      iprop(ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 written.length }) ∗ ownFrag (fragFdOwn fd (.own 1) { desc with offset := desc.offset + written.length }) ∗
            ownFrag (fragFsEntries (.own 1) (updateFsEntries entries normPath (some (.file newContent)))) ∗ ownFrag (fragPtsTo rb.x1 dqIov (encodeIovecs segs)) ∗ ownFrag fBufs) := by
  refine rawStepAt4_of_linuxSyscallStep_frame (fFrame := cpuOnly fBufs) halign
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_writev_file (dqIov := dqIov) hfd hfd_3 hfd_lt hkind hwritable happend hpath hfile hiovcnt hmax_iov hvec_va htotal hsafe (linuxIovecReadable_of_raw hbufs))
    (by simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragFsEntries, ofLinux_fragPtsTo, ← ownFrag_op, ← Iris.ORA.assoc, ← eq_ofLinux_op_cpuOnly]; exact .rfl)
    (by simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragFsEntries, ofLinux_fragPtsTo, ← ownFrag_op, ← Iris.ORA.assoc, ← eq_ofLinux_op_cpuOnly]; exact .rfl)

/-! ## Interactive Standard-Channel Syscall Rules (`SYS_read` / `SYS_write` on `stdin`/`stdout`/`stderr`) -/

/-- `SYS_write` (`64`) on open `stdout` (`W0 = 1`) in interactive channel mode, clamped to
    `MAX_RW_COUNT`: appends `(bs.take n).map .stdoutByte` to `fragChannelTrace evs`. -/
theorem step_sys_write_stdout_channel_clamped_raw {pc : BitVec 64} {rb : MachineRegs}
    {dq : Iris.DFrac} {pos : Nat} {bs avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    {allBytes : Option (List (BitVec 8))}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (hopen : (closed &&& 2#3) = 0#3 := by decide)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min bs.length MAX_RW_COUNT
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗
        ownFrag (fragChannelTrace evs))
      iprop(ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 n }) ∗
        ownFrag (fragPtsTo rb.x1 dq bs) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗
        ownFrag (fragChannelTrace (evs ++ (bs.take n).map .stdoutByte))) := by
  intro n
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragStdinInteractive,
          ofLinux_fragChannelTrace, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_write_stdout_channel_clamped (dq := dq) (pos := pos) (bufBs := bs) (avail := avail)
      (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr) (closed := closed) (evs := evs)
      (allBytes := allBytes)
      hfd hlen hopen hzero)
    (by
      rintro ret fPost ⟨rfl, rfl⟩
      simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragStdinInteractive,
        ofLinux_fragChannelTrace, ownFrag_op]
      exact .rfl)

/-- `SYS_write` (`64`) on open `stderr` (`W0 = 2`) in interactive channel mode, clamped to
    `MAX_RW_COUNT`: appends `(bs.take n).map .stderrByte` to `fragChannelTrace evs`. -/
theorem step_sys_write_stderr_channel_clamped_raw {pc : BitVec 64} {rb : MachineRegs}
    {dq : Iris.DFrac} {pos : Nat} {bs avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    {allBytes : Option (List (BitVec 8))}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 2#32)
    (hlen : rb.x2.toNat = bs.length)
    (hopen : (closed &&& 4#3) = 0#3 := by decide)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min bs.length MAX_RW_COUNT
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗
        ownFrag (fragChannelTrace evs))
      iprop(ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 n }) ∗
        ownFrag (fragPtsTo rb.x1 dq bs) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗
        ownFrag (fragChannelTrace (evs ++ (bs.take n).map .stderrByte))) := by
  intro n
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragStdinInteractive,
          ofLinux_fragChannelTrace, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_write_stderr_channel_clamped (dq := dq) (pos := pos) (bufBs := bs) (avail := avail)
      (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr) (closed := closed) (evs := evs)
      (allBytes := allBytes)
      hfd hlen hopen hzero)
    (by
      rintro ret fPost ⟨rfl, rfl⟩
      simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragStdinInteractive,
        ofLinux_fragChannelTrace, ownFrag_op]
      exact .rfl)

/-- `SYS_read` (`63`) on open `stdin` (`W0 = 0`) in interactive channel mode, clamped to
    `MAX_RW_COUNT`: advances `(pos, avail, queue)` via `interactiveReadStep` and appends
    `chunk.map .stdinByte` to `fragChannelTrace evs`. -/
theorem step_sys_read_stdin_interactive_clamped_raw {pc : BitVec 64} {rb : MachineRegs}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    {allBytes : Option (List (BitVec 8))}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (hzero : rb.x2.toNat = 0 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min rb.x2.toNat MAX_RW_COUNT
    let res := interactiveReadStep avail queue n
    let chunk := res.1
    let avail' := res.2.1
    let queue' := res.2.2
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗
        ownFrag (fragChannelTrace evs))
      iprop(ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
        ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
        ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
        ownFrag (fragStdinInteractive (pos + chunk.length) avail' queue' kIn kOut kErr closed allBytes) ∗
        ownFrag (fragChannelTrace (evs ++ chunk.map .stdinByte))) := by
  intro n res chunk avail' queue'
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragPtsToUninit, ofLinux_fragStdinInteractive,
          ofLinux_fragChannelTrace, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_read_stdin_interactive_clamped (pos := pos) (avail := avail) (queue := queue)
      (kIn := kIn) (kOut := kOut) (kErr := kErr) (closed := closed) (evs := evs)
      (allBytes := allBytes)
      (bufLen := rb.x2.toNat) hfd rfl hopen hzero)
    (by
      rintro ret fPost ⟨rfl, rfl⟩
      simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit,
        ofLinux_fragStdinInteractive, ofLinux_fragChannelTrace, ownFrag_op]
      exact .rfl)

end AtomSep
