/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.ModelSyscalls
import ProofLib.Core.LinuxMemHelpers
import ProofLib.Core.ModelSyscallsPpollCore

/-!
# Raw `SYS_ppoll` (`73`) Step Soundness (`ProofLib.Core.ModelSyscallsPpoll`)

- **Layer / Role**: Internal engine syscall model (`ProofLib:Proof`, imported **privately** by
  `ProofLib.Logic.Core`).
- **Purpose**: Wraps `ProofLib.Core.ModelSyscallsPpollCore` via `rawStepAt4_of_linuxSyscallStep_eq`
  to expose `RawStepAt4` soundness for `SYS_ppoll` (`73`) standard-descriptor validity probes
  (`nfds = 0` and `1 ≤ nfds ≤ 1024` over open `{0, 1, 2}` descriptors), plus the shared
  `ptsTo_full_cells_of_rel` cell/uninit extraction lemma.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open Arm64 Arm64.Process

theorem ptsTo_full_cells_of_rel {s : State} {addr : BitVec 64} {bs : List (BitVec 8)}
    {bf : MachineFrag}
    (hlen : bs.length ≤ 2 ^ 64)
    (hrel : MachineRelProp s (fragPtsTo addr (.own 1) bs • bf)) :
    (∀ (k : Nat) (hk : k < bs.length),
      s.mem.perm (addr + BitVec.ofNat 64 k) = some Perm.rw ∧
      s.mem.isLazyFree (addr + BitVec.ofNat 64 k) = false ∧
      s.mem.read8 (addr + BitVec.ofNat 64 k) = bs[k]'hk) ∧
    s.mem.canWrite addr bs.length = true ∧
    MachineRelProp s (fragPtsToUninit addr bs.length • bf) := by
  have hr : MachineRelProp s (fragPtsTo addr (.own 1) bs) := machineRelProp_mono hrel ⟨bf, rfl⟩
  have hlin : LinuxMemRel arm64VaSlotConfig s.mem s.os (LinuxMemFrag.fragPtsTo addr (.own 1) bs) := by
    have h1 := ((machineRelProp_iff_linux s _).mp hr).2.2.2
    rw [← ofLinux_fragPtsTo, toLinux_ofLinux] at h1
    exact h1
  have hbytes := linuxMemRel_ptsTo_bytes hlin
  obtain ⟨hperm, hcw⟩ := linuxMemRel_ptsTo_canWrite_full hlin
  have hcells : ∀ (k : Nat) (hk : k < bs.length),
      s.mem.perm (addr + BitVec.ofNat 64 k) = some Perm.rw ∧
      s.mem.isLazyFree (addr + BitVec.ofNat 64 k) = false ∧
      s.mem.read8 (addr + BitVec.ofNat 64 k) = bs[k]'hk := fun k hk => by
    have hdiff := LinuxMem.sub_add_ofNat64_toNat (addr := addr) (i := k) (by omega)
    exact ⟨hperm _ (by omega), (hbytes k hk).1, (hbytes k hk).2.1⟩
  have hrel_u : MachineRelProp s (fragPtsToUninit addr bs.length • bf) := by
    rcases hrel with ⟨hregs, htpidr, hdata, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin,
                      hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp⟩
    refine ⟨hregs, htpidr, ?_, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin,
            hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp⟩
    intro a c hc
    change ((fragPtsToUninit addr bs.length).dataMem a) • (bf.dataMem a) = some c at hc
    by_cases hidx : (a - addr).toNat < bs.length
    · let b := bs[(a - addr).toNat]'hidx
      have hfrag_q : (fragPtsTo addr (.own 1) bs).dataMem a =
          some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk b))) := by
        simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte, b]
      have hcell : ∀ c0,
          Iris.ORA.op (some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk b)) : DataCellUR))
            (bf.dataMem a) = some c0 → DataCellRel s.mem a c0 := by
        intro c0 hc0
        apply hdata a c0
        change (fragPtsTo addr (.own 1) bs).dataMem a • bf.dataMem a = some c0
        rw [hfrag_q]; exact hc0
      obtain ⟨hbfa, hperm_a, hnlf, _⟩ := dataCellRel_op_own_one_frame_none hcell
      have hfrag_u : (fragPtsToUninit addr bs.length).dataMem a =
          some (.inl (.excl (DiscreteVal.mk .uninit))) := by
        simp only [fragPtsToUninit, hlen, hidx, ↓reduceIte]
      rw [hfrag_u, hbfa] at hc
      injection hc with hc_eq; subst hc_eq
      exact ⟨hperm_a, hnlf⟩
    · have hfrag_u : (fragPtsToUninit addr bs.length).dataMem a = none := by
        simp only [fragPtsToUninit, hlen, hidx, ↓reduceIte]
      have hfrag_q : (fragPtsTo addr (.own 1) bs).dataMem a = none := by
        simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte]
      apply hdata a c
      change (fragPtsTo addr (.own 1) bs).dataMem a • bf.dataMem a = some c
      rw [hfrag_q]; rw [hfrag_u] at hc; exact hc
  exact ⟨hcells, hcw, hrel_u⟩

/-- `SYS_ppoll` (`73`) with `nfds = 0`, zero 16-byte `timespec` at `tsp ≠ 0`, and `sigmask = 0`. -/
theorem step_sys_ppoll_zero_raw {pc : BitVec 64} {rb : MachineRegs}
    {dqTsp : Iris.DFrac} {tspBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_PPOLL)
    (hnfds0 : (rb.x1.truncate 32).toNat = 0)
    (htsp_ne : rb.x2 ≠ 0#64)
    (htsp_nowrap : rb.x2.toNat + 16 ≤ 2 ^ 64)
    (htsp_len : tspBs.length = 16)
    (htsp_sec : word64OfBytesLE tspBs 0 = 0#64)
    (htsp_nsec : word64OfBytesLE tspBs 8 = 0#64)
    (hsigmask : rb.x3 = 0#64)
    (hufds_va : rb.x0.toNat ≤ USER_VA_LIMIT := by omega) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x2 dqTsp tspBs))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragPtsTo rb.x2 dqTsp tspBs)) := by
  have _ := htsp_nowrap
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragPtsTo, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_ppoll_zero hnfds0 htsp_ne htsp_len htsp_sec htsp_nsec hsigmask hufds_va)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-- `SYS_ppoll` (`73`) probing `nfds` (`1 ≤ nfds ≤ 1024`) open standard descriptors `{0, 1, 2}`
    with `events = 0`, zero 16-byte `timespec` at `tsp ≠ 0`, and `sigmask = 0`: clears every entry's
    `revents` to `0#16` (`ppollClearRevents ufdsBs`) and returns `x0 = 0#64`. -/
theorem step_sys_ppoll_stdio_raw {pc : BitVec 64} {rb : MachineRegs}
    {ufdsBs tspBs rem : List (BitVec 8)}
    {dqTsp dq1 dq2 : Iris.DFrac} {e1 e2 : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_PPOLL)
    (hnfds_pos : 0 < (rb.x1.truncate 32).toNat)
    (hnfds_max : (rb.x1.truncate 32).toNat ≤ FsState.maxOpenFds)
    (hufds_nowrap : rb.x0.toNat + (rb.x1.truncate 32).toNat * 8 ≤ 2 ^ 64)
    (hufds_valid : ValidPpollStdioBuf (rb.x1.truncate 32).toNat ufdsBs)
    (htsp_ne : rb.x2 ≠ 0#64)
    (htsp_nowrap : rb.x2.toNat + 16 ≤ 2 ^ 64)
    (htsp_len : tspBs.length = 16)
    (htsp_sec : word64OfBytesLE tspBs 0 = 0#64)
    (htsp_nsec : word64OfBytesLE tspBs 8 = 0#64)
    (hsigmask : rb.x3 = 0#64)
    (he1 : e1.kind = .stdio ∨ e1.kind = .localFile)
    (he2 : e2.kind = .stdio ∨ e2.kind = .localFile) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗
            ownFrag (fragPtsTo rb.x0 (.own 1) ufdsBs) ∗
            ownFrag (fragPtsTo rb.x2 dqTsp tspBs) ∗
            ownFrag (fragStdin rem) ∗
            ownFrag (fragFdOwn 1#64 dq1 e1) ∗
            ownFrag (fragFdOwn 2#64 dq2 e2))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
            ownFrag (fragPtsTo rb.x0 (.own 1) (ppollClearRevents ufdsBs)) ∗
            ownFrag (fragPtsTo rb.x2 dqTsp tspBs) ∗
            ownFrag (fragStdin rem) ∗
            ownFrag (fragFdOwn 1#64 dq1 e1) ∗
            ownFrag (fragFdOwn 2#64 dq2 e2)) := by
  have _ := hufds_nowrap
  have _ := htsp_nowrap
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragStdin, ofLinux_fragFdOwn, ownFrag_op]
        exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_ppoll_stdio hnfds_pos hnfds_max hufds_valid htsp_ne htsp_len htsp_sec htsp_nsec
      hsigmask he1 he2)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragStdin, ofLinux_fragFdOwn, ownFrag_op]
        exact .rfl)

/-- `SYS_ppoll` (`73`) probing `nfds` (`1 ≤ nfds ≤ 1024`) open standard descriptors `{0, 1, 2}`
    in interactive mode (`fragStdinInteractive` with `(closed &&& 1#3) = 0#3`), with `events = 0`,
    zero 16-byte `timespec` at `tsp ≠ 0`, and `sigmask = 0`: clears every entry's `revents` to
    `0#16` (`ppollClearRevents ufdsBs`), returns `x0 = 0#64`, and preserves `fragStdinInteractive`. -/
theorem step_sys_ppoll_stdio_interactive_raw {pc : BitVec 64} {rb : MachineRegs}
    {ufdsBs tspBs : List (BitVec 8)}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    {dqTsp dq1 dq2 : Iris.DFrac} {e1 e2 : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_PPOLL)
    (hnfds_pos : 0 < (rb.x1.truncate 32).toNat)
    (hnfds_max : (rb.x1.truncate 32).toNat ≤ FsState.maxOpenFds)
    (hufds_nowrap : rb.x0.toNat + (rb.x1.truncate 32).toNat * 8 ≤ 2 ^ 64)
    (hufds_valid : ValidPpollStdioBuf (rb.x1.truncate 32).toNat ufdsBs)
    (htsp_ne : rb.x2 ≠ 0#64)
    (htsp_nowrap : rb.x2.toNat + 16 ≤ 2 ^ 64)
    (htsp_len : tspBs.length = 16)
    (htsp_sec : word64OfBytesLE tspBs 0 = 0#64)
    (htsp_nsec : word64OfBytesLE tspBs 8 = 0#64)
    (hsigmask : rb.x3 = 0#64)
    (hopen0 : (closed &&& 1#3) = 0#3)
    (he1 : e1.kind = .stdio ∨ e1.kind = .localFile)
    (he2 : e2.kind = .stdio ∨ e2.kind = .localFile) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗
            ownFrag (fragPtsTo rb.x0 (.own 1) ufdsBs) ∗
            ownFrag (fragPtsTo rb.x2 dqTsp tspBs) ∗
            ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗
            ownFrag (fragFdOwn 1#64 dq1 e1) ∗
            ownFrag (fragFdOwn 2#64 dq2 e2))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
            ownFrag (fragPtsTo rb.x0 (.own 1) (ppollClearRevents ufdsBs)) ∗
            ownFrag (fragPtsTo rb.x2 dqTsp tspBs) ∗
            ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗
            ownFrag (fragFdOwn 1#64 dq1 e1) ∗
            ownFrag (fragFdOwn 2#64 dq2 e2)) := by
  have _ := hufds_nowrap
  have _ := htsp_nowrap
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragStdinInteractive, ofLinux_fragFdOwn, ownFrag_op]
        exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_ppoll_stdio_interactive hnfds_pos hnfds_max hufds_valid htsp_ne htsp_len htsp_sec htsp_nsec
      hsigmask hopen0 he1 he2)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragStdinInteractive, ofLinux_fragFdOwn, ownFrag_op]
        exact .rfl)

end AtomSep
