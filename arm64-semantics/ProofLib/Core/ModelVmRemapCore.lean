/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Mm.Mremap
public import ProofLib.Core.ModelVmSyscallsCore

/-!
# Architecture-Neutral Virtual-Memory `mremap` Core (`ProofLib.Core.ModelVmRemapCore`)

- **Layer / Role**: Internal engine VM syscall library (`ProofLib:Core`, zero ISA-specific
  imports).
- **Purpose**:
  1. Pure `AsmCore.Mem.remapRw` preservation lemmas (`remapRw_keepsFrozen`, `remapRw_userVaMapped`)
     and `fragPtsToUninit_add`.
  2. Unified frame-preserving `LinuxMemRel` transition lemmas for `Mem.remapRw` (standard
     `vaSlotsAt`, redeemable `vmaTokenAt`, large `.mib64` multi-slot `vmaTokenAt`, and zero-VA-slot
     in-place shrink).
  3. ISA-agnostic `LinuxSyscallStep` soundness theorems for `AsmCore.execMremapRel`:
     - `linuxStep_mremap_maymove_gen` / `linuxStep_mremap_maymove_at` /
       `linuxStep_mremap_maymove_vma_at` (both grow and shrink with `MREMAP_MAYMOVE`),
     - `linuxStep_mremap_maymove_vma_large_at` (multi-slot large `MREMAP_MAYMOVE` up to
       `g.maxLargeVmaBytes`),
     - `linuxStep_mremap_maymove_shrink_vma_at` (`MREMAP_MAYMOVE` shrink specialization with zero
       physical-budget input),
     - `linuxStep_mremap_shrink_zero` (`flags = 0` in-place shrink with zero VA-slot / VMA-token
       requirement).
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open AsmCore
open AsmCore.Process hiding pageAlignUp

local infixr:65 " ⊙ " => Iris.ORA.op
private local instance : Std.Associative (α := LinuxMemFrag) Iris.ORA.op :=
  ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
private local instance : Std.Commutative (α := LinuxMemFrag) Iris.ORA.op :=
  ⟨fun _ _ => Iris.ORA.comm⟩

/-! ## 1. Pure `Mem.remapRw` & `fragPtsToUninit` Lemmas -/

namespace LinuxMem

theorem remapRw_keepsFrozen (m : Memory) (oldBase : BitVec 64) (oldSize : Nat)
    (newBase : BitVec 64) (newSize : Nat) :
    KeepsFrozen m (m.remapRw oldBase oldSize newBase newSize) := by
  intro a hfr
  change (if (m.perm a).frozen then m.cells a else _) = m.cells a
  simp only [hfr, ↓reduceIte]

theorem remapRw_userVaMapped {vaLimit : Nat} (hlim : vaLimit ≤ 2 ^ 64) {m : Memory}
    (hva : UserVaMappedCore vaLimit m) {oldBase newBase : BitVec 64} {oldSize newSize : Nat}
    (hbound : newBase.toNat + newSize ≤ vaLimit) :
    UserVaMappedCore vaLimit (m.remapRw oldBase oldSize newBase newSize) := by
  intro a hmp
  by_cases hlt : a.toNat < vaLimit
  · exact hlt
  · have hn_new := not_sub_lt_of_outside (a := a) (base := newBase) (size := newSize)
      (by omega) (Or.inr (by omega))
    by_cases hfr : (m.perm a).frozen = true
    · have hc := remapRw_keepsFrozen m oldBase oldSize newBase newSize a hfr
      exact hva a (by simpa [Mem.perm, hc] using hmp)
    · have hnf : (m.perm a).frozen = false := Bool.eq_false_iff.mpr hfr
      by_cases hold : (a - oldBase).toNat < oldSize
      · have hc : (m.remapRw oldBase oldSize newBase newSize).cells a = none := by
          change (if (m.perm a).frozen then m.cells a
            else if (a - newBase).toNat < newSize then _
            else if (a - oldBase).toNat < oldSize then none
            else m.cells a) = none
          rw [hnf]; simp only [Bool.false_eq_true, ↓reduceIte, hn_new, hold]
        simp [Mem.perm, hc] at hmp
      · have hc : (m.remapRw oldBase oldSize newBase newSize).cells a = m.cells a := by
          change (if (m.perm a).frozen then m.cells a
            else if (a - newBase).toNat < newSize then _
            else if (a - oldBase).toNat < oldSize then none
            else m.cells a) = m.cells a
          rw [hnf]; simp only [Bool.false_eq_true, ↓reduceIte, hn_new, hold]
        exact hva a (by simpa [Mem.perm, hc] using hmp)

end LinuxMem

theorem LinuxMemFrag.fragPtsToUninit_add (addr : BitVec 64) {n1 n2 : Nat} (hsum : n1 + n2 ≤ 2 ^ 64) :
    LinuxMemFrag.fragPtsToUninit addr (n1 + n2) =
      LinuxMemFrag.fragPtsToUninit addr n1 ⊙
        LinuxMemFrag.fragPtsToUninit (addr + BitVec.ofNat 64 n1) n2 := by
  apply LinuxMemFrag.ext
  · funext a
    have hiff := LinuxMem.sub_add_ofNat_toNat_lt_iff (a := a) (addr := addr) hsum
    change (LinuxMemFrag.fragPtsToUninit addr (n1 + n2)).dataMem a =
      (LinuxMemFrag.fragPtsToUninit addr n1).dataMem a •
        (LinuxMemFrag.fragPtsToUninit (addr + BitVec.ofNat 64 n1) n2).dataMem a
    by_cases h1 : (a - addr).toNat < n1
    · have h2 : ¬ (a - (addr + BitVec.ofNat 64 n1)).toNat < n2 := by rw [hiff]; omega
      have h12 : (a - addr).toNat < n1 + n2 := by omega
      simp only [LinuxMemFrag.fragPtsToUninit, hsum, show n1 ≤ 2 ^ 64 by omega,
        show n2 ≤ 2 ^ 64 by omega, h1, h2, h12, ↓reduceIte]
      rfl
    · by_cases h2 : (a - (addr + BitVec.ofNat 64 n1)).toNat < n2
      · have h12 : (a - addr).toNat < n1 + n2 := by rw [hiff] at h2; omega
        simp only [LinuxMemFrag.fragPtsToUninit, hsum, show n1 ≤ 2 ^ 64 by omega,
          show n2 ≤ 2 ^ 64 by omega, h1, h2, h12, ↓reduceIte]
        rfl
      · have h12 : ¬ (a - addr).toNat < n1 + n2 := by rw [hiff] at h2; omega
        simp only [LinuxMemFrag.fragPtsToUninit, hsum, show n1 ≤ 2 ^ 64 by omega,
          show n2 ≤ 2 ^ 64 by omega, h1, h2, h12, ↓reduceIte]
        rfl
  · rfl
  · rfl

private theorem frozen_implies_mapped_core {p : Option Perm} (h : p.frozen = true) :
    p.mapped = true := by
  cases p with
  | none => cases h
  | some _ => rfl

private theorem vaOnly_op {f1 f2 : LinuxMemFrag}
    (h1 : f1.dataMem = (fun _ => none) ∧ f1.codeMem = (fun _ => none) ∧
      f1.os = { vaSlots := f1.os.vaSlots })
    (h2 : f2.dataMem = (fun _ => none) ∧ f2.codeMem = (fun _ => none) ∧
      f2.os = { vaSlots := f2.os.vaSlots }) :
    (f1 ⊙ f2).dataMem = (fun _ => none) ∧ (f1 ⊙ f2).codeMem = (fun _ => none) ∧
      (f1 ⊙ f2).os = { vaSlots := (f1 ⊙ f2).os.vaSlots } := by
  refine ⟨?_, ?_, ?_⟩
  · funext a; change f1.dataMem a • f2.dataMem a = none; rw [h1.1, h2.1]; rfl
  · funext a; change f1.codeMem a • f2.codeMem a = none; rw [h1.2.1, h2.2.1]; rfl
  · apply LinuxUR.ext
    · funext a; change f1.os.anonMem a • f2.os.anonMem a = none; rw [h1.2.2, h2.2.2]; rfl
    · change f1.os.brk • f2.os.brk = none; rw [h1.2.2, h2.2.2]; rfl
    · change f1.os.physBudget • f2.os.physBudget = ⟨0⟩; rw [h1.2.2, h2.2.2]; rfl
    · funext k; change f1.os.fds k • f2.os.fds k = none; rw [h1.2.2, h2.2.2]; rfl
    · change f1.os.fdCredit • f2.os.fdCredit = ⟨0⟩; rw [h1.2.2, h2.2.2]; rfl
    · change f1.os.stdin • f2.os.stdin = none; rw [h1.2.2, h2.2.2]; rfl
    · change f1.os.stdout • f2.os.stdout = none; rw [h1.2.2, h2.2.2]; rfl
    · change f1.os.stderr • f2.os.stderr = none; rw [h1.2.2, h2.2.2]; rfl
    · change f1.os.fsEntries • f2.os.fsEntries = none; rw [h1.2.2, h2.2.2]; rfl
    · rfl
    · change f1.os.sigActions • f2.os.sigActions = none; rw [h1.2.2, h2.2.2]; rfl
    · change f1.os.sigAltStack • f2.os.sigAltStack = none; rw [h1.2.2, h2.2.2]; rfl
    · change f1.os.sigMask • f2.os.sigMask = none; rw [h1.2.2, h2.2.2]; rfl
    · change f1.os.sigPending • f2.os.sigPending = none; rw [h1.2.2, h2.2.2]; rfl
    · change f1.os.oomMode • f2.os.oomMode = none; rw [h1.2.2, h2.2.2]; rfl

/-! ## 2. Frame-Preserving `LinuxMemRel` Transitions for `Mem.remapRw` -/

section LinuxMemRelRemap

variable {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}

/-- Core frame-preserving `Mem.remapRw` transition moving `[oldBase, oldBase + oldSize)` onto
    `[newBase, newBase + newSize)` (allowing arbitrary overlap whenever `m.unmapNonFrozen` leaves
    `[newBase, newBase + newSize)` mappable) with an arbitrary VA-only output fragment `fVaOut`
    justified by `hvas_out`. -/
theorem linuxMemRel_remapRw_core {oldBase newBase : BitVec 64} {oldSize newSize : Nat}
    {bs : List (BitVec 8)} {fVaOut frame : LinuxMemFrag}
    (hnew64 : newSize ≤ 2 ^ 64)
    (hold64 : oldSize ≤ 2 ^ 64)
    (hbs_old : bs.length ≤ oldSize)
    (hbs_new : bs.length ≤ newSize)
    (hcells_bs : ∀ (k : Nat) (hk : k < bs.length),
      m.perm (oldBase + BitVec.ofNat 64 k) = some Perm.rw ∧
      m.isLazyFree (oldBase + BitVec.ofNat 64 k) = false ∧
      m.read8 (oldBase + BitVec.ofNat 64 k) = bs[k]'hk)
    (hall_anon : ∀ i, i < oldSize → m.isAnon (oldBase + BitVec.ofNat 64 i) = true)
    (hcanMap_u : (m.unmapNonFrozen oldBase oldSize).canMap newBase newSize = true)
    (hva_only : fVaOut.dataMem = (fun _ => none) ∧ fVaOut.codeMem = (fun _ => none) ∧
      fVaOut.os = { vaSlots := fVaOut.os.vaSlots })
    (hrel : LinuxMemRel cfg m os
      (LinuxMemFrag.fragPtsToUninit oldBase oldSize ⊙
        LinuxMemFrag.fragAnonRange oldBase oldSize ⊙ frame))
    (hvas_out : VaSlotsRelCore cfg (m.remapRw oldBase oldSize newBase newSize)
      (fVaOut.os.vaSlots • frame.os.vaSlots)) :
    LinuxMemRel cfg (m.remapRw oldBase oldSize newBase newSize) os
      (LinuxMemFrag.fragPtsTo newBase (.own 1) bs ⊙
        LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs.length) (newSize - bs.length) ⊙
        LinuxMemFrag.fragAnonRange newBase newSize ⊙ fVaOut ⊙ frame) := by
  have hbs64 : bs.length ≤ 2 ^ 64 := by omega
  have htail64 : newSize - bs.length ≤ 2 ^ 64 := by omega
  let mU := m.unmapNonFrozen oldBase oldSize
  let m' := m.remapRw oldBase oldSize newBase newSize
  obtain ⟨hva_d, hva_c, hva_os⟩ := hva_only
  have hrel_fr : LinuxMemRel cfg m os frame :=
    linuxMemRel_mono_right (linuxMemRel_mono_right hrel)
  rcases hrel with ⟨hd, hc, _, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, _, hsa, hsas, hsm, hsp, hoom⟩
  have hfr_old : ∀ a, (a - oldBase).toNat < oldSize →
      frame.dataMem a = none ∧ m.perm a = some Perm.rw ∧ m.isLazyFree a = false := by
    intro a hidx
    have hfu : (LinuxMemFrag.fragPtsToUninit oldBase oldSize).dataMem a =
        some (.inl (.excl ⟨.uninit⟩)) := by
      simp only [LinuxMemFrag.fragPtsToUninit, hold64, hidx, ↓reduceIte]
    obtain ⟨hfr0, hp, hlf⟩ := dataCellRel_op_excl_frame_none (m := m) (a := a) (tag := .uninit)
      (fc := frame.dataMem a) fun c0 hc0 => hd a c0 (by
        change (LinuxMemFrag.fragPtsToUninit oldBase oldSize).dataMem a •
          ((LinuxMemFrag.fragAnonRange oldBase oldSize).dataMem a • frame.dataMem a) = some c0
        rw [hfu]; exact hc0)
    exact ⟨hfr0, hp, hlf⟩
  have hnew_cell : ∀ a, (hidx : (a - newBase).toNat < newSize) →
      (m.perm a).frozen = false ∧
      frame.dataMem a = none ∧
      m'.perm a = some Perm.rw ∧
      m'.isLazyFree a = false ∧
      m'.isAnon a = true ∧
      ((hbk : (a - newBase).toNat < bs.length) → m'.read8 a = bs[(a - newBase).toNat]'hbk) := by
    intro a hidx
    have hmU_unmap : (mU.perm a).mapped = false := by
      have hp := LinuxMem.pointwise_of_allPerm hcanMap_u hidx
      rw [LinuxMem.add_sub_toNat_cancel] at hp
      simpa using hp
    have hnf : (m.perm a).frozen = false := by
      cases hfr : (m.perm a).frozen
      · rfl
      · have hcU := LinuxMem.unmapNonFrozen_keepsFrozen m oldBase oldSize a hfr
        have hmp0 := frozen_implies_mapped_core hfr
        dsimp only [mU] at hmU_unmap
        rw [show (m.unmapNonFrozen oldBase oldSize).perm a = m.perm a by
          simp [Mem.perm, hcU], hmp0] at hmU_unmap
        cases hmU_unmap
    have hfra : frame.dataMem a = none := by
      by_cases hold_idx : (a - oldBase).toNat < oldSize
      · exact (hfr_old a hold_idx).1
      · cases hfv : frame.dataMem a with
        | none => rfl
        | some c0 =>
          have hfu : (LinuxMemFrag.fragPtsToUninit oldBase oldSize).dataMem a = none := by
            simp only [LinuxMemFrag.fragPtsToUninit, hold64, hold_idx, ↓reduceIte]
          have hdc : DataCellRel m a c0 := hd a c0 (by
            change (LinuxMemFrag.fragPtsToUninit oldBase oldSize).dataMem a •
              ((LinuxMemFrag.fragAnonRange oldBase oldSize).dataMem a • frame.dataMem a) = some c0
            rw [hfu, hfv]; rfl)
          have hm0 := LinuxMem.dataCellRel_mapped hdc
          have hcU := LinuxMem.unmapNonFrozen_cells_out m oldBase oldSize hold_idx
          dsimp only [mU] at hmU_unmap
          rw [show (m.unmapNonFrozen oldBase oldSize).perm a = m.perm a by
            simp [Mem.perm, hcU], hm0] at hmU_unmap
          cases hmU_unmap
    let off := (a - newBase).toNat
    let src := oldBase + BitVec.ofNat 64 off
    let b := if off < oldSize then m.read8 src else 0#8
    let vm : LinuxVmMeta := if off < oldSize then
      { lazyFree := m.isLazyFree src, anon := m.isAnon src }
    else {}
    have hm'_c : m'.cells a = some (some (Perm.rw, vm), b) := by
      change (if (m.perm a).frozen then m.cells a
        else if (a - newBase).toNat < newSize then some (some (Perm.rw, vm), b)
        else _) = some (some (Perm.rw, vm), b)
      rw [hnf]
      simp only [Bool.false_eq_true, ↓reduceIte, hidx]
    have hm'_perm : m'.perm a = some Perm.rw := by simp [Mem.perm, hm'_c]
    have hvm_anon : vm.anon = true := by
      dsimp only [vm]
      split
      · next hlt_old => exact hall_anon off hlt_old
      · rfl
    have hm'_anon : m'.isAnon a = true := by simp [Mem.isAnon, hm'_c, hvm_anon]
    have hvm_lf : vm.lazyFree = false := by
      dsimp only [vm]
      split
      · next hlt_old =>
        have hsrc_lt : (src - oldBase).toNat < oldSize := by
          rw [LinuxMem.sub_add_ofNat64_toNat (by omega)]
          exact hlt_old
        exact (hfr_old src hsrc_lt).2.2
      · rfl
    have hm'_nlf : m'.isLazyFree a = false := by simp [Mem.isLazyFree, hm'_c, hvm_lf]
    refine ⟨hnf, hfra, hm'_perm, hm'_nlf, hm'_anon, fun hbk => ?_⟩
    have hlt_old : off < oldSize := by dsimp only [off]; omega
    obtain ⟨_, _, hr8_src⟩ := hcells_bs off hbk
    have hb_eq : b = bs[off]'hbk := by
      dsimp only [b]; simp only [hlt_old, ↓reduceIte]; exact hr8_src
    simp [Mem.read8, hm'_c, hb_eq, off]
  have hcode_in : (LinuxMemFrag.fragPtsToUninit oldBase oldSize ⊙
      LinuxMemFrag.fragAnonRange oldBase oldSize ⊙ frame).codeMem = frame.codeMem := rfl
  have hcode_out : (LinuxMemFrag.fragPtsTo newBase (.own 1) bs ⊙
      LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs.length) (newSize - bs.length) ⊙
      LinuxMemFrag.fragAnonRange newBase newSize ⊙ fVaOut ⊙ frame).codeMem = frame.codeMem := by
    funext a
    change (LinuxMemFrag.fragPtsTo newBase (.own 1) bs).codeMem a •
      ((LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs.length) (newSize - bs.length)).codeMem a •
        ((LinuxMemFrag.fragAnonRange newBase newSize).codeMem a • (fVaOut.codeMem a • frame.codeMem a))) = _
    rw [hva_c]; rfl
  have hos_other : ∀ {α : Type} [Iris.UCMRA α] (proj : LinuxUR → α),
      (proj {} = Iris.UORA.unit) →
      (proj (LinuxMemFrag.fragAnonRange oldBase oldSize).os = Iris.UORA.unit) →
      (proj (LinuxMemFrag.fragAnonRange newBase newSize).os = Iris.UORA.unit) →
      (proj { vaSlots := fVaOut.os.vaSlots } = Iris.UORA.unit) →
      (∀ x y : LinuxUR, proj (x • y) = proj x • proj y) →
      proj (LinuxMemFrag.fragPtsTo newBase (.own 1) bs ⊙
        LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs.length) (newSize - bs.length) ⊙
        LinuxMemFrag.fragAnonRange newBase newSize ⊙ fVaOut ⊙ frame).os =
      proj (LinuxMemFrag.fragPtsToUninit oldBase oldSize ⊙
        LinuxMemFrag.fragAnonRange oldBase oldSize ⊙ frame).os := by
    intro α _ proj h0 han_old han_new hva_u hop
    change proj ((LinuxMemFrag.fragPtsTo newBase (.own 1) bs).os •
      ((LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs.length) (newSize - bs.length)).os •
        ((LinuxMemFrag.fragAnonRange newBase newSize).os • (fVaOut.os • frame.os)))) =
      proj ((LinuxMemFrag.fragPtsToUninit oldBase oldSize).os •
        ((LinuxMemFrag.fragAnonRange oldBase oldSize).os • frame.os))
    rw [hva_os]
    simp only [hop, h0, han_old, han_new, hva_u, LinuxMemFrag.fragPtsTo, LinuxMemFrag.fragPtsToUninit,
      Iris.UORA.unit_left_id]
  have hvas_eq : (LinuxMemFrag.fragPtsTo newBase (.own 1) bs ⊙
      LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs.length) (newSize - bs.length) ⊙
      LinuxMemFrag.fragAnonRange newBase newSize ⊙ fVaOut ⊙ frame).os.vaSlots =
      fVaOut.os.vaSlots • frame.os.vaSlots := by
    change (Iris.UORA.unit : VaAccount) • (Iris.UORA.unit • (Iris.UORA.unit • (fVaOut.os.vaSlots • frame.os.vaSlots))) = _
    rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id]
  refine ⟨?_,
    by rw [hcode_out]; rw [hcode_in] at hc
       exact LinuxMem.codeMem_rel_of_keepsFrozen (LinuxMem.remapRw_keepsFrozen m oldBase oldSize newBase newSize) hc,
    ?_,
    by rw [hos_other (fun u => u.brk) rfl rfl rfl rfl (fun _ _ => rfl)]; exact hbrk,
    by rw [hos_other (fun u => u.physBudget) rfl rfl rfl rfl (fun _ _ => rfl)]; exact hphys,
    by rw [hos_other (fun u => u.fds) rfl rfl rfl rfl (fun _ _ => rfl)]; exact hfds,
    by rw [hos_other (fun u => u.fdCredit) rfl rfl rfl rfl (fun _ _ => rfl)]; exact hfdc,
    by rw [hos_other (fun u => u.stdin) rfl rfl rfl rfl (fun _ _ => rfl),
           hos_other (fun u => u.stdout) rfl rfl rfl rfl (fun _ _ => rfl)]; exact hsi,
    by rw [hos_other (fun u => u.stdout) rfl rfl rfl rfl (fun _ _ => rfl),
           hos_other (fun u => u.stderr) rfl rfl rfl rfl (fun _ _ => rfl)]; exact hso,
    by rw [hos_other (fun u => u.stderr) rfl rfl rfl rfl (fun _ _ => rfl)]; exact hse,
    by rw [hos_other (fun u => u.fsEntries) rfl rfl rfl rfl (fun _ _ => rfl)]; exact hfs,
    by rw [hvas_eq]; exact hvas_out,
    by rw [hos_other (fun u => u.sigActions) rfl rfl rfl rfl (fun _ _ => rfl)]; exact hsa,
    by rw [hos_other (fun u => u.sigAltStack) rfl rfl rfl rfl (fun _ _ => rfl)]; exact hsas,
    by rw [hos_other (fun u => u.sigMask) rfl rfl rfl rfl (fun _ _ => rfl)]; exact hsm,
    by rw [hos_other (fun u => u.sigPending) rfl rfl rfl rfl (fun _ _ => rfl)]; exact hsp,
    by rw [hos_other (fun u => u.oomMode) rfl rfl rfl rfl (fun _ _ => rfl)]; exact hoom⟩
  · -- `dataMem`
    intro a c hca
    change (LinuxMemFrag.fragPtsTo newBase (.own 1) bs).dataMem a •
      ((LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs.length) (newSize - bs.length)).dataMem a •
        ((LinuxMemFrag.fragAnonRange newBase newSize).dataMem a • (fVaOut.dataMem a • frame.dataMem a))) = some c at hca
    rw [hva_d] at hca
    change (LinuxMemFrag.fragPtsTo newBase (.own 1) bs).dataMem a •
      ((LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs.length) (newSize - bs.length)).dataMem a •
        frame.dataMem a) = some c at hca
    have hiff := LinuxMem.sub_add_ofNat_toNat_lt_iff (a := a) (addr := newBase)
      (n1 := bs.length) (n2 := newSize - bs.length) (by omega)
    by_cases hidx : (a - newBase).toNat < newSize
    · obtain ⟨_, hfra, hm'_perm, hm'_nlf, _, hbs_props⟩ := hnew_cell a hidx
      rw [hfra] at hca
      by_cases hbk : (a - newBase).toNat < bs.length
      · have hnlt_tail : ¬ (a - (newBase + BitVec.ofNat 64 bs.length)).toNat < newSize - bs.length := by
          rw [hiff]; omega
        have hfp : (LinuxMemFrag.fragPtsTo newBase (.own 1) bs).dataMem a =
            some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk (bs[(a - newBase).toNat]'hbk)))) := by
          simp only [LinuxMemFrag.fragPtsTo, hbs64, hbk, ↓reduceIte, ↓reduceDIte]
        have hft : (LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs.length)
            (newSize - bs.length)).dataMem a = none := by
          simp only [LinuxMemFrag.fragPtsToUninit, htail64, hnlt_tail, ↓reduceIte]
        rw [hfp, hft] at hca
        change some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk (bs[(a - newBase).toNat]'hbk)))) = some c at hca
        injection hca with hc_eq; subst hc_eq
        exact ⟨Iris.DFrac.valid_own_one, bs[(a - newBase).toNat]'hbk, rfl, hm'_nlf, hbs_props hbk, hm'_perm⟩
      · have hlt_tail : (a - (newBase + BitVec.ofNat 64 bs.length)).toNat < newSize - bs.length := by
          rw [hiff]; omega
        have hfp : (LinuxMemFrag.fragPtsTo newBase (.own 1) bs).dataMem a = none := by
          simp only [LinuxMemFrag.fragPtsTo, hbs64, hbk, ↓reduceDIte, ↓reduceIte]
        have hft : (LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs.length)
            (newSize - bs.length)).dataMem a = some (.inl (.excl ⟨.uninit⟩)) := by
          simp only [LinuxMemFrag.fragPtsToUninit, htail64, hlt_tail, ↓reduceIte]
        rw [hfp, hft] at hca
        change some (.inl (.excl ⟨.uninit⟩)) = some c at hca
        injection hca with hc_eq; subst hc_eq
        exact ⟨hm'_perm, hm'_nlf⟩
    · have hn_bk : ¬ (a - newBase).toNat < bs.length := by omega
      have hn_tail : ¬ (a - (newBase + BitVec.ofNat 64 bs.length)).toNat < newSize - bs.length := by
        rw [hiff]; omega
      have hfp : (LinuxMemFrag.fragPtsTo newBase (.own 1) bs).dataMem a = none := by
        simp only [LinuxMemFrag.fragPtsTo, hbs64, hn_bk, ↓reduceDIte, ↓reduceIte]
      have hft : (LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs.length)
          (newSize - bs.length)).dataMem a = none := by
        simp only [LinuxMemFrag.fragPtsToUninit, htail64, hn_tail, ↓reduceIte]
      rw [hfp, hft] at hca
      change frame.dataMem a = some c at hca
      have hn_old : ¬ (a - oldBase).toNat < oldSize := fun hold_idx => by
        rw [(hfr_old a hold_idx).1] at hca; cases hca
      have hdc : DataCellRel m a c := hd a c (by
        have hfu : (LinuxMemFrag.fragPtsToUninit oldBase oldSize).dataMem a = none := by
          simp only [LinuxMemFrag.fragPtsToUninit, hold64, hn_old, ↓reduceIte]
        change (LinuxMemFrag.fragPtsToUninit oldBase oldSize).dataMem a •
          ((LinuxMemFrag.fragAnonRange oldBase oldSize).dataMem a • frame.dataMem a) = some c
        rw [hfu]; exact hca)
      have hm'_eq : m'.cells a = m.cells a := by
        change (if (m.perm a).frozen then m.cells a
          else if (a - newBase).toNat < newSize then _
          else if (a - oldBase).toNat < oldSize then none
          else m.cells a) = m.cells a
        by_cases hfr : (m.perm a).frozen = true
        · rw [hfr]; simp only [↓reduceIte]
        · have hnf : (m.perm a).frozen = false := Bool.eq_false_iff.mpr hfr
          rw [hnf]; simp only [Bool.false_eq_true, ↓reduceIte, hidx, hn_old]
      exact LinuxMem.dataCellRel_congr_cells hm'_eq hdc
  · -- `anonMem`
    intro a ag hag
    change (LinuxMemFrag.fragPtsTo newBase (.own 1) bs).os.anonMem a •
      ((LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs.length) (newSize - bs.length)).os.anonMem a •
        ((LinuxMemFrag.fragAnonRange newBase newSize).os.anonMem a •
          (fVaOut.os.anonMem a • frame.os.anonMem a))) = some ag at hag
    rw [hva_os] at hag
    change (LinuxMemFrag.fragAnonRange newBase newSize).os.anonMem a • frame.os.anonMem a = some ag at hag
    by_cases hidx : (a - newBase).toNat < newSize
    · obtain ⟨_, _, _, _, hm'_anon, _⟩ := hnew_cell a hidx
      have hfan : (LinuxMemFrag.fragAnonRange newBase newSize).os.anonMem a =
          some (Iris.toAgree (DiscreteVal.mk true)) := by
        simp only [LinuxMemFrag.fragAnonRange, hnew64, hidx, ↓reduceIte]
      rw [hfan] at hag
      cases hfa : frame.os.anonMem a with
      | none =>
        rw [hfa] at hag; injection hag with heq; subst heq
        exact ⟨rfl, fun _ => hm'_anon⟩
      | some ag2 =>
        have hag2 := (hrel_fr.2.2.1 a ag2 hfa).1
        rw [hfa, hag2] at hag
        change some ((Iris.toAgree (DiscreteVal.mk true) : Iris.Agree (DiscreteVal Bool)) •
          Iris.toAgree (DiscreteVal.mk true)) = some ag at hag
        rw [Iris.Agree.idemp] at hag
        injection hag with heq; subst heq
        exact ⟨rfl, fun _ => hm'_anon⟩
    · have hfan : (LinuxMemFrag.fragAnonRange newBase newSize).os.anonMem a = none := by
        simp only [LinuxMemFrag.fragAnonRange, hnew64, hidx, ↓reduceIte]
      rw [hfan] at hag
      obtain ⟨heq, han⟩ := hrel_fr.2.2.1 a ag hag
      refine ⟨heq, fun hmp => ?_⟩
      by_cases hfr : (m.perm a).frozen = true
      · have hm'_eq := LinuxMem.remapRw_keepsFrozen m oldBase oldSize newBase newSize a hfr
        have hmp0 : (m.perm a).mapped = true := by simpa [Mem.perm, hm'_eq] using hmp
        simpa [Mem.isAnon, hm'_eq] using han hmp0
      · have hnf : (m.perm a).frozen = false := Bool.eq_false_iff.mpr hfr
        by_cases hold_idx : (a - oldBase).toNat < oldSize
        · have hm'_none : m'.cells a = none := by
            change (if (m.perm a).frozen then m.cells a
              else if (a - newBase).toNat < newSize then _
              else if (a - oldBase).toNat < oldSize then none
              else m.cells a) = none
            rw [hnf]; simp only [Bool.false_eq_true, ↓reduceIte, hidx, hold_idx]
          dsimp only [m'] at hm'_none
          simp [Mem.perm, hm'_none] at hmp
        · have hm'_eq : m'.cells a = m.cells a := by
            change (if (m.perm a).frozen then m.cells a
              else if (a - newBase).toNat < newSize then _
              else if (a - oldBase).toNat < oldSize then none
              else m.cells a) = m.cells a
            rw [hnf]; simp only [Bool.false_eq_true, ↓reduceIte, hidx, hold_idx]
          dsimp only [m'] at hm'_eq
          have hmp0 : (m.perm a).mapped = true := by simpa [Mem.perm, hm'_eq] using hmp
          simpa [Mem.isAnon, hm'_eq] using han hmp0

/-- Standard `vaSlotsAt g 2`-consuming `Mem.remapRw` transition (`newSize ≤ g.maxVmaBytes`,
    supporting both growing and shrinking as long as `bs.length ≤ oldSize` and `bs.length ≤ newSize`). -/
theorem linuxMemRel_remapRw_at (g : VaGranularity) {oldBase newBase : BitVec 64}
    {oldSize newSize : Nat} {bs : List (BitVec 8)} {frame : LinuxMemFrag}
    (hnew : newSize ≤ g.maxVmaBytes)
    (hold64 : oldSize ≤ 2 ^ 64)
    (hnew_nowrap : newBase.toNat + newSize ≤ 2 ^ 64)
    (hbs_old : bs.length ≤ oldSize)
    (hbs_new : bs.length ≤ newSize)
    (hcells_bs : ∀ (k : Nat) (hk : k < bs.length),
      m.perm (oldBase + BitVec.ofNat 64 k) = some Perm.rw ∧
      m.isLazyFree (oldBase + BitVec.ofNat 64 k) = false ∧
      m.read8 (oldBase + BitVec.ofNat 64 k) = bs[k]'hk)
    (hall_anon : ∀ i, i < oldSize → m.isAnon (oldBase + BitVec.ofNat 64 i) = true)
    (hcanMap_u : (m.unmapNonFrozen oldBase oldSize).canMap newBase newSize = true)
    (hrel : LinuxMemRel cfg m os
      (LinuxMemFrag.fragPtsToUninit oldBase oldSize ⊙
        LinuxMemFrag.fragAnonRange oldBase oldSize ⊙
        LinuxMemFrag.fragVaSlotsAt g 2 ⊙ frame)) :
    LinuxMemRel cfg (m.remapRw oldBase oldSize newBase newSize) os
      (LinuxMemFrag.fragPtsTo newBase (.own 1) bs ⊙
        LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs.length) (newSize - bs.length) ⊙
        LinuxMemFrag.fragAnonRange newBase newSize ⊙ frame) := by
  have hsb_le := g.maxVmaBytes_le_2_36
  have hrel_core : LinuxMemRel cfg m os
      (LinuxMemFrag.fragPtsToUninit oldBase oldSize ⊙
        LinuxMemFrag.fragAnonRange oldBase oldSize ⊙ frame) :=
    linuxMemRel_mono_right (by
      rwa [show LinuxMemFrag.fragVaSlotsAt g 2 ⊙
          (LinuxMemFrag.fragPtsToUninit oldBase oldSize ⊙
            LinuxMemFrag.fragAnonRange oldBase oldSize ⊙ frame) =
        LinuxMemFrag.fragPtsToUninit oldBase oldSize ⊙
          LinuxMemFrag.fragAnonRange oldBase oldSize ⊙
          LinuxMemFrag.fragVaSlotsAt g 2 ⊙ frame by ac_rfl])
  have hva_in : VaSlotsRelCore cfg m ((LinuxMemFrag.fragVaSlotsAt g 2).os.vaSlots • frame.os.vaSlots) := by
    have h0 := linuxMemRel_vaSlots hrel
    have heq : (LinuxMemFrag.fragPtsToUninit oldBase oldSize ⊙
        LinuxMemFrag.fragAnonRange oldBase oldSize ⊙
        LinuxMemFrag.fragVaSlotsAt g 2 ⊙ frame).os.vaSlots =
      (LinuxMemFrag.fragVaSlotsAt g 2).os.vaSlots • frame.os.vaSlots := by
      change (Iris.UORA.unit : VaAccount) • (Iris.UORA.unit •
        ((LinuxMemFrag.fragVaSlotsAt g 2).os.vaSlots • frame.os.vaSlots)) = _
      rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id]
    rwa [heq] at h0
  let m' := m.remapRw oldBase oldSize newBase newSize
  have hvas_out : VaSlotsRelCore cfg m' (({} : LinuxMemFrag).os.vaSlots • frame.os.vaSlots) := by
    change VaSlotsRelCore cfg m' (Iris.UORA.unit • frame.os.vaSlots)
    rw [Iris.UORA.unit_left_id]
    refine vaSlotsRelCore_preserve_after_map_at g (m := m) (m' := m') (baseNat := newBase.toNat)
      (size := newSize) hva_in hnew fun a hout hp0 => ?_
    have hnidx := LinuxMem.not_sub_lt_of_outside hnew_nowrap hout
    have hnf : (m.perm a).frozen = false := by rw [hp0]
    by_cases hold_idx : (a - oldBase).toNat < oldSize
    · have hm'_none : m'.cells a = none := by
        change (if (m.perm a).frozen then m.cells a
          else if (a - newBase).toNat < newSize then _
          else if (a - oldBase).toNat < oldSize then none
          else m.cells a) = none
        rw [hnf]; simp only [Bool.false_eq_true, ↓reduceIte, hnidx, hold_idx]
      simp [Mem.perm, hm'_none]
    · have hm'_eq : m'.cells a = m.cells a := by
        change (if (m.perm a).frozen then m.cells a
          else if (a - newBase).toNat < newSize then _
          else if (a - oldBase).toNat < oldSize then none
          else m.cells a) = m.cells a
        rw [hnf]; simp only [Bool.false_eq_true, ↓reduceIte, hnidx, hold_idx]
      simpa [Mem.perm, hm'_eq] using hp0
  simpa only [LinuxMemFrag.empty_op] using
    linuxMemRel_remapRw_core (fVaOut := {}) (by omega) hold64 hbs_old hbs_new
      hcells_bs hall_anon hcanMap_u ⟨rfl, rfl, rfl⟩ hrel_core hvas_out

/-- `vmaToken`-accounting `Mem.remapRw` transition up to `g.maxLargeVmaBytes`: moves
    `fragVmaTokenAt g oldBase oldSize` onto `fragVmaTokenAt g newBase newSize` while updating
    `fragVaSlotsAt g kIn` to `fragVaSlotsAt g kOut` whenever
    `kOut + vmaTokenSlotCost g newSize ≤ kIn + vmaTokenSlotCost g oldSize`. -/
theorem linuxMemRel_remapRw_vma_large_at (g : VaGranularity) {oldBase newBase : BitVec 64}
    {oldSize newSize kIn kOut : Nat} {bs : List (BitVec 8)} {frame : LinuxMemFrag}
    (hold_pos : 0 < oldSize)
    (hnew_pos : 0 < newSize)
    (hnew : newSize ≤ g.maxLargeVmaBytes)
    (hold64 : oldSize ≤ 2 ^ 64)
    (hnew_nowrap : newBase.toNat + newSize ≤ 2 ^ 64)
    (hbs_old : bs.length ≤ oldSize)
    (hbs_new : bs.length ≤ newSize)
    (hk_bal : kOut + vmaTokenSlotCost g newSize ≤ kIn + vmaTokenSlotCost g oldSize)
    (hcells_bs : ∀ (k : Nat) (hk : k < bs.length),
      m.perm (oldBase + BitVec.ofNat 64 k) = some Perm.rw ∧
      m.isLazyFree (oldBase + BitVec.ofNat 64 k) = false ∧
      m.read8 (oldBase + BitVec.ofNat 64 k) = bs[k]'hk)
    (hall_anon : ∀ i, i < oldSize → m.isAnon (oldBase + BitVec.ofNat 64 i) = true)
    (hcanMap_u : (m.unmapNonFrozen oldBase oldSize).canMap newBase newSize = true)
    (hrel : LinuxMemRel cfg m os
      (LinuxMemFrag.fragPtsToUninit oldBase oldSize ⊙
        LinuxMemFrag.fragAnonRange oldBase oldSize ⊙
        LinuxMemFrag.fragVmaTokenAt g oldBase oldSize ⊙
        LinuxMemFrag.fragVaSlotsAt g kIn ⊙ frame)) :
    LinuxMemRel cfg (m.remapRw oldBase oldSize newBase newSize) os
      (LinuxMemFrag.fragPtsTo newBase (.own 1) bs ⊙
        LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs.length) (newSize - bs.length) ⊙
        LinuxMemFrag.fragAnonRange newBase newSize ⊙
        LinuxMemFrag.fragVmaTokenAt g newBase newSize ⊙
        LinuxMemFrag.fragVaSlotsAt g kOut ⊙ frame) := by
  have hsb_le := g.maxLargeVmaBytes_le_2_36
  have hro : LinuxMemRel cfg m os (LinuxMemFrag.fragPtsToUninit oldBase oldSize) :=
    linuxMemRel_mono_left hrel
  have hrel_core : LinuxMemRel cfg m os
      (LinuxMemFrag.fragPtsToUninit oldBase oldSize ⊙
        LinuxMemFrag.fragAnonRange oldBase oldSize ⊙ frame) :=
    linuxMemRel_mono_right (by
      rwa [show (LinuxMemFrag.fragVmaTokenAt g oldBase oldSize ⊙ LinuxMemFrag.fragVaSlotsAt g kIn) ⊙
          (LinuxMemFrag.fragPtsToUninit oldBase oldSize ⊙
            LinuxMemFrag.fragAnonRange oldBase oldSize ⊙ frame) =
        LinuxMemFrag.fragPtsToUninit oldBase oldSize ⊙
          LinuxMemFrag.fragAnonRange oldBase oldSize ⊙
          LinuxMemFrag.fragVmaTokenAt g oldBase oldSize ⊙
          LinuxMemFrag.fragVaSlotsAt g kIn ⊙ frame by ac_rfl])
  have hva_in : VaSlotsRelCore cfg m
      ((LinuxMemFrag.fragVmaTokenAt g oldBase oldSize).os.vaSlots •
        ((LinuxMemFrag.fragVaSlotsAt g kIn).os.vaSlots • frame.os.vaSlots)) := by
    have h0 := linuxMemRel_vaSlots hrel
    have heq : (LinuxMemFrag.fragPtsToUninit oldBase oldSize ⊙
        LinuxMemFrag.fragAnonRange oldBase oldSize ⊙
        LinuxMemFrag.fragVmaTokenAt g oldBase oldSize ⊙
        LinuxMemFrag.fragVaSlotsAt g kIn ⊙ frame).os.vaSlots =
      (LinuxMemFrag.fragVmaTokenAt g oldBase oldSize).os.vaSlots •
        ((LinuxMemFrag.fragVaSlotsAt g kIn).os.vaSlots • frame.os.vaSlots) := by
      change (Iris.UORA.unit : VaAccount) • (Iris.UORA.unit •
        ((LinuxMemFrag.fragVmaTokenAt g oldBase oldSize).os.vaSlots •
          ((LinuxMemFrag.fragVaSlotsAt g kIn).os.vaSlots • frame.os.vaSlots))) = _
      rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id]
    rwa [heq] at h0
  let m' := m.remapRw oldBase oldSize newBase newSize
  let fVaOut := LinuxMemFrag.fragVmaTokenAt g newBase newSize ⊙ LinuxMemFrag.fragVaSlotsAt g kOut
  have hvas_tok : VaSlotsRelCore cfg m'
      ((LinuxMemFrag.fragVmaTokenAt g newBase newSize).os.vaSlots •
        ((LinuxMemFrag.fragVaSlotsAt g kOut).os.vaSlots • frame.os.vaSlots)) := by
    refine vaSlotsRelCore_remap_vmaToken_large_at g hva_in hold_pos hnew_pos hnew hnew_nowrap hk_bal
      (fun a hout hold_idx => ?_) (fun a hout hnot_old hp0 => ?_)
    · have hnidx := LinuxMem.not_sub_lt_of_outside hnew_nowrap hout
      have hda : (LinuxMemFrag.fragPtsToUninit oldBase oldSize).dataMem a =
          some (.inl (.excl ⟨.uninit⟩)) := by
        simp only [LinuxMemFrag.fragPtsToUninit, hold64, hold_idx, ↓reduceIte]
      have hperm_rw : m.perm a = some Perm.rw := (hro.1 a _ hda).1
      have hnf : (m.perm a).frozen = false := by rw [hperm_rw]; rfl
      have hm'_none : m'.cells a = none := by
        change (if (m.perm a).frozen then m.cells a
          else if (a - newBase).toNat < newSize then _
          else if (a - oldBase).toNat < oldSize then none
          else m.cells a) = none
        rw [hnf]; simp only [Bool.false_eq_true, ↓reduceIte, hnidx, hold_idx]
      simp [Mem.perm, hm'_none]
    · have hnidx := LinuxMem.not_sub_lt_of_outside hnew_nowrap hout
      have hnf : (m.perm a).frozen = false := by rw [hp0]
      have hm'_eq : m'.cells a = m.cells a := by
        change (if (m.perm a).frozen then m.cells a
          else if (a - newBase).toNat < newSize then _
          else if (a - oldBase).toNat < oldSize then none
          else m.cells a) = m.cells a
        rw [hnf]; simp only [Bool.false_eq_true, ↓reduceIte, hnidx, hnot_old]
      simpa [Mem.perm, hm'_eq] using hp0
  have hvas_out : VaSlotsRelCore cfg m' (fVaOut.os.vaSlots • frame.os.vaSlots) := by
    have heq : fVaOut.os.vaSlots • frame.os.vaSlots =
        (LinuxMemFrag.fragVmaTokenAt g newBase newSize).os.vaSlots •
          ((LinuxMemFrag.fragVaSlotsAt g kOut).os.vaSlots • frame.os.vaSlots) :=
      Iris.ORA.assoc.symm
    rw [heq]; exact hvas_tok
  have hm := linuxMemRel_remapRw_core (fVaOut := fVaOut) (by omega) hold64 hbs_old hbs_new
    hcells_bs hall_anon hcanMap_u (vaOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩) hrel_core hvas_out
  rwa [show LinuxMemFrag.fragPtsTo newBase (.own 1) bs ⊙
        LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs.length) (newSize - bs.length) ⊙
        LinuxMemFrag.fragAnonRange newBase newSize ⊙
        LinuxMemFrag.fragVmaTokenAt g newBase newSize ⊙
        LinuxMemFrag.fragVaSlotsAt g kOut ⊙ frame =
      LinuxMemFrag.fragPtsTo newBase (.own 1) bs ⊙
        LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs.length) (newSize - bs.length) ⊙
        LinuxMemFrag.fragAnonRange newBase newSize ⊙ fVaOut ⊙ frame by dsimp only [fVaOut]; ac_rfl]

/-- Standard `vmaToken`-accounting `Mem.remapRw` transition (`newSize ≤ g.maxVmaBytes`, preserving
    `fragVaSlotsAt g 2` with `0` net slots consumed). -/
theorem linuxMemRel_remapRw_vma_at (g : VaGranularity) {oldBase newBase : BitVec 64}
    {oldSize newSize : Nat} {bs : List (BitVec 8)} {frame : LinuxMemFrag}
    (hold_pos : 0 < oldSize)
    (hnew_pos : 0 < newSize)
    (hnew : newSize ≤ g.maxVmaBytes)
    (hold64 : oldSize ≤ 2 ^ 64)
    (hnew_nowrap : newBase.toNat + newSize ≤ 2 ^ 64)
    (hbs_old : bs.length ≤ oldSize)
    (hbs_new : bs.length ≤ newSize)
    (hcells_bs : ∀ (k : Nat) (hk : k < bs.length),
      m.perm (oldBase + BitVec.ofNat 64 k) = some Perm.rw ∧
      m.isLazyFree (oldBase + BitVec.ofNat 64 k) = false ∧
      m.read8 (oldBase + BitVec.ofNat 64 k) = bs[k]'hk)
    (hall_anon : ∀ i, i < oldSize → m.isAnon (oldBase + BitVec.ofNat 64 i) = true)
    (hcanMap_u : (m.unmapNonFrozen oldBase oldSize).canMap newBase newSize = true)
    (hrel : LinuxMemRel cfg m os
      (LinuxMemFrag.fragPtsToUninit oldBase oldSize ⊙
        LinuxMemFrag.fragAnonRange oldBase oldSize ⊙
        LinuxMemFrag.fragVmaTokenAt g oldBase oldSize ⊙
        LinuxMemFrag.fragVaSlotsAt g 2 ⊙ frame)) :
    LinuxMemRel cfg (m.remapRw oldBase oldSize newBase newSize) os
      (LinuxMemFrag.fragPtsTo newBase (.own 1) bs ⊙
        LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs.length) (newSize - bs.length) ⊙
        LinuxMemFrag.fragAnonRange newBase newSize ⊙
        LinuxMemFrag.fragVmaTokenAt g newBase newSize ⊙
        LinuxMemFrag.fragVaSlotsAt g 2 ⊙ frame) := by
  have hnew_cost : vmaTokenSlotCost g newSize = 2 := by
    rw [← vaObsSlotCost_eq_vmaTokenSlotCost g (Nat.le_trans hnew g.maxVmaBytes_le_maxLargeVmaBytes)]
    exact vaObsSlotCost_eq_two_of_le g hnew
  have hold_ge2 := vmaTokenSlotCost_ge_two g oldSize
  exact linuxMemRel_remapRw_vma_large_at g hold_pos hnew_pos
    (Nat.le_trans hnew g.maxVmaBytes_le_maxLargeVmaBytes) hold64 hnew_nowrap hbs_old hbs_new
    (by omega) hcells_bs hall_anon hcanMap_u hrel

/-- Frame-preserving in-place `Mem.remapRw` shrink (`newSize ≤ oldSize`, `bs.length ≤ newSize`)
    at `oldBase`, requiring **zero** `fragVaSlotsAt` or `fragVmaTokenAt`. -/
theorem linuxMemRel_remapRw_inplace_shrink {oldBase : BitVec 64} {oldSize newSize : Nat}
    {bs : List (BitVec 8)} {frame : LinuxMemFrag}
    (hshrink : newSize ≤ oldSize)
    (hold64 : oldSize ≤ 2 ^ 64)
    (hbs_new : bs.length ≤ newSize)
    (hcells_bs : ∀ (k : Nat) (hk : k < bs.length),
      m.perm (oldBase + BitVec.ofNat 64 k) = some Perm.rw ∧
      m.isLazyFree (oldBase + BitVec.ofNat 64 k) = false ∧
      m.read8 (oldBase + BitVec.ofNat 64 k) = bs[k]'hk)
    (hall_anon : ∀ i, i < oldSize → m.isAnon (oldBase + BitVec.ofNat 64 i) = true)
    (hrel : LinuxMemRel cfg m os
      (LinuxMemFrag.fragPtsToUninit oldBase oldSize ⊙
        LinuxMemFrag.fragAnonRange oldBase oldSize ⊙ frame)) :
    LinuxMemRel cfg (m.remapRw oldBase oldSize oldBase newSize) os
      (LinuxMemFrag.fragPtsTo oldBase (.own 1) bs ⊙
        LinuxMemFrag.fragPtsToUninit (oldBase + BitVec.ofNat 64 bs.length) (newSize - bs.length) ⊙
        LinuxMemFrag.fragAnonRange oldBase newSize ⊙ frame) := by
  have hro := (linuxMemRel_ptsToUninit_canWrite (linuxMemRel_mono_left hrel)).1
  have hcanMap_u : (m.unmapNonFrozen oldBase oldSize).canMap oldBase newSize = true := by
    refine LinuxMem.allPerm_of_pointwise fun i hi => ?_
    have hidx : ((oldBase + BitVec.ofNat 64 i) - oldBase).toNat < oldSize := by
      rw [LinuxMem.sub_add_ofNat64_toNat (by omega)]; omega
    have hnf : (m.perm (oldBase + BitVec.ofNat 64 i)).frozen = false := by
      rw [(hro _ hidx).1]; rfl
    have hc := LinuxMem.unmapNonFrozen_cells_in m oldBase oldSize hidx hnf
    simp [Mem.perm, hc]
  have hvas_in : VaSlotsRelCore cfg m frame.os.vaSlots := by
    have h0 := linuxMemRel_vaSlots hrel
    have heq : (LinuxMemFrag.fragPtsToUninit oldBase oldSize ⊙
        LinuxMemFrag.fragAnonRange oldBase oldSize ⊙ frame).os.vaSlots = frame.os.vaSlots := by
      change (Iris.UORA.unit : VaAccount) • (Iris.UORA.unit • frame.os.vaSlots) = _
      rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id]
    rwa [heq] at h0
  let m' := m.remapRw oldBase oldSize oldBase newSize
  have hvas_out : VaSlotsRelCore cfg m' (({} : LinuxMemFrag).os.vaSlots • frame.os.vaSlots) := by
    change VaSlotsRelCore cfg m' (Iris.UORA.unit • frame.os.vaSlots)
    rw [Iris.UORA.unit_left_id]
    refine vaSlotsRelCore_mono_mem hvas_in fun a hp0 => ?_
    have hnf : (m.perm a).frozen = false := by rw [hp0]
    have hn_old : ¬ (a - oldBase).toNat < oldSize := fun hold_idx => by
      rw [(hro a hold_idx).1] at hp0; cases hp0
    have hn_new : ¬ (a - oldBase).toNat < newSize := by omega
    have hm'_eq : m'.cells a = m.cells a := by
      change (if (m.perm a).frozen then m.cells a
        else if (a - oldBase).toNat < newSize then _
        else if (a - oldBase).toNat < oldSize then none
        else m.cells a) = m.cells a
      rw [hnf]; simp only [Bool.false_eq_true, ↓reduceIte, hn_new, hn_old]
    simpa [Mem.perm, hm'_eq] using hp0
  simpa only [LinuxMemFrag.empty_op] using
    linuxMemRel_remapRw_core (fVaOut := {}) (by omega) hold64 (by omega) hbs_new
      hcells_bs hall_anon hcanMap_u ⟨rfl, rfl, rfl⟩ hrel hvas_out

end LinuxMemRelRemap

/-! ## 3. Shared `execMremapRel` Pre-State Extraction & Reduction Helpers -/

/-- Combine full `fragPtsTo addr (.own 1) bs` and trailing `fragPtsToUninit` into a single
    `fragPtsToUninit addr oldSize` while extracting pointwise cell facts on `bs` and `oldSize`. -/
private theorem mremap_extract_old {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {oldAddr : BitVec 64} {oldSize : Nat} {bs : List (BitVec 8)} {rest : LinuxMemFrag}
    (hold_pos : 0 < oldSize)
    (hold64 : oldSize ≤ 2 ^ 64)
    (hbs_le : bs.length ≤ oldSize)
    (hrel : LinuxMemRel cfg m os
      (LinuxMemFrag.fragPtsTo oldAddr (.own 1) bs ⊙
        LinuxMemFrag.fragPtsToUninit (oldAddr + BitVec.ofNat 64 bs.length) (oldSize - bs.length) ⊙
        LinuxMemFrag.fragAnonRange oldAddr oldSize ⊙ rest)) :
    (∀ (k : Nat) (hk : k < bs.length),
      m.perm (oldAddr + BitVec.ofNat 64 k) = some Perm.rw ∧
      m.isLazyFree (oldAddr + BitVec.ofNat 64 k) = false ∧
      m.read8 (oldAddr + BitVec.ofNat 64 k) = bs[k]'hk) ∧
    m.allPerm (fun p => !p.frozen) oldAddr oldSize = true ∧
    m.canMap oldAddr oldSize = false ∧
    m.allPerm (· == some Perm.rw) oldAddr oldSize = true ∧
    (∀ i, i < oldSize → m.isAnon (oldAddr + BitVec.ofNat 64 i) = true) ∧
    m.allAnon oldAddr oldSize = true := by
  have hbs64 : bs.length ≤ 2 ^ 64 := by omega
  have hpts := linuxMemRel_mono_left hrel
  have hbytes := linuxMemRel_ptsTo_bytes hpts
  have hrw_pts := (linuxMemRel_ptsTo_canWrite_full hpts).1
  have hcells_bs : ∀ (k : Nat) (hk : k < bs.length),
      m.perm (oldAddr + BitVec.ofNat 64 k) = some Perm.rw ∧
      m.isLazyFree (oldAddr + BitVec.ofNat 64 k) = false ∧
      m.read8 (oldAddr + BitVec.ofNat 64 k) = bs[k]'hk := fun k hk =>
    ⟨hrw_pts _ (by rw [LinuxMem.sub_add_ofNat64_toNat (by omega)]; exact hk),
     (hbytes k hk).1, (hbytes k hk).2.1⟩
  have hrel_u0 := linuxMemRel_ptsTo_to_uninit hbs64 hrel
  have hcomb : LinuxMemFrag.fragPtsToUninit oldAddr bs.length ⊙
      LinuxMemFrag.fragPtsToUninit (oldAddr + BitVec.ofNat 64 bs.length) (oldSize - bs.length) =
      LinuxMemFrag.fragPtsToUninit oldAddr oldSize := by
    have h1 := LinuxMemFrag.fragPtsToUninit_add oldAddr (n1 := bs.length) (n2 := oldSize - bs.length) (by omega)
    rw [show bs.length + (oldSize - bs.length) = oldSize by omega] at h1
    exact h1.symm
  have hrel_u : LinuxMemRel cfg m os
      (LinuxMemFrag.fragPtsToUninit oldAddr oldSize ⊙
        (LinuxMemFrag.fragAnonRange oldAddr oldSize ⊙ rest)) := by
    rwa [show LinuxMemFrag.fragPtsToUninit oldAddr oldSize ⊙
        (LinuxMemFrag.fragAnonRange oldAddr oldSize ⊙ rest) =
      LinuxMemFrag.fragPtsToUninit oldAddr bs.length ⊙
        LinuxMemFrag.fragPtsToUninit (oldAddr + BitVec.ofNat 64 bs.length) (oldSize - bs.length) ⊙
        LinuxMemFrag.fragAnonRange oldAddr oldSize ⊙ rest by rw [← hcomb]; ac_rfl]
  have hro_u := (linuxMemRel_ptsToUninit_canWrite (linuxMemRel_mono_left hrel_u)).1
  have hpoint_rw : ∀ i, i < oldSize → m.perm (oldAddr + BitVec.ofNat 64 i) = some Perm.rw :=
    fun i hi => (hro_u _ (by rw [LinuxMem.sub_add_ofNat64_toNat (by omega)]; exact hi)).1
  have hall_nf : m.allPerm (fun p => !p.frozen) oldAddr oldSize = true :=
    LinuxMem.allPerm_of_pointwise fun i hi => by rw [hpoint_rw i hi]; rfl
  have hall_rw : m.allPerm (· == some Perm.rw) oldAddr oldSize = true :=
    LinuxMem.allPerm_of_pointwise fun i hi => by rw [hpoint_rw i hi]; rfl
  have hcanMap_f : m.canMap oldAddr oldSize = false := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hold_pos)
    have hp0 : m.perm oldAddr = some Perm.rw := by simpa using hpoint_rw 0 hold_pos
    change m.allPerm (fun p => !p.mapped) oldAddr oldSize = false
    rw [hk, Mem.allPerm, hp0]; rfl
  have hran : LinuxMemRel cfg m os (LinuxMemFrag.fragAnonRange oldAddr oldSize) :=
    linuxMemRel_mono_left (linuxMemRel_mono_right hrel_u)
  have hall_anon_pt : ∀ i, i < oldSize → m.isAnon (oldAddr + BitVec.ofNat 64 i) = true := by
    intro i hi
    have hlt : ((oldAddr + BitVec.ofNat 64 i) - oldAddr).toNat < oldSize := by
      rw [LinuxMem.sub_add_ofNat64_toNat (by omega)]; exact hi
    have han : (LinuxMemFrag.fragAnonRange oldAddr oldSize).os.anonMem
        (oldAddr + BitVec.ofNat 64 i) = some (Iris.toAgree (DiscreteVal.mk true)) := by
      simp only [LinuxMemFrag.fragAnonRange, hold64, hlt, ↓reduceIte]
    exact (hran.2.2.1 _ _ han).2 (by rw [hpoint_rw i hi]; rfl)
  exact ⟨hcells_bs, hall_nf, hcanMap_f, hall_rw, hall_anon_pt, LinuxMem.allAnon_of_pointwise hall_anon_pt⟩

private theorem mremap_combine_uninit {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {oldAddr : BitVec 64} {oldSize : Nat} {bs : List (BitVec 8)} {rest : LinuxMemFrag}
    (hold64 : oldSize ≤ 2 ^ 64)
    (hbs_le : bs.length ≤ oldSize)
    (hrel : LinuxMemRel cfg m os
      (LinuxMemFrag.fragPtsTo oldAddr (.own 1) bs ⊙
        LinuxMemFrag.fragPtsToUninit (oldAddr + BitVec.ofNat 64 bs.length) (oldSize - bs.length) ⊙
        rest)) :
    LinuxMemRel cfg m os (LinuxMemFrag.fragPtsToUninit oldAddr oldSize ⊙ rest) := by
  have hrel_u0 := linuxMemRel_ptsTo_to_uninit (by omega) hrel
  have hcomb : LinuxMemFrag.fragPtsToUninit oldAddr bs.length ⊙
      LinuxMemFrag.fragPtsToUninit (oldAddr + BitVec.ofNat 64 bs.length) (oldSize - bs.length) =
      LinuxMemFrag.fragPtsToUninit oldAddr oldSize := by
    have h1 := LinuxMemFrag.fragPtsToUninit_add oldAddr (n1 := bs.length) (n2 := oldSize - bs.length) (by omega)
    rw [show bs.length + (oldSize - bs.length) = oldSize by omega] at h1
    exact h1.symm
  rwa [show LinuxMemFrag.fragPtsToUninit oldAddr oldSize ⊙ rest =
    LinuxMemFrag.fragPtsToUninit oldAddr bs.length ⊙
      LinuxMemFrag.fragPtsToUninit (oldAddr + BitVec.ofNat 64 bs.length) (oldSize - bs.length) ⊙
      rest by rw [← hcomb]; ac_rfl]

private theorem execMremapRel_maymove_iff (env : LinuxSyscallEnv) {args : SyscallArgs}
    {m : Memory} {os : LinuxOsState} {P : SyscallResult → Prop}
    (hflags : args.a3 = MREMAP_MAYMOVE)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < args.a1.toNat)
    (hnew_pos : 0 < args.a2.toNat)
    (hnew_lim : args.a2.toNat ≤ env.cfg.vaLimit)
    (hold_lim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hall_nf : m.allPerm (fun p => !p.frozen) args.a0 (pageAlignUp args.a1.toNat) = true)
    (hcanMap_f : m.canMap args.a0 (pageAlignUp args.a1.toNat) = false)
    (hall_rw : m.allPerm (· == some Perm.rw) args.a0 (pageAlignUp args.a1.toNat) = true)
    (hall_anon : m.allAnon args.a0 (pageAlignUp args.a1.toNat) = true)
    (hrlim : os.rlimits = {}) :
    let oldAligned := pageAlignUp args.a1.toNat
    let newAligned := pageAlignUp args.a2.toNat
    let mU := m.unmapNonFrozen args.a0 oldAligned
    let newTotal :=
      if decide (oldAligned ≤ newAligned) then os.totalVm + (newAligned - oldAligned)
      else os.totalVm - (oldAligned - newAligned)
    let newData :=
      if decide (oldAligned ≤ newAligned) then
        os.dataVm + (if os.isStackByte args.a0 then 0 else newAligned - oldAligned)
      else
        os.dataVm - m.countDataRw os.isStackByte (args.a0 + BitVec.ofNat 64 newAligned) (oldAligned - newAligned)
    AsmCore.execMremapRel env.abi args m os P ↔
      P (SyscallResult.retVal m os (-ENOMEM)) ∨
      P (SyscallResult.retVal m os EFAULT_RET) ∨
      (∃ newBase, ValidMmapAddr env.cfg.vaLimit mU newBase newAligned ∧
        P (if !decide (newAligned ≤ os.physMemAvail + oldAligned) then
          SyscallResult.oom m os
        else
          SyscallResult.retVal (m.remapRw args.a0 oldAligned newBase newAligned)
            (((os.setPhysMemAvail (os.physMemAvail + oldAligned - newAligned)).setVmAccounting
              newTotal newData).remapStackRange args.a0 oldAligned newBase newAligned (os.isStackByte args.a0)) newBase)) ∨
      ((¬ ∃ newBase, ValidMmapAddr env.cfg.vaLimit mU newBase newAligned) ∧
        P (SyscallResult.retVal m os (-ENOMEM))) := by
  intro oldAligned newAligned mU newTotal newData
  have hlim48 := env.cfg.vaLimit_le
  have hpg_val : PAGE_SIZE = 4096 := rfl
  have hunt : env.abi.untagAddr args.a0 = args.a0 := env.untag_of_le args.a0 (by omega)
  have hold_max : args.a1.toNat ≤ 2 ^ 64 - PAGE_SIZE := by
    have := le_pageAlignUp args.a1.toNat; omega
  have hfl_ok : (MREMAP_MAYMOVE != 0#64 && MREMAP_MAYMOVE != MREMAP_MAYMOVE) = false := by decide
  have hfl_n0 : (MREMAP_MAYMOVE == 0#64) = false := by decide
  have hpg_ok : (args.a0.toNat % PAGE_SIZE != 0) = false := by simp [hpg]
  have hnew_ne0 : (args.a2.toNat == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hold_ne0 : (args.a1.toNat == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  unfold AsmCore.execMremapRel LinuxOsState.rlimitAsExceeded LinuxOsState.rlimitDataExceeded
  rw [env.vaLimit_eq, hunt, hflags]
  simp only [hfl_ok, hfl_n0, hpg_ok, hnew_ne0, hold_ne0, hrlim,
    decide_eq_true hnew_lim, decide_eq_true hold_max, decide_eq_true hold_lim,
    hall_nf, hcanMap_f, hall_rw, hall_anon,
    Bool.not_true, Bool.and_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    oldAligned, newAligned, mU, newTotal, newData]

private theorem execMremapRel_shrink_zero_iff (env : LinuxSyscallEnv) {args : SyscallArgs}
    {m : Memory} {os : LinuxOsState} {P : SyscallResult → Prop}
    (hflags : args.a3 = 0#64)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < args.a1.toNat)
    (hnew_pos : 0 < args.a2.toNat)
    (hshrink : pageAlignUp args.a2.toNat ≤ pageAlignUp args.a1.toNat)
    (hold_lim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hall_nf : m.allPerm (fun p => !p.frozen) args.a0 (pageAlignUp args.a1.toNat) = true)
    (hcanMap_f : m.canMap args.a0 (pageAlignUp args.a1.toNat) = false)
    (hall_rw : m.allPerm (· == some Perm.rw) args.a0 (pageAlignUp args.a1.toNat) = true)
    (hall_anon : m.allAnon args.a0 (pageAlignUp args.a1.toNat) = true) :
    let oldAligned := pageAlignUp args.a1.toNat
    let newAligned := pageAlignUp args.a2.toNat
    AsmCore.execMremapRel env.abi args m os P ↔
      P (SyscallResult.retVal m os (-ENOMEM)) ∨
      P (SyscallResult.retVal m os EFAULT_RET) ∨
      P (SyscallResult.retVal (m.remapRw args.a0 oldAligned args.a0 newAligned)
        (((os.setPhysMemAvail (os.physMemAvail + oldAligned - newAligned)).setVmAccounting
          (os.totalVm - (oldAligned - newAligned))
          (os.dataVm - m.countDataRw os.isStackByte (args.a0 + BitVec.ofNat 64 newAligned) (oldAligned - newAligned))).clearStackRange
          (args.a0 + BitVec.ofNat 64 newAligned) (oldAligned - newAligned)) args.a0) := by
  intro oldAligned newAligned
  have hlim48 := env.cfg.vaLimit_le
  have hpg_val : PAGE_SIZE = 4096 := rfl
  have hunt : env.abi.untagAddr args.a0 = args.a0 := env.untag_of_le args.a0 (by omega)
  have hnew_lim : args.a2.toNat ≤ env.cfg.vaLimit := by
    have := le_pageAlignUp args.a2.toNat; omega
  have hold_max : args.a1.toNat ≤ 2 ^ 64 - PAGE_SIZE := by
    have := le_pageAlignUp args.a1.toNat; omega
  have hfl_ok : (0#64 != 0#64 && 0#64 != MREMAP_MAYMOVE) = false := by decide
  have hfl_0 : (0#64 == 0#64) = true := rfl
  have hpg_ok : (args.a0.toNat % PAGE_SIZE != 0) = false := by simp [hpg]
  have hnew_ne0 : (args.a2.toNat == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hold_ne0 : (args.a1.toNat == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  unfold AsmCore.execMremapRel
  rw [env.vaLimit_eq, hunt, hflags]
  simp only [hfl_ok, hfl_0, hpg_ok, hnew_ne0, hold_ne0,
    decide_eq_true hnew_lim, decide_eq_true hold_max, decide_eq_true hold_lim,
    decide_eq_true hshrink, hall_nf, hcanMap_f, hall_rw, hall_anon,
    Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    oldAligned, newAligned]

private theorem mkRefusalOutcome {env : LinuxSyscallEnv} {m : Memory} {os : LinuxOsState}
    {fPre : LinuxMemFrag} {onExit : ProcessOutcome → Prop}
    {onOom : Memory → LinuxOsState → Prop}
    {post : BitVec 64 → LinuxMemFrag → Prop} {ret : BitVec 64}
    (hva : UserVaMappedCore env.cfg.vaLimit m) (hsig : SigStateInvCore os)
    (hpost : post ret fPre) :
    LinuxSyscallOutcomeOk env m os fPre onExit onOom post (SyscallResult.retVal m os ret) :=
  ⟨keepsFrozen_refl m, Or.inr (Or.inr ⟨rfl, rfl, rfl, hva, hsig, fPre, fun _ h => h, hpost⟩)⟩

/-! ## 4. Architecture-Neutral `LinuxSyscallStep` Theorems for `execMremapRel` -/

/-- Master internal `MREMAP_MAYMOVE` step parameterized by `withVma`, input/output VA slots
    `kIn`/`kOut`, and an unmapped-window existence witness `hhex`, unifying standard, VMA-token,
    shrink-VMA, and multi-slot large `mremap` theorems. -/
private theorem linuxStep_mremap_maymove_master (env : LinuxSyscallEnv) (g : VaGranularity)
    (withVma : Bool) (kIn kOut : Nat)
    {args : SyscallArgs} {bs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hflags : args.a3 = MREMAP_MAYMOVE)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < args.a1.toNat)
    (hnew_pos : 0 < args.a2.toNat)
    (hnew : pageAlignUp args.a2.toNat ≤ g.maxLargeVmaBytes)
    (hold_lim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hbs_le : bs.length ≤ pageAlignUp args.a1.toNat)
    (hhex : ∀ mU : Memory,
      VaSlotsRelCore env.cfg mU (VaAccount.ofPool g { val := kIn }) →
      ∃ newBase, ValidMmapAddr env.cfg.vaLimit mU newBase (pageAlignUp args.a2.toNat))
    (hno_vma_std : withVma = false →
      pageAlignUp args.a2.toNat ≤ g.maxVmaBytes ∧ kIn = 2 ∧ kOut = 0)
    (hvma_bal : withVma = true →
      kOut + vmaTokenSlotCost g (pageAlignUp args.a2.toNat) ≤
        kIn + vmaTokenSlotCost g (pageAlignUp args.a1.toNat)) :
    let oldAligned := pageAlignUp args.a1.toNat
    let newAligned := pageAlignUp args.a2.toNat
    let keepLen := min bs.length newAligned
    let physNeed := newAligned - oldAligned
    let physRefund := oldAligned - newAligned
    let fPre :=
      LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
      LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
      LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙
      (if withVma then LinuxMemFrag.fragVmaTokenAt g args.a0 oldAligned else {}) ⊙
      LinuxMemFrag.fragVaSlotsAt g kIn ⊙
      LinuxMemFrag.fragPhysMem physNeed
    LinuxSyscallStep env AsmCore.execMremapRel args fPre onExit onOom
      (fun ret fPost =>
        (MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
          ret.toNat + newAligned ≤ env.cfg.vaLimit ∧
          fPost = LinuxMemFrag.fragPtsTo ret (.own 1) (bs.take newAligned) ⊙
            LinuxMemFrag.fragPtsToUninit (ret + BitVec.ofNat 64 keepLen) (newAligned - keepLen) ⊙
            LinuxMemFrag.fragAnonRange ret newAligned ⊙
            (if withVma then LinuxMemFrag.fragVmaTokenAt g ret newAligned ⊙ LinuxMemFrag.fragVaSlotsAt g kOut else {}) ⊙
            LinuxMemFrag.fragPhysMem physRefund) ∨
        ((ret = -ENOMEM ∨ ret = EFAULT_RET) ∧ fPost = fPre)) := by
  intro oldAligned newAligned keepLen physNeed physRefund fPre m os hva hsig hrel
  have hlim48 := env.cfg.vaLimit_le
  have hlim_ge := env.cfg.vaLimit_ge_base
  have hsb_le := g.maxLargeVmaBytes_le_2_36
  have hold_al_pos : 0 < oldAligned := pageAlignUp_pos hold_pos
  have hnew_al_pos : 0 < newAligned := pageAlignUp_pos hnew_pos
  have hold64 : oldAligned ≤ 2 ^ 64 := by omega
  have hnew_lim : args.a2.toNat ≤ env.cfg.vaLimit := by
    have := le_pageAlignUp args.a2.toNat; omega
  obtain ⟨hcells_bs, hall_nf, hcanMap_f, hall_rw, hall_anon_pt, hall_anon⟩ :=
    mremap_extract_old hold_al_pos hold64 hbs_le hrel
  have hphys_le : physNeed ≤ os.physMemAvail :=
    linuxMemRel_physBudget_le (linuxMemRel_mono_left (by
      rwa [show LinuxMemFrag.fragPhysMem physNeed ⊙
          (LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
            LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
            LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙
            (if withVma then LinuxMemFrag.fragVmaTokenAt g args.a0 oldAligned else {}) ⊙
            LinuxMemFrag.fragVaSlotsAt g kIn) = fPre by dsimp only [fPre]; ac_rfl]))
  have hphys_ok : newAligned ≤ os.physMemAvail + oldAligned := by
    dsimp only [physNeed] at hphys_le; omega
  let mU := m.unmapNonFrozen args.a0 oldAligned
  have hvas_u : VaSlotsRelCore env.cfg mU (VaAccount.ofPool g { val := kIn }) := by
    have hr_va : LinuxMemRel env.cfg m os (LinuxMemFrag.fragVaSlotsAt g kIn) :=
      linuxMemRel_mono_left (by
        rwa [show LinuxMemFrag.fragVaSlotsAt g kIn ⊙
            (LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
              LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
              LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙
              (if withVma then LinuxMemFrag.fragVmaTokenAt g args.a0 oldAligned else {}) ⊙
              LinuxMemFrag.fragPhysMem physNeed) = fPre by dsimp only [fPre]; ac_rfl])
    exact vaSlotsRelCore_mono_mem (linuxMemRel_vaSlots hr_va)
      (fun _ hp0 => LinuxMem.unmapNonFrozen_perm_none_mono m args.a0 oldAligned hp0)
  have hex_u : ∃ newBase, ValidMmapAddr env.cfg.vaLimit mU newBase newAligned := hhex mU hvas_u
  have hiff := fun P => execMremapRel_maymove_iff env (m := m) (os := os) (P := P)
    hflags hpg hold_pos hnew_pos hnew_lim hold_lim hall_nf hcanMap_f hall_rw hall_anon hsig.2.2
  constructor
  · exact ⟨SyscallResult.retVal m os (-ENOMEM), fun P hP => (hiff P).mpr (Or.inl hP)⟩
  · intro P hP
    rcases (hiff P).mp hP with hEnomem | hEfault | ⟨newBase, ⟨_, _, hmin, hpg_new, hlim_new, hcanMap_u⟩, hPb⟩ | ⟨hno, _⟩
    · exact ⟨SyscallResult.retVal m os (-ENOMEM), hEnomem,
        mkRefusalOutcome hva hsig (Or.inr ⟨Or.inl rfl, rfl⟩)⟩
    · exact ⟨SyscallResult.retVal m os EFAULT_RET, hEfault,
        mkRefusalOutcome hva hsig (Or.inr ⟨Or.inr rfl, rfl⟩)⟩
    · let newTotal :=
        if decide (oldAligned ≤ newAligned) then os.totalVm + (newAligned - oldAligned)
        else os.totalVm - (oldAligned - newAligned)
      let newData :=
        if decide (oldAligned ≤ newAligned) then
          os.dataVm + (if os.isStackByte args.a0 then 0 else newAligned - oldAligned)
        else
          os.dataVm - m.countDataRw os.isStackByte (args.a0 + BitVec.ofNat 64 newAligned) (oldAligned - newAligned)
      change P (if !decide (newAligned ≤ os.physMemAvail + oldAligned) then
          SyscallResult.oom m os
        else
          SyscallResult.retVal (m.remapRw args.a0 oldAligned newBase newAligned)
            (((os.setPhysMemAvail (os.physMemAvail + oldAligned - newAligned)).setVmAccounting
              newTotal newData).remapStackRange args.a0 oldAligned newBase newAligned (os.isStackByte args.a0)) newBase) at hPb
      simp only [decide_eq_true hphys_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPb
      have hnew_nowrap : newBase.toNat + newAligned ≤ 2 ^ 64 := by omega
      let bs' := bs.take newAligned
      have hbs'_len : bs'.length = keepLen := by
        dsimp only [bs', keepLen]; simp only [List.length_take]; omega
      have hbs'_old : bs'.length ≤ oldAligned := by rw [hbs'_len]; dsimp only [keepLen]; omega
      have hbs'_new : bs'.length ≤ newAligned := by rw [hbs'_len]; dsimp only [keepLen]; omega
      have hcells_bs' : ∀ (k : Nat) (hk : k < bs'.length),
          m.perm (args.a0 + BitVec.ofNat 64 k) = some Perm.rw ∧
          m.isLazyFree (args.a0 + BitVec.ofNat 64 k) = false ∧
          m.read8 (args.a0 + BitVec.ofNat 64 k) = bs'[k]'hk := by
        intro k hk
        have hk_bs : k < bs.length := by rw [hbs'_len] at hk; dsimp only [keepLen] at hk; omega
        obtain ⟨hp, hlf, hr8⟩ := hcells_bs k hk_bs
        exact ⟨hp, hlf, by dsimp only [bs']; simpa only [List.getElem_take] using hr8⟩
      let m' := m.remapRw args.a0 oldAligned newBase newAligned
      let fPost := LinuxMemFrag.fragPtsTo newBase (.own 1) (bs.take newAligned) ⊙
        LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 keepLen) (newAligned - keepLen) ⊙
        LinuxMemFrag.fragAnonRange newBase newAligned ⊙
        (if withVma then LinuxMemFrag.fragVmaTokenAt g newBase newAligned ⊙ LinuxMemFrag.fragVaSlotsAt g kOut else {}) ⊙
        LinuxMemFrag.fragPhysMem physRefund
      refine ⟨SyscallResult.retVal m'
          (((os.setPhysMemAvail (os.physMemAvail + oldAligned - newAligned)).setVmAccounting
            newTotal newData).remapStackRange args.a0 oldAligned newBase newAligned (os.isStackByte args.a0)) newBase,
        hPb, LinuxMem.remapRw_keepsFrozen m args.a0 oldAligned newBase newAligned,
        Or.inr (Or.inr ⟨rfl, rfl, rfl,
          LinuxMem.remapRw_userVaMapped (by omega) hva hlim_new, hsig,
          fPost, fun frame hfr => ?_, Or.inl ⟨hmin, hpg_new, hlim_new, rfl⟩⟩)⟩
      have hrel_u := mremap_combine_uninit hold64 hbs_le (by
        rwa [show LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
            LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
            (LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙
              (if withVma then LinuxMemFrag.fragVmaTokenAt g args.a0 oldAligned else {}) ⊙
              LinuxMemFrag.fragVaSlotsAt g kIn ⊙
              (LinuxMemFrag.fragPhysMem physNeed ⊙ frame)) = fPre ⊙ frame by
          dsimp only [fPre]; ac_rfl])
      have hmem' : LinuxMemRel env.cfg m' os
          (LinuxMemFrag.fragPtsTo newBase (.own 1) bs' ⊙
            LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs'.length) (newAligned - bs'.length) ⊙
            LinuxMemFrag.fragAnonRange newBase newAligned ⊙
            (if withVma then LinuxMemFrag.fragVmaTokenAt g newBase newAligned ⊙ LinuxMemFrag.fragVaSlotsAt g kOut else {}) ⊙
            (LinuxMemFrag.fragPhysMem physNeed ⊙ frame)) := by
        cases withVma with
        | false =>
          obtain ⟨hnew_std, rfl, rfl⟩ := hno_vma_std rfl
          simp only [Bool.false_eq_true, ↓reduceIte, LinuxMemFrag.empty_op] at hrel_u ⊢
          exact linuxMemRel_remapRw_at g hnew_std hold64 hnew_nowrap hbs'_old hbs'_new
            hcells_bs' hall_anon_pt hcanMap_u (by
              rwa [show LinuxMemFrag.fragPtsToUninit args.a0 oldAligned ⊙
                  LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙
                  LinuxMemFrag.fragVaSlotsAt g 2 ⊙ (LinuxMemFrag.fragPhysMem physNeed ⊙ frame) =
                LinuxMemFrag.fragPtsToUninit args.a0 oldAligned ⊙
                  (LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙
                    LinuxMemFrag.fragVaSlotsAt g 2 ⊙
                    (LinuxMemFrag.fragPhysMem physNeed ⊙ frame)) by ac_rfl])
        | true =>
          have hbal := hvma_bal rfl
          simp only [↓reduceIte] at hrel_u ⊢
          have hm := linuxMemRel_remapRw_vma_large_at g hold_al_pos hnew_al_pos hnew hold64
            hnew_nowrap hbs'_old hbs'_new hbal hcells_bs' hall_anon_pt hcanMap_u (by
              rwa [show LinuxMemFrag.fragPtsToUninit args.a0 oldAligned ⊙
                  LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙
                  LinuxMemFrag.fragVmaTokenAt g args.a0 oldAligned ⊙
                  LinuxMemFrag.fragVaSlotsAt g kIn ⊙ (LinuxMemFrag.fragPhysMem physNeed ⊙ frame) =
                LinuxMemFrag.fragPtsToUninit args.a0 oldAligned ⊙
                  (LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙
                    LinuxMemFrag.fragVmaTokenAt g args.a0 oldAligned ⊙
                    LinuxMemFrag.fragVaSlotsAt g kIn ⊙
                    (LinuxMemFrag.fragPhysMem physNeed ⊙ frame)) by ac_rfl])
          rwa [show LinuxMemFrag.fragPtsTo newBase (.own 1) bs' ⊙
              LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs'.length) (newAligned - bs'.length) ⊙
              LinuxMemFrag.fragAnonRange newBase newAligned ⊙
              (LinuxMemFrag.fragVmaTokenAt g newBase newAligned ⊙ LinuxMemFrag.fragVaSlotsAt g kOut) ⊙
              (LinuxMemFrag.fragPhysMem physNeed ⊙ frame) =
            LinuxMemFrag.fragPtsTo newBase (.own 1) bs' ⊙
              LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs'.length) (newAligned - bs'.length) ⊙
              LinuxMemFrag.fragAnonRange newBase newAligned ⊙
              LinuxMemFrag.fragVmaTokenAt g newBase newAligned ⊙
              LinuxMemFrag.fragVaSlotsAt g kOut ⊙
              (LinuxMemFrag.fragPhysMem physNeed ⊙ frame) by ac_rfl]
      have hphys_upd := linuxMemRel_upd_physBudget (cfg := env.cfg) (m := m') (os := os)
        (n := physNeed) (n' := physRefund)
        (newAvail := os.physMemAvail + oldAligned - newAligned)
        (by dsimp only [physNeed, physRefund]; omega) (by
          rwa [show LinuxMemFrag.fragPhysMem physNeed ⊙
              (LinuxMemFrag.fragPtsTo newBase (.own 1) bs' ⊙
                LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs'.length) (newAligned - bs'.length) ⊙
                LinuxMemFrag.fragAnonRange newBase newAligned ⊙
                (if withVma then LinuxMemFrag.fragVmaTokenAt g newBase newAligned ⊙ LinuxMemFrag.fragVaSlotsAt g kOut else {}) ⊙
                frame) =
            LinuxMemFrag.fragPtsTo newBase (.own 1) bs' ⊙
              LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs'.length) (newAligned - bs'.length) ⊙
              LinuxMemFrag.fragAnonRange newBase newAligned ⊙
              (if withVma then LinuxMemFrag.fragVmaTokenAt g newBase newAligned ⊙ LinuxMemFrag.fragVaSlotsAt g kOut else {}) ⊙
              (LinuxMemFrag.fragPhysMem physNeed ⊙ frame) by ac_rfl])
      rwa [show fPost ⊙ frame = LinuxMemFrag.fragPhysMem physRefund ⊙
          (LinuxMemFrag.fragPtsTo newBase (.own 1) bs' ⊙
            LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs'.length) (newAligned - bs'.length) ⊙
            LinuxMemFrag.fragAnonRange newBase newAligned ⊙
            (if withVma then LinuxMemFrag.fragVmaTokenAt g newBase newAligned ⊙ LinuxMemFrag.fragVaSlotsAt g kOut else {}) ⊙
            frame) by dsimp only [fPost, bs']; rw [hbs'_len]; ac_rfl]
    · exact absurd hex_u hno

/-- Unified `MREMAP_MAYMOVE` step parameterized by `withVma : Bool`, supporting both growing
    (`oldAligned ≤ newAligned`, charging `newAligned - oldAligned`) and shrinking
    (`newAligned ≤ oldAligned`, refunding `oldAligned - newAligned`), with `newAligned ≤ g.maxVmaBytes`. -/
theorem linuxStep_mremap_maymove_gen (env : LinuxSyscallEnv) (g : VaGranularity) (withVma : Bool)
    {args : SyscallArgs} {bs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hflags : args.a3 = MREMAP_MAYMOVE)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < args.a1.toNat)
    (hnew_pos : 0 < args.a2.toNat)
    (hnew : pageAlignUp args.a2.toNat ≤ g.maxVmaBytes)
    (hold_lim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hbs_le : bs.length ≤ pageAlignUp args.a1.toNat) :
    let oldAligned := pageAlignUp args.a1.toNat
    let newAligned := pageAlignUp args.a2.toNat
    let keepLen := min bs.length newAligned
    let physNeed := newAligned - oldAligned
    let physRefund := oldAligned - newAligned
    let fPre :=
      LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
      LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
      LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙
      (if withVma then LinuxMemFrag.fragVmaTokenAt g args.a0 oldAligned else {}) ⊙
      LinuxMemFrag.fragVaSlotsAt g 2 ⊙
      LinuxMemFrag.fragPhysMem physNeed
    LinuxSyscallStep env AsmCore.execMremapRel args fPre onExit onOom
      (fun ret fPost =>
        (MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
          ret.toNat + newAligned ≤ env.cfg.vaLimit ∧
          fPost = LinuxMemFrag.fragPtsTo ret (.own 1) (bs.take newAligned) ⊙
            LinuxMemFrag.fragPtsToUninit (ret + BitVec.ofNat 64 keepLen) (newAligned - keepLen) ⊙
            LinuxMemFrag.fragAnonRange ret newAligned ⊙
            (if withVma then LinuxMemFrag.fragVmaTokenAt g ret newAligned ⊙ LinuxMemFrag.fragVaSlotsAt g 2 else {}) ⊙
            LinuxMemFrag.fragPhysMem physRefund) ∨
        ((ret = -ENOMEM ∨ ret = EFAULT_RET) ∧ fPost = fPre)) := by
  have hnew_cost : vmaTokenSlotCost g (pageAlignUp args.a2.toNat) = 2 := by
    rw [← vaObsSlotCost_eq_vmaTokenSlotCost g (Nat.le_trans hnew g.maxVmaBytes_le_maxLargeVmaBytes)]
    exact vaObsSlotCost_eq_two_of_le g hnew
  have hold_ge2 := vmaTokenSlotCost_ge_two g (pageAlignUp args.a1.toNat)
  have hm := linuxStep_mremap_maymove_master env g withVma 2 (if withVma then 2 else 0)
    (onExit := onExit) (onOom := onOom) hflags hpg hold_pos hnew_pos
    (Nat.le_trans hnew g.maxVmaBytes_le_maxLargeVmaBytes) hold_lim hbs_le
    (fun _ hvas => vaSlotsRelCore_validMmapAddr_exists_at env.cfg g (by decide) hvas
      (pageAlignUp_pos hnew_pos) hnew (pageAlignUp_mod args.a2.toNat))
    (fun h => ⟨hnew, rfl, by simp [h]⟩)
    (fun h => by simp [h, hnew_cost]; omega)
  cases withVma <;> simpa only [Bool.false_eq_true, ↓reduceIte] using hm

/-- `MREMAP_MAYMOVE` without a redeemable VMA token (`fragVaSlotsAt g 2` consumed on success;
    supports both growing and shrinking with `newAligned ≤ g.maxVmaBytes`). -/
theorem linuxStep_mremap_maymove_at (env : LinuxSyscallEnv) (g : VaGranularity)
    {args : SyscallArgs} {bs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hflags : args.a3 = MREMAP_MAYMOVE)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < args.a1.toNat)
    (hnew_pos : 0 < args.a2.toNat)
    (hnew : pageAlignUp args.a2.toNat ≤ g.maxVmaBytes)
    (hold_lim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hbs_le : bs.length ≤ pageAlignUp args.a1.toNat) :
    let oldAligned := pageAlignUp args.a1.toNat
    let newAligned := pageAlignUp args.a2.toNat
    let keepLen := min bs.length newAligned
    let physNeed := newAligned - oldAligned
    let physRefund := oldAligned - newAligned
    let fPre :=
      LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
      LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
      LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙
      LinuxMemFrag.fragVaSlotsAt g 2 ⊙
      LinuxMemFrag.fragPhysMem physNeed
    LinuxSyscallStep env AsmCore.execMremapRel args fPre onExit onOom
      (fun ret fPost =>
        (MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
          ret.toNat + newAligned ≤ env.cfg.vaLimit ∧
          fPost = LinuxMemFrag.fragPtsTo ret (.own 1) (bs.take newAligned) ⊙
            LinuxMemFrag.fragPtsToUninit (ret + BitVec.ofNat 64 keepLen) (newAligned - keepLen) ⊙
            LinuxMemFrag.fragAnonRange ret newAligned ⊙
            LinuxMemFrag.fragPhysMem physRefund) ∨
        ((ret = -ENOMEM ∨ ret = EFAULT_RET) ∧ fPost = fPre)) := by
  simpa only [Bool.false_eq_true, ↓reduceIte, LinuxMemFrag.empty_op] using
    linuxStep_mremap_maymove_gen env g false (onExit := onExit) (onOom := onOom)
      hflags hpg hold_pos hnew_pos hnew hold_lim hbs_le

/-- `MREMAP_MAYMOVE` with a redeemable `vmaTokenAt g` (`0` net `vaSlots` consumed; supports both
    growing and shrinking with `newAligned ≤ g.maxVmaBytes`). -/
theorem linuxStep_mremap_maymove_vma_at (env : LinuxSyscallEnv) (g : VaGranularity)
    {args : SyscallArgs} {bs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hflags : args.a3 = MREMAP_MAYMOVE)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < args.a1.toNat)
    (hnew_pos : 0 < args.a2.toNat)
    (hnew : pageAlignUp args.a2.toNat ≤ g.maxVmaBytes)
    (hold_lim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hbs_le : bs.length ≤ pageAlignUp args.a1.toNat) :
    let oldAligned := pageAlignUp args.a1.toNat
    let newAligned := pageAlignUp args.a2.toNat
    let keepLen := min bs.length newAligned
    let physNeed := newAligned - oldAligned
    let physRefund := oldAligned - newAligned
    let fPre :=
      LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
      LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
      LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙
      LinuxMemFrag.fragVmaTokenAt g args.a0 oldAligned ⊙
      LinuxMemFrag.fragVaSlotsAt g 2 ⊙
      LinuxMemFrag.fragPhysMem physNeed
    LinuxSyscallStep env AsmCore.execMremapRel args fPre onExit onOom
      (fun ret fPost =>
        (MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
          ret.toNat + newAligned ≤ env.cfg.vaLimit ∧
          fPost = LinuxMemFrag.fragPtsTo ret (.own 1) (bs.take newAligned) ⊙
            LinuxMemFrag.fragPtsToUninit (ret + BitVec.ofNat 64 keepLen) (newAligned - keepLen) ⊙
            LinuxMemFrag.fragAnonRange ret newAligned ⊙
            LinuxMemFrag.fragVmaTokenAt g ret newAligned ⊙
            LinuxMemFrag.fragVaSlotsAt g 2 ⊙
            LinuxMemFrag.fragPhysMem physRefund) ∨
        ((ret = -ENOMEM ∨ ret = EFAULT_RET) ∧ fPost = fPre)) := by
  have hm := linuxStep_mremap_maymove_gen env g true (onExit := onExit) (onOom := onOom)
    hflags hpg hold_pos hnew_pos hnew hold_lim hbs_le
  refine LinuxSyscallStep.mono hm (fun _ h => h) (fun _ _ h => h) ?_
  intro ret fPost h
  rcases h with ⟨hmin, hpg_r, hlim_r, hf⟩ | href
  · refine Or.inl ⟨hmin, hpg_r, hlim_r, ?_⟩
    rw [hf]; simp only [↓reduceIte]; ac_rfl
  · exact Or.inr href

/-- Large multi-slot `vmaToken`-accounting `MREMAP_MAYMOVE` up to `g.maxLargeVmaBytes`:
    consumes `delta := vmaTokenSlotCost g newAligned - vmaTokenSlotCost g oldAligned` slots out of
    `k + delta`, leaving `fragVaSlotsAt g k` on success and preserving all input resources on refusal. -/
theorem linuxStep_mremap_maymove_vma_large_at (env : LinuxSyscallEnv) (g : VaGranularity)
    (hmib : g = .mib64 → 2 ^ 48 ≤ env.cfg.vaLimit ∧ env.cfg.initSupply .mib64 ≤ 4190000)
    {args : SyscallArgs} {bs : List (BitVec 8)} {k : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hflags : args.a3 = MREMAP_MAYMOVE)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < args.a1.toNat)
    (hnew_pos : 0 < args.a2.toNat)
    (hgrow : pageAlignUp args.a1.toNat ≤ pageAlignUp args.a2.toNat)
    (hnew : pageAlignUp args.a2.toNat ≤ g.maxLargeVmaBytes)
    (hk_pos : 0 < k + (vmaTokenSlotCost g (pageAlignUp args.a2.toNat) -
      vmaTokenSlotCost g (pageAlignUp args.a1.toNat)))
    (hk_res : g.largeMmapReserve (pageAlignUp args.a2.toNat) ≤
      k + (vmaTokenSlotCost g (pageAlignUp args.a2.toNat) -
        vmaTokenSlotCost g (pageAlignUp args.a1.toNat)))
    (hold_lim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hbs_le : bs.length ≤ pageAlignUp args.a1.toNat) :
    let oldAligned := pageAlignUp args.a1.toNat
    let newAligned := pageAlignUp args.a2.toNat
    let delta := vmaTokenSlotCost g newAligned - vmaTokenSlotCost g oldAligned
    let fPre :=
      LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
      LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
      LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙
      LinuxMemFrag.fragVmaTokenAt g args.a0 oldAligned ⊙
      LinuxMemFrag.fragPhysMem (newAligned - oldAligned) ⊙
      LinuxMemFrag.fragVaSlotsAt g (k + delta)
    LinuxSyscallStep env AsmCore.execMremapRel args fPre onExit onOom
      (fun ret fPost =>
        (MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
          ret.toNat + newAligned ≤ env.cfg.vaLimit ∧
          fPost = LinuxMemFrag.fragPtsTo ret (.own 1) bs ⊙
            LinuxMemFrag.fragPtsToUninit (ret + BitVec.ofNat 64 bs.length) (newAligned - bs.length) ⊙
            LinuxMemFrag.fragAnonRange ret newAligned ⊙
            LinuxMemFrag.fragVmaTokenAt g ret newAligned ⊙
            LinuxMemFrag.fragVaSlotsAt g k) ∨
        ((ret = -ENOMEM ∨ ret = EFAULT_RET) ∧ fPost = fPre)) := by
  intro oldAligned newAligned delta fPre
  have hmono_cost : vmaTokenSlotCost g oldAligned ≤ vmaTokenSlotCost g newAligned :=
    vmaTokenSlotCost_mono g hgrow
  have hm := linuxStep_mremap_maymove_master env g true (k + delta) k
    (onExit := onExit) (onOom := onOom) hflags hpg hold_pos hnew_pos hnew hold_lim hbs_le
    (fun _ hvas => vaSlotsRelCore_validMmapAddr_exists_large_at env.cfg g hmib hk_pos hk_res hvas
      (pageAlignUp_pos hnew_pos) hnew (pageAlignUp_mod args.a2.toNat))
    (fun h => by cases h)
    (fun _ => by dsimp only [delta, oldAligned, newAligned] at hmono_cost ⊢; omega)
  have hfPre_eq :
      LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
      LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
      LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙
      (if true then LinuxMemFrag.fragVmaTokenAt g args.a0 oldAligned else {}) ⊙
      LinuxMemFrag.fragVaSlotsAt g (k + delta) ⊙
      LinuxMemFrag.fragPhysMem (newAligned - oldAligned) = fPre := by
    dsimp only [fPre]; simp only [↓reduceIte]; ac_rfl
  dsimp only at hm
  rw [hfPre_eq] at hm
  refine LinuxSyscallStep.mono hm (fun _ h => h) (fun _ _ h => h) ?_
  intro ret fPost h
  rcases h with ⟨hmin, hpg_r, hlim_r, hf⟩ | href
  · refine Or.inl ⟨hmin, hpg_r, hlim_r, ?_⟩
    have htake : bs.take newAligned = bs := List.take_of_length_le (by omega)
    have hmin_eq : min bs.length newAligned = bs.length := Nat.min_eq_left (by omega)
    have href_zero : oldAligned - newAligned = 0 := Nat.sub_eq_zero_of_le hgrow
    rw [hf, htake, hmin_eq, href_zero, LinuxMemFrag.fragPhysMem_zero]
    simp only [↓reduceIte, LinuxMemFrag.op_empty]
    ac_rfl
  · exact Or.inr href

/-- `vmaToken`-accounting `MREMAP_MAYMOVE` shrink specialization (`newAligned ≤ oldAligned`):
    takes zero `fragPhysMem` on input, truncates `bs` to `bs.take newAligned`, refunds
    `fragPhysMem (oldAligned - newAligned)`, and returns `fragVaSlotsAt g 2` on success while
    preserving all input resources on refusal. -/
theorem linuxStep_mremap_maymove_shrink_vma_at (env : LinuxSyscallEnv) (g : VaGranularity)
    {args : SyscallArgs} {bs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hflags : args.a3 = MREMAP_MAYMOVE)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < args.a1.toNat)
    (hnew_pos : 0 < args.a2.toNat)
    (hshrink : pageAlignUp args.a2.toNat ≤ pageAlignUp args.a1.toNat)
    (hnew : pageAlignUp args.a2.toNat ≤ g.maxVmaBytes)
    (hold_lim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hbs_le : bs.length ≤ pageAlignUp args.a1.toNat) :
    let oldAligned := pageAlignUp args.a1.toNat
    let newAligned := pageAlignUp args.a2.toNat
    let fPre :=
      LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
      LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
      LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙
      LinuxMemFrag.fragVmaTokenAt g args.a0 oldAligned ⊙
      LinuxMemFrag.fragVaSlotsAt g 2
    LinuxSyscallStep env AsmCore.execMremapRel args fPre onExit onOom
      (fun ret fPost =>
        (MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
          ret.toNat + newAligned ≤ env.cfg.vaLimit ∧
          fPost = LinuxMemFrag.fragPtsTo ret (.own 1) (bs.take newAligned) ⊙
            LinuxMemFrag.fragPtsToUninit (ret + BitVec.ofNat 64 (bs.take newAligned).length)
              (newAligned - (bs.take newAligned).length) ⊙
            LinuxMemFrag.fragAnonRange ret newAligned ⊙
            LinuxMemFrag.fragVmaTokenAt g ret newAligned ⊙
            LinuxMemFrag.fragPhysMem (oldAligned - newAligned) ⊙
            LinuxMemFrag.fragVaSlotsAt g 2) ∨
        ((ret = -ENOMEM ∨ ret = EFAULT_RET) ∧ fPost = fPre)) := by
  intro oldAligned newAligned fPre
  have hm := linuxStep_mremap_maymove_vma_at env g (onExit := onExit) (onOom := onOom)
    hflags hpg hold_pos hnew_pos hnew hold_lim hbs_le
  have hneed0 : newAligned - oldAligned = 0 := Nat.sub_eq_zero_of_le hshrink
  have hfPre_eq :
      LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
      LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
      LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙
      LinuxMemFrag.fragVmaTokenAt g args.a0 oldAligned ⊙
      LinuxMemFrag.fragVaSlotsAt g 2 ⊙
      LinuxMemFrag.fragPhysMem (newAligned - oldAligned) = fPre := by
    dsimp only [fPre]; rw [hneed0, LinuxMemFrag.fragPhysMem_zero, LinuxMemFrag.op_empty]
  dsimp only at hm
  rw [hfPre_eq] at hm
  refine LinuxSyscallStep.mono hm (fun _ h => h) (fun _ _ h => h) ?_
  intro ret fPost h
  rcases h with ⟨hmin, hpg_r, hlim_r, hf⟩ | href
  · refine Or.inl ⟨hmin, hpg_r, hlim_r, ?_⟩
    have htake_len : min bs.length newAligned = (bs.take newAligned).length := by
      simp only [List.length_take]; omega
    rw [hf, htake_len]; ac_rfl
  · exact Or.inr href

/-- In-place `mremap` shrink (`flags = 0`, `newAligned ≤ oldAligned`): truncates `bs` to
    `bs.take newAligned` at `args.a0` and refunds `fragPhysMem (oldAligned - newAligned)` with
    zero `fragVaSlotsAt` or `fragVmaTokenAt` required, or returns `-ENOMEM` / `EFAULT_RET` leaving
    all input resources intact. -/
theorem linuxStep_mremap_shrink_zero (env : LinuxSyscallEnv)
    {args : SyscallArgs} {bs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hflags : args.a3 = 0#64)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < args.a1.toNat)
    (hnew_pos : 0 < args.a2.toNat)
    (hshrink : pageAlignUp args.a2.toNat ≤ pageAlignUp args.a1.toNat)
    (hold_lim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hbs_le : bs.length ≤ pageAlignUp args.a1.toNat) :
    let oldAligned := pageAlignUp args.a1.toNat
    let newAligned := pageAlignUp args.a2.toNat
    let fPre :=
      LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
      LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
      LinuxMemFrag.fragAnonRange args.a0 oldAligned
    LinuxSyscallStep env AsmCore.execMremapRel args fPre onExit onOom
      (fun ret fPost =>
        (ret = args.a0 ∧
          fPost = LinuxMemFrag.fragPtsTo args.a0 (.own 1) (bs.take newAligned) ⊙
            LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 (bs.take newAligned).length)
              (newAligned - (bs.take newAligned).length) ⊙
            LinuxMemFrag.fragAnonRange args.a0 newAligned ⊙
            LinuxMemFrag.fragPhysMem (oldAligned - newAligned)) ∨
        ((ret = -ENOMEM ∨ ret = EFAULT_RET) ∧ fPost = fPre)) := by
  intro oldAligned newAligned fPre m os hva hsig hrel
  have hlim48 := env.cfg.vaLimit_le
  have hold_al_pos : 0 < oldAligned := pageAlignUp_pos hold_pos
  have hold64 : oldAligned ≤ 2 ^ 64 := by omega
  obtain ⟨hcells_bs, hall_nf, hcanMap_f, hall_rw, hall_anon_pt, hall_anon⟩ :=
    mremap_extract_old hold_al_pos hold64 hbs_le (by
      rwa [show LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
          LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
          LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙ {} = fPre by
        dsimp only [fPre]; rw [LinuxMemFrag.op_empty]])
  have hiff := fun P => execMremapRel_shrink_zero_iff env (m := m) (os := os) (P := P)
    hflags hpg hold_pos hnew_pos hshrink hold_lim hall_nf hcanMap_f hall_rw hall_anon
  constructor
  · exact ⟨SyscallResult.retVal m os (-ENOMEM), fun P hP => (hiff P).mpr (Or.inl hP)⟩
  · intro P hP
    rcases (hiff P).mp hP with hEnomem | hEfault | hShrink
    · exact ⟨SyscallResult.retVal m os (-ENOMEM), hEnomem,
        mkRefusalOutcome hva hsig (Or.inr ⟨Or.inl rfl, rfl⟩)⟩
    · exact ⟨SyscallResult.retVal m os EFAULT_RET, hEfault,
        mkRefusalOutcome hva hsig (Or.inr ⟨Or.inr rfl, rfl⟩)⟩
    · let bs' := bs.take newAligned
      have hbs'_new : bs'.length ≤ newAligned := by
        dsimp only [bs']; simp only [List.length_take]; omega
      have hcells_bs' : ∀ (k : Nat) (hk : k < bs'.length),
          m.perm (args.a0 + BitVec.ofNat 64 k) = some Perm.rw ∧
          m.isLazyFree (args.a0 + BitVec.ofNat 64 k) = false ∧
          m.read8 (args.a0 + BitVec.ofNat 64 k) = bs'[k]'hk := by
        intro k hk
        have hk_bs : k < bs.length := by
          dsimp only [bs'] at hk; simp only [List.length_take] at hk; omega
        obtain ⟨hp, hlf, hr8⟩ := hcells_bs k hk_bs
        exact ⟨hp, hlf, by dsimp only [bs']; simpa only [List.getElem_take] using hr8⟩
      let m' := m.remapRw args.a0 oldAligned args.a0 newAligned
      let fPost := LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs' ⊙
        LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs'.length) (newAligned - bs'.length) ⊙
        LinuxMemFrag.fragAnonRange args.a0 newAligned ⊙
        LinuxMemFrag.fragPhysMem (oldAligned - newAligned)
      refine ⟨SyscallResult.retVal m'
          (((os.setPhysMemAvail (os.physMemAvail + oldAligned - newAligned)).setVmAccounting
            (os.totalVm - (oldAligned - newAligned))
            (os.dataVm - m.countDataRw os.isStackByte (args.a0 + BitVec.ofNat 64 newAligned) (oldAligned - newAligned))).clearStackRange
            (args.a0 + BitVec.ofNat 64 newAligned) (oldAligned - newAligned)) args.a0,
        hShrink, LinuxMem.remapRw_keepsFrozen m args.a0 oldAligned args.a0 newAligned,
        Or.inr (Or.inr ⟨rfl, rfl, rfl,
          LinuxMem.remapRw_userVaMapped (by omega) hva (by omega), hsig,
          fPost, fun frame hfr => ?_, Or.inl ⟨rfl, rfl⟩⟩)⟩
      have hrel_u := mremap_combine_uninit hold64 hbs_le (by
        rwa [show LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
            LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
            (LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙ frame) = fPre ⊙ frame by
          dsimp only [fPre]; ac_rfl])
      have hr1 := linuxMemRel_remapRw_inplace_shrink hshrink hold64 hbs'_new hcells_bs' hall_anon_pt (by
        rwa [show LinuxMemFrag.fragPtsToUninit args.a0 oldAligned ⊙
            LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙ frame =
          LinuxMemFrag.fragPtsToUninit args.a0 oldAligned ⊙
            (LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙ frame) by ac_rfl])
      have hr2 := linuxMemRel_add_physBudget (n := oldAligned - newAligned) hr1
      have hphys_eq : os.physMemAvail + oldAligned - newAligned =
          os.physMemAvail + (oldAligned - newAligned) := by omega
      rw [hphys_eq]
      rwa [show fPost ⊙ frame = LinuxMemFrag.fragPhysMem (oldAligned - newAligned) ⊙
          (LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs' ⊙
            LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs'.length) (newAligned - bs'.length) ⊙
            LinuxMemFrag.fragAnonRange args.a0 newAligned ⊙ frame) by dsimp only [fPost]; ac_rfl]

/-! ## 5. OOM-Mode-Parameterized `LinuxSyscallStepOom` Rules (`mremap`) -/

private theorem vaAccount_empty_op_remap (x : VaAccount) : ({} : VaAccount) ⊙ x = x :=
  Iris.UORA.unit_left_id

private theorem vaAccount_op_empty_remap (x : VaAccount) : x ⊙ ({} : VaAccount) = x :=
  Iris.ORA.comm.trans Iris.UORA.unit_left_id

private theorem vaPool_not_empty_remap {n : Nat} (hn : 0 < n) : ¬ VaPool.Empty { val := n } := by
  intro h; have h0 := h.1; dsimp only at h0; omega

private theorem mkRefusalOutcomeOom {env : LinuxSyscallEnv} {allowOom : Bool}
    {m : Memory} {os : LinuxOsState} {fPre : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {post : BitVec 64 → LinuxMemFrag → Prop} {ret : BitVec 64}
    (hva : UserVaMappedCore env.cfg.vaLimit m) (hsig : SigStateInvCore os)
    (hpost : post ret fPre) :
    LinuxSyscallOutcomeOkOom env allowOom m os fPre onExit onOom post (SyscallResult.retVal m os ret) :=
  ⟨keepsFrozen_refl m, Or.inr (Or.inr ⟨rfl, rfl, rfl, hva, hsig, fPre, fun _ h => h, hpost⟩)⟩

/-- `AsmCore.execMremapRel` is monotonic under increasing `os.physMemAvail`. -/
theorem physOomMono_execMremapRel (abi : SyscallAbi) (args : SyscallArgs) :
    PhysOomMono abi AsmCore.execMremapRel args := by
  intro m os big hle
  unfold AsmCore.execMremapRel
  have hras : ∀ n, (os.setPhysMemAvail big).rlimitAsExceeded n = os.rlimitAsExceeded n := fun _ => rfl
  have hrda : ∀ n, (os.setPhysMemAvail big).rlimitDataExceeded n = os.rlimitDataExceeded n := fun _ => rfl
  have hist : (os.setPhysMemAvail big).isStackByte = os.isStackByte := rfl
  have hpa : (os.setPhysMemAvail big).physMemAvail = big := rfl
  by_cases h1 : (args.a3 != 0#64 && args.a3 != MREMAP_MAYMOVE) = true
  · simp only [h1, ↓reduceIte]
    exact ⟨⟨_, fun _ h => h⟩, fun _ hP => Or.inr ⟨_, hP, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : ((abi.untagAddr args.a0).toNat % PAGE_SIZE != 0 || args.a2.toNat == 0 ||
        !decide (args.a2.toNat ≤ abi.userVaLimit.toNat)) = true
    · simp only [h2, ↓reduceIte]
      exact ⟨⟨_, fun _ h => h⟩, fun _ hP => Or.inr ⟨_, hP, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (args.a1.toNat == 0 || !decide (args.a1.toNat ≤ 2 ^ 64 - PAGE_SIZE)) = true
      · simp only [h3, ↓reduceIte]
        exact ⟨⟨_, fun _ h => h⟩, fun _ hP => Or.inr ⟨_, hP, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨SyscallResult.retVal m os (-ENOMEM), fun _ hP => Or.inl hP⟩, fun P hP => ?_⟩
        rcases hP with hEnomem | hRest
        · exact Or.inr (Or.inl ⟨_, hEnomem, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
        · let oldAddr := abi.untagAddr args.a0
          let oldAligned := pageAlignUp args.a1.toNat
          let newAligned := pageAlignUp args.a2.toNat
          by_cases h4 : (!decide (oldAddr.toNat + oldAligned ≤ abi.userVaLimit.toNat)) = true
          · simp only [oldAddr, oldAligned, h4, ↓reduceIte] at hRest ⊢
            split at hRest
            · next hc => simp only [hc, ↓reduceIte]; exact Or.inr (Or.inr ⟨_, hRest, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
            · next hc =>
              simp only [hc]
              split at hRest
              · next hc2 => simp only [hc2, ↓reduceIte]; exact Or.inr (Or.inr ⟨_, hRest, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
              · next hc2 =>
                simp only [hc2]
                split at hRest
                · next hc3 => simp only [hc3, ↓reduceIte]; exact Or.inr (Or.inr ⟨_, hRest, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
                · next hc3 => simp only [hc3]; exact Or.inr (Or.inr ⟨_, hRest, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
          · simp only [oldAddr, oldAligned, h4, Bool.false_eq_true, ↓reduceIte] at hRest ⊢
            by_cases h5 : (!m.allPerm (fun p => !p.frozen) oldAddr oldAligned) = true
            · simp only [oldAddr, oldAligned, h5, ↓reduceIte] at hRest ⊢
              exact Or.inr (Or.inr ⟨_, hRest, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
            · simp only [oldAddr, oldAligned, h5, Bool.false_eq_true, ↓reduceIte] at hRest ⊢
              by_cases h6 : m.canMap oldAddr oldAligned = true
              · simp only [oldAddr, oldAligned, h6, ↓reduceIte] at hRest ⊢
                exact Or.inr (Or.inr ⟨_, hRest, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
              · simp only [oldAddr, oldAligned, h6, Bool.false_eq_true, ↓reduceIte] at hRest ⊢
                by_cases h7 : (!m.allPerm (· == some Perm.rw) oldAddr oldAligned) = true
                · simp only [oldAddr, oldAligned, h7, ↓reduceIte] at hRest ⊢
                  exact Or.inr (Or.inr ⟨_, hRest, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
                · simp only [oldAddr, oldAligned, h7, Bool.false_eq_true, ↓reduceIte] at hRest ⊢
                  by_cases h8 : (!m.allAnon oldAddr oldAligned) = true
                  · simp only [oldAddr, oldAligned, h8, ↓reduceIte] at hRest ⊢
                    exact Or.inr (Or.inr ⟨_, hRest, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
                  · simp only [oldAddr, oldAligned, h8, Bool.false_eq_true, ↓reduceIte] at hRest ⊢
                    rcases hRest with hEfault | hBody
                    · exact Or.inr (Or.inr (Or.inl ⟨_, hEfault, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
                    · by_cases hfl0 : (args.a3 == 0#64) = true
                      · simp only [hfl0, ↓reduceIte] at hBody ⊢
                        by_cases hsh : decide (newAligned ≤ oldAligned) = true
                        · simp only [oldAligned, newAligned, hsh, ↓reduceIte] at hBody ⊢
                          exact Or.inr (Or.inr (Or.inr ⟨_, hBody, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
                        · simp only [oldAligned, newAligned, hsh, Bool.false_eq_true, ↓reduceIte] at hBody ⊢
                          by_cases hgrow_va : (!decide (oldAddr.toNat + newAligned ≤ abi.userVaLimit.toNat) ||
                              !m.canMap (oldAddr + BitVec.ofNat 64 oldAligned) (newAligned - oldAligned)) = true
                          · simp only [oldAddr, oldAligned, newAligned, hgrow_va, ↓reduceIte] at hBody ⊢
                            exact Or.inr (Or.inr (Or.inr ⟨_, hBody, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
                          · simp only [oldAddr, oldAligned, newAligned, hgrow_va, Bool.false_eq_true, ↓reduceIte] at hBody ⊢
                            by_cases hrl : (os.rlimitAsExceeded (newAligned - oldAligned) ||
                                (!os.isStackByte oldAddr && os.rlimitDataExceeded (newAligned - oldAligned))) = true
                            · simp only [oldAddr, oldAligned, newAligned, hist, hras, hrda, hrl, ↓reduceIte] at hBody ⊢
                              exact Or.inr (Or.inr (Or.inr ⟨_, hBody, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
                            · simp only [oldAddr, oldAligned, newAligned, hist, hras, hrda, hrl, Bool.false_eq_true, ↓reduceIte] at hBody ⊢
                              by_cases hphys : newAligned ≤ os.physMemAvail + oldAligned
                              · have hphys_big : newAligned ≤ big + oldAligned := by omega
                                simp only [oldAligned, newAligned, hpa, decide_eq_true hphys, decide_eq_true hphys_big,
                                  Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hBody ⊢
                                exact Or.inr (Or.inr (Or.inr ⟨_, hBody, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
                              · simp only [oldAligned, newAligned, decide_eq_false hphys, Bool.not_false, ↓reduceIte] at hBody
                                exact Or.inl ⟨SyscallResult.oom m os, hBody, keepsFrozen_refl m, rfl⟩
                      · simp only [hfl0, Bool.false_eq_true, ↓reduceIte] at hBody ⊢
                        by_cases hrl : (decide (oldAligned < newAligned) &&
                            (os.rlimitAsExceeded (newAligned - oldAligned) ||
                              (!os.isStackByte oldAddr && os.rlimitDataExceeded (newAligned - oldAligned)))) = true
                        · simp only [oldAddr, oldAligned, newAligned, hist, hras, hrda, hrl, ↓reduceIte] at hBody ⊢
                          exact Or.inr (Or.inr (Or.inr ⟨_, hBody, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
                        · simp only [oldAddr, oldAligned, newAligned, hist, hras, hrda, hrl, Bool.false_eq_true, ↓reduceIte] at hBody ⊢
                          rcases hBody with ⟨newBase, hval, hPb⟩ | ⟨hno, hEnomem2⟩
                          · by_cases hphys : newAligned ≤ os.physMemAvail + oldAligned
                            · have hphys_big : newAligned ≤ big + oldAligned := by omega
                              simp only [oldAligned, newAligned, decide_eq_true hphys, Bool.not_true,
                                Bool.false_eq_true, ↓reduceIte] at hPb
                              refine Or.inr (Or.inr (Or.inr (Or.inl ⟨newBase, hval, ?_⟩)))
                              simp only [oldAligned, newAligned, hpa, decide_eq_true hphys_big,
                                Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                              exact ⟨_, hPb, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
                            · simp only [oldAligned, newAligned, decide_eq_false hphys, Bool.not_false, ↓reduceIte] at hPb
                              exact Or.inl ⟨SyscallResult.oom m os, hPb, keepsFrozen_refl m, rfl⟩
                          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hno, _, hEnomem2, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)))

/-- Master OOM-mode `MREMAP_MAYMOVE` step parameterized by `allowOom`, `g`, `withVma`, and
    input/output VA slot counts `kIn > 0` / `kOut`. -/
private theorem linuxStep_mremap_maymove_master_oom (env : LinuxSyscallEnv) {allowOom : Bool}
    (g : VaGranularity) (withVma : Bool) (kIn kOut : Nat) (hkIn : 0 < kIn)
    {args : SyscallArgs} {bs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hflags : args.a3 = MREMAP_MAYMOVE)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < args.a1.toNat)
    (hnew_pos : 0 < args.a2.toNat)
    (hnew : pageAlignUp args.a2.toNat ≤ g.maxLargeVmaBytes)
    (hold_lim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hbs_le : bs.length ≤ pageAlignUp args.a1.toNat)
    (hhex : ∀ mU : Memory,
      VaSlotsRelCore env.cfg mU (VaAccount.ofPool g { val := kIn }) →
      ∃ newBase, ValidMmapAddr env.cfg.vaLimit mU newBase (pageAlignUp args.a2.toNat))
    (hno_vma_std : withVma = false →
      pageAlignUp args.a2.toNat ≤ g.maxVmaBytes ∧ kIn = 2 ∧ kOut = 0)
    (hvma_bal : withVma = true →
      kOut + vmaTokenSlotCost g (pageAlignUp args.a2.toNat) ≤
        kIn + vmaTokenSlotCost g (pageAlignUp args.a1.toNat)) :
    let oldAligned := pageAlignUp args.a1.toNat
    let newAligned := pageAlignUp args.a2.toNat
    let keepLen := min bs.length newAligned
    let physNeed := newAligned - oldAligned
    let physRefund := oldAligned - newAligned
    let fPre :=
      LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
      LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
      LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙
      (if withVma then LinuxMemFrag.fragVmaTokenAt g args.a0 oldAligned else {}) ⊙
      LinuxMemFrag.fragVaSlotsAt g kIn ⊙
      LinuxMemFrag.fragPhysMem physNeed
    LinuxSyscallStepOom env allowOom AsmCore.execMremapRel args fPre onExit onOom
      (fun ret fPost =>
        (MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
          ret.toNat + newAligned ≤ env.cfg.vaLimit ∧
          fPost = LinuxMemFrag.fragPtsTo ret (.own 1) (bs.take newAligned) ⊙
            LinuxMemFrag.fragPtsToUninit (ret + BitVec.ofNat 64 keepLen) (newAligned - keepLen) ⊙
            LinuxMemFrag.fragAnonRange ret newAligned ⊙
            (if withVma then LinuxMemFrag.fragVmaTokenAt g ret newAligned ⊙ LinuxMemFrag.fragVaSlotsAt g kOut else {}) ⊙
            LinuxMemFrag.fragPhysMem physRefund) ∨
        ((ret = -ENOMEM ∨ ret = EFAULT_RET) ∧ fPost = fPre)) := by
  intro oldAligned newAligned keepLen physNeed physRefund fPre
  cases allowOom with
  | false =>
    exact (linuxStep_mremap_maymove_master env g withVma kIn kOut hflags hpg hold_pos hnew_pos
      hnew hold_lim hbs_le hhex hno_vma_std hvma_bal).toOomFalse
  | true =>
    by_cases hg : g = .gib64
    · subst hg
      intro m os hva hsig hrel
      have hlim48 := env.cfg.vaLimit_le
      have hlim_ge := env.cfg.vaLimit_ge_base
      have hsb_le := VaGranularity.gib64.maxLargeVmaBytes_le_2_36
      have hold_al_pos : 0 < oldAligned := pageAlignUp_pos hold_pos
      have hold64 : oldAligned ≤ 2 ^ 64 := by omega
      have hnew_lim : args.a2.toNat ≤ env.cfg.vaLimit := by
        have := le_pageAlignUp args.a2.toNat; omega
      have hpre_strip : fPre.stripOom =
          LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
          LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
          LinuxMemFrag.fragAnonRange args.a0 oldAligned := by
        dsimp only [fPre]
        rw [LinuxMemFrag.stripOom_op, LinuxMemFrag.stripOom_op, LinuxMemFrag.stripOom_op,
          LinuxMemFrag.stripOom_op, LinuxMemFrag.stripOom_op]
        have h1 : (LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs).stripOom =
            LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs := rfl
        have h2 : (LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length)
            (oldAligned - bs.length)).stripOom =
            LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) := rfl
        have h3 : (LinuxMemFrag.fragAnonRange args.a0 oldAligned).stripOom =
            LinuxMemFrag.fragAnonRange args.a0 oldAligned := rfl
        have h4 : (if withVma then LinuxMemFrag.fragVmaTokenAt .gib64 args.a0 oldAligned else {}).stripOom = {} := by
          cases withVma <;> rfl
        have h5 : (LinuxMemFrag.fragVaSlotsAt .gib64 kIn).stripOom = {} := rfl
        have h6 : (LinuxMemFrag.fragPhysMem physNeed).stripOom = {} := rfl
        rw [h1, h2, h3, h4, h5, h6, LinuxMemFrag.op_empty, LinuxMemFrag.op_empty, LinuxMemFrag.op_empty]
      have hrel_strip : LinuxMemRel env.cfg m os
          (LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
            LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
            LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙ {}) := by
        have h := linuxMemRelOom_stripOom hrel
        rw [hpre_strip] at h
        rwa [LinuxMemFrag.op_empty]
      obtain ⟨hcells_bs, hall_nf, hcanMap_f, hall_rw, hall_anon_pt, hall_anon⟩ :=
        mremap_extract_old hold_al_pos hold64 hbs_le hrel_strip
      have hiff := fun P => execMremapRel_maymove_iff env (m := m) (os := os) (P := P)
        hflags hpg hold_pos hnew_pos hnew_lim hold_lim hall_nf hcanMap_f hall_rw hall_anon hsig.2.2
      constructor
      · exact ⟨SyscallResult.retVal m os (-ENOMEM), fun P hP => (hiff P).mpr (Or.inl hP)⟩
      · intro P hP
        rcases (hiff P).mp hP with hEnomem | hEfault | ⟨newBase, ⟨_, _, hmin, hpg_new, hlim_new, hcanMap_u⟩, hPb⟩ | ⟨_, hEnomem2⟩
        · exact ⟨SyscallResult.retVal m os (-ENOMEM), hEnomem,
            mkRefusalOutcomeOom hva hsig (Or.inr ⟨Or.inl rfl, rfl⟩)⟩
        · exact ⟨SyscallResult.retVal m os EFAULT_RET, hEfault,
            mkRefusalOutcomeOom hva hsig (Or.inr ⟨Or.inr rfl, rfl⟩)⟩
        · let newTotal :=
            if decide (oldAligned ≤ newAligned) then os.totalVm + (newAligned - oldAligned)
            else os.totalVm - (oldAligned - newAligned)
          let newData :=
            if decide (oldAligned ≤ newAligned) then
              os.dataVm + (if os.isStackByte args.a0 then 0 else newAligned - oldAligned)
            else
              os.dataVm - m.countDataRw os.isStackByte (args.a0 + BitVec.ofNat 64 newAligned) (oldAligned - newAligned)
          change P (if !decide (newAligned ≤ os.physMemAvail + oldAligned) then
              SyscallResult.oom m os
            else
              SyscallResult.retVal (m.remapRw args.a0 oldAligned newBase newAligned)
                (((os.setPhysMemAvail (os.physMemAvail + oldAligned - newAligned)).setVmAccounting
                  newTotal newData).remapStackRange args.a0 oldAligned newBase newAligned (os.isStackByte args.a0)) newBase) at hPb
          by_cases hphys_ok : newAligned ≤ os.physMemAvail + oldAligned
          · simp only [decide_eq_true hphys_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPb
            have hnew64 : newAligned ≤ 2 ^ 64 := by omega
            let bs' := bs.take newAligned
            have hbs'_len : bs'.length = keepLen := by
              dsimp only [bs', keepLen]; simp only [List.length_take]; omega
            have hbs'_old : bs'.length ≤ oldAligned := by rw [hbs'_len]; dsimp only [keepLen]; omega
            have hbs'_new : bs'.length ≤ newAligned := by rw [hbs'_len]; dsimp only [keepLen]; omega
            have hcells_bs' : ∀ (k : Nat) (hk : k < bs'.length),
                m.perm (args.a0 + BitVec.ofNat 64 k) = some Perm.rw ∧
                m.isLazyFree (args.a0 + BitVec.ofNat 64 k) = false ∧
                m.read8 (args.a0 + BitVec.ofNat 64 k) = bs'[k]'hk := by
              intro k hk
              have hk_bs : k < bs.length := by rw [hbs'_len] at hk; dsimp only [keepLen] at hk; omega
              obtain ⟨hp, hlf, hr8⟩ := hcells_bs k hk_bs
              exact ⟨hp, hlf, by dsimp only [bs']; simpa only [List.getElem_take] using hr8⟩
            let m' := m.remapRw args.a0 oldAligned newBase newAligned
            let fPost := LinuxMemFrag.fragPtsTo newBase (.own 1) (bs.take newAligned) ⊙
              LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 keepLen) (newAligned - keepLen) ⊙
              LinuxMemFrag.fragAnonRange newBase newAligned ⊙
              (if withVma then LinuxMemFrag.fragVmaTokenAt .gib64 newBase newAligned ⊙ LinuxMemFrag.fragVaSlotsAt .gib64 kOut else {}) ⊙
              LinuxMemFrag.fragPhysMem physRefund
            refine ⟨SyscallResult.retVal m'
                (((os.setPhysMemAvail (os.physMemAvail + oldAligned - newAligned)).setVmAccounting
                  newTotal newData).remapStackRange args.a0 oldAligned newBase newAligned (os.isStackByte args.a0)) newBase,
              hPb, LinuxMem.remapRw_keepsFrozen m args.a0 oldAligned newBase newAligned,
              Or.inr (Or.inr ⟨rfl, rfl, rfl,
                LinuxMem.remapRw_userVaMapped (by omega) hva hlim_new, hsig,
                fPost, fun frame hfr => ?_, Or.inl ⟨hmin, hpg_new, hlim_new, rfl⟩⟩)⟩
            let pTokIn : VaPool := if withVma then
              { tokens := fun a sz => if (oldAligned != 0) && (a == args.a0 && sz == oldAligned) then 1 else 0 }
            else {}
            let p1 : VaPool := VaPool.add pTokIn { val := kIn }
            have hp1_ne : ¬ VaPool.Empty p1 := fun he => vaPool_not_empty_remap hkIn (VaPool.empty_of_add he).2
            have hpre_va : fPre.os.vaSlots = VaAccount.ofPool .gib64 p1 := by
              dsimp only [fPre, p1, pTokIn]
              change ({} : VaAccount) ⊙ (({} : VaAccount) ⊙ (({} : VaAccount) ⊙
                ((if withVma then LinuxMemFrag.fragVmaTokenAt .gib64 args.a0 oldAligned else {}).os.vaSlots ⊙
                  (VaAccount.ofPool .gib64 { val := kIn } ⊙ ({} : VaAccount))))) = _
              rw [vaAccount_empty_op_remap, vaAccount_empty_op_remap, vaAccount_empty_op_remap,
                vaAccount_op_empty_remap]
              cases withVma <;> simp [LinuxMemFrag.fragVmaTokenAt] <;> rfl
            let p2 : VaPool := if withVma then
              VaPool.add
                { tokens := fun a sz => if (newAligned != 0) && (a == newBase && sz == newAligned) then 1 else 0 }
                { val := kOut }
            else {}
            have hpost_va : fPost.os.vaSlots = VaAccount.ofPool .gib64 p2 := by
              dsimp only [fPost, p2]
              change ({} : VaAccount) ⊙ (({} : VaAccount) ⊙ (({} : VaAccount) ⊙
                ((if withVma then LinuxMemFrag.fragVmaTokenAt .gib64 newBase newAligned ⊙
                  LinuxMemFrag.fragVaSlotsAt .gib64 kOut else {}).os.vaSlots ⊙ ({} : VaAccount)))) = _
              rw [vaAccount_empty_op_remap, vaAccount_empty_op_remap, vaAccount_empty_op_remap,
                vaAccount_op_empty_remap]
              cases withVma <;> simp [LinuxMemFrag.fragVmaTokenAt, LinuxMemFrag.fragVaSlotsAt] <;> rfl
            have hpost_oom : fPost.os.oomMode = none := by
              dsimp only [fPost]; cases withVma <;> rfl
            refine linuxMemRelOom_true_of_gib64_strip_upd (p1 := p1) (p2 := p2)
              hpre_va hp1_ne hpost_va (Or.inl hpost_oom) (fun hin => ?_) hfr
            rw [hpre_strip] at hin
            have hrel_u := mremap_combine_uninit hold64 hbs_le (by
              rwa [show LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
                  LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
                  (LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙ frame.stripOom) =
                (LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
                  LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
                  LinuxMemFrag.fragAnonRange args.a0 oldAligned) ⊙ frame.stripOom by ac_rfl])
            have hmem' := linuxMemRel_remapRw_core (cfg := env.cfg) (fVaOut := {})
              hnew64 hold64 hbs'_old hbs'_new hcells_bs' hall_anon_pt hcanMap_u ⟨rfl, rfl, rfl⟩
              (by rwa [show LinuxMemFrag.fragPtsToUninit args.a0 oldAligned ⊙
                    LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙ frame.stripOom =
                  LinuxMemFrag.fragPtsToUninit args.a0 oldAligned ⊙
                    (LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙ frame.stripOom) by ac_rfl])
              (by change VaSlotsRelCore env.cfg m' (({} : VaAccount) ⊙ ({} : VaAccount))
                  rw [vaAccount_empty_op_remap]; exact vaSlotsRelCore_unit env.cfg m')
            have hpost_strip : fPost.stripOom =
                LinuxMemFrag.fragPtsTo newBase (.own 1) bs' ⊙
                LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs'.length) (newAligned - bs'.length) ⊙
                LinuxMemFrag.fragAnonRange newBase newAligned := by
              dsimp only [fPost, bs']
              rw [hbs'_len]
              rw [LinuxMemFrag.stripOom_op, LinuxMemFrag.stripOom_op, LinuxMemFrag.stripOom_op,
                LinuxMemFrag.stripOom_op]
              have h1 : (LinuxMemFrag.fragPtsTo newBase (.own 1) (bs.take newAligned)).stripOom =
                  LinuxMemFrag.fragPtsTo newBase (.own 1) (bs.take newAligned) := rfl
              have h2 : (LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 keepLen)
                  (newAligned - keepLen)).stripOom =
                  LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 keepLen) (newAligned - keepLen) := rfl
              have h3 : (LinuxMemFrag.fragAnonRange newBase newAligned).stripOom =
                  LinuxMemFrag.fragAnonRange newBase newAligned := rfl
              have h4 : (if withVma then LinuxMemFrag.fragVmaTokenAt .gib64 newBase newAligned ⊙
                  LinuxMemFrag.fragVaSlotsAt .gib64 kOut else {}).stripOom = {} := by
                cases withVma with
                | false => rfl
                | true =>
                  simp only [↓reduceIte]
                  rw [LinuxMemFrag.stripOom_op]; exact LinuxMemFrag.empty_op {}
              have h5 : (LinuxMemFrag.fragPhysMem physRefund).stripOom = {} := rfl
              rw [h1, h2, h3, h4, h5, LinuxMemFrag.op_empty, LinuxMemFrag.op_empty]
            rw [hpost_strip]
            have hmem'' : LinuxMemRel env.cfg m' os
                ((LinuxMemFrag.fragPtsTo newBase (.own 1) bs' ⊙
                  LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs'.length) (newAligned - bs'.length) ⊙
                  LinuxMemFrag.fragAnonRange newBase newAligned) ⊙ frame.stripOom) := by
              rwa [show (LinuxMemFrag.fragPtsTo newBase (.own 1) bs' ⊙
                    LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs'.length) (newAligned - bs'.length) ⊙
                    LinuxMemFrag.fragAnonRange newBase newAligned) ⊙ frame.stripOom =
                  LinuxMemFrag.fragPtsTo newBase (.own 1) bs' ⊙
                    LinuxMemFrag.fragPtsToUninit (newBase + BitVec.ofNat 64 bs'.length) (newAligned - bs'.length) ⊙
                    LinuxMemFrag.fragAnonRange newBase newAligned ⊙ {} ⊙ frame.stripOom by
                      rw [LinuxMemFrag.empty_op]; ac_rfl]
            rcases hmem'' with ⟨hd, hc, ha, hbrk', _, hfds, hfdc, hsi, hso, hse, hfs', hva',
              hsa, hsas, hsm, hsp, hoom'⟩
            exact ⟨hd, hc, ha, hbrk', Nat.zero_le _, hfds, hfdc, hsi, hso, hse, hfs', hva',
              hsa, hsas, hsm, hsp, hoom'⟩
          · simp only [decide_eq_false hphys_ok, Bool.not_false, ↓reduceIte] at hPb
            exact ⟨SyscallResult.oom m os, hPb, keepsFrozen_refl m, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
        · exact ⟨SyscallResult.retVal m os (-ENOMEM), hEnomem2,
            mkRefusalOutcomeOom hva hsig (Or.inr ⟨Or.inl rfl, rfl⟩)⟩
    · refine (linuxStep_mremap_maymove_master env g withVma kIn kOut hflags hpg hold_pos hnew_pos
        hnew hold_lim hbs_le hhex hno_vma_std hvma_bal).to_oom_of_phys_non_gib64
        (physOomMono_execMremapRel env.abi args) ?_
        (by cases withVma <;> rfl)
        (fun _ _ h => by
          rcases h with ⟨_, _, _, hf⟩ | ⟨_, hf⟩
          · rw [hf]; cases withVma <;> rfl
          · rw [hf]; cases withVma <;> rfl)
      refine Or.inr ⟨g, hg, ?_⟩
      intro hemp
      change VaPool.Empty (((({} : VaAccount) ⊙ (({} : VaAccount) ⊙ (({} : VaAccount) ⊙
        ((if withVma then LinuxMemFrag.fragVmaTokenAt g args.a0 oldAligned else {}).os.vaSlots ⊙
          (VaAccount.ofPool g { val := kIn } ⊙ ({} : VaAccount)))))).pool g)) at hemp
      rw [vaAccount_empty_op_remap, vaAccount_empty_op_remap, vaAccount_empty_op_remap,
        vaAccount_op_empty_remap, VaAccount.pool_op, VaAccount.pool_ofPool_self] at hemp
      exact vaPool_not_empty_remap hkIn (VaPool.empty_of_add hemp).2

/-- OOM-mode unified `MREMAP_MAYMOVE` step parameterized by `withVma : Bool`. -/
theorem linuxStep_mremap_maymove_gen_oom (env : LinuxSyscallEnv) {allowOom : Bool}
    (g : VaGranularity) (withVma : Bool) {args : SyscallArgs} {bs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hflags : args.a3 = MREMAP_MAYMOVE)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < args.a1.toNat)
    (hnew_pos : 0 < args.a2.toNat)
    (hnew : pageAlignUp args.a2.toNat ≤ g.maxVmaBytes)
    (hold_lim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hbs_le : bs.length ≤ pageAlignUp args.a1.toNat) :
    let oldAligned := pageAlignUp args.a1.toNat
    let newAligned := pageAlignUp args.a2.toNat
    let keepLen := min bs.length newAligned
    let physNeed := newAligned - oldAligned
    let physRefund := oldAligned - newAligned
    let fPre :=
      LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
      LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
      LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙
      (if withVma then LinuxMemFrag.fragVmaTokenAt g args.a0 oldAligned else {}) ⊙
      LinuxMemFrag.fragVaSlotsAt g 2 ⊙
      LinuxMemFrag.fragPhysMem physNeed
    LinuxSyscallStepOom env allowOom AsmCore.execMremapRel args fPre onExit onOom
      (fun ret fPost =>
        (MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
          ret.toNat + newAligned ≤ env.cfg.vaLimit ∧
          fPost = LinuxMemFrag.fragPtsTo ret (.own 1) (bs.take newAligned) ⊙
            LinuxMemFrag.fragPtsToUninit (ret + BitVec.ofNat 64 keepLen) (newAligned - keepLen) ⊙
            LinuxMemFrag.fragAnonRange ret newAligned ⊙
            (if withVma then LinuxMemFrag.fragVmaTokenAt g ret newAligned ⊙ LinuxMemFrag.fragVaSlotsAt g 2 else {}) ⊙
            LinuxMemFrag.fragPhysMem physRefund) ∨
        ((ret = -ENOMEM ∨ ret = EFAULT_RET) ∧ fPost = fPre)) := by
  have hnew_cost : vmaTokenSlotCost g (pageAlignUp args.a2.toNat) = 2 := by
    rw [← vaObsSlotCost_eq_vmaTokenSlotCost g (Nat.le_trans hnew g.maxVmaBytes_le_maxLargeVmaBytes)]
    exact vaObsSlotCost_eq_two_of_le g hnew
  have hold_ge2 := vmaTokenSlotCost_ge_two g (pageAlignUp args.a1.toNat)
  have hm := linuxStep_mremap_maymove_master_oom env (allowOom := allowOom) g withVma 2
    (if withVma then 2 else 0) (by omega)
    (onExit := onExit) (onOom := onOom) hflags hpg hold_pos hnew_pos
    (Nat.le_trans hnew g.maxVmaBytes_le_maxLargeVmaBytes) hold_lim hbs_le
    (fun _ hvas => vaSlotsRelCore_validMmapAddr_exists_at env.cfg g (by decide) hvas
      (pageAlignUp_pos hnew_pos) hnew (pageAlignUp_mod args.a2.toNat))
    (fun h => ⟨hnew, rfl, by simp [h]⟩)
    (fun h => by simp [h, hnew_cost]; omega)
  cases withVma <;> simpa only [Bool.false_eq_true, ↓reduceIte] using hm

theorem linuxStep_mremap_maymove_at_oom (env : LinuxSyscallEnv) {allowOom : Bool}
    (g : VaGranularity) {args : SyscallArgs} {bs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hflags : args.a3 = MREMAP_MAYMOVE)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < args.a1.toNat)
    (hnew_pos : 0 < args.a2.toNat)
    (hnew : pageAlignUp args.a2.toNat ≤ g.maxVmaBytes)
    (hold_lim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hbs_le : bs.length ≤ pageAlignUp args.a1.toNat) :
    let oldAligned := pageAlignUp args.a1.toNat
    let newAligned := pageAlignUp args.a2.toNat
    let keepLen := min bs.length newAligned
    let physNeed := newAligned - oldAligned
    let physRefund := oldAligned - newAligned
    let fPre :=
      LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
      LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
      LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙
      LinuxMemFrag.fragVaSlotsAt g 2 ⊙
      LinuxMemFrag.fragPhysMem physNeed
    LinuxSyscallStepOom env allowOom AsmCore.execMremapRel args fPre onExit onOom
      (fun ret fPost =>
        (MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
          ret.toNat + newAligned ≤ env.cfg.vaLimit ∧
          fPost = LinuxMemFrag.fragPtsTo ret (.own 1) (bs.take newAligned) ⊙
            LinuxMemFrag.fragPtsToUninit (ret + BitVec.ofNat 64 keepLen) (newAligned - keepLen) ⊙
            LinuxMemFrag.fragAnonRange ret newAligned ⊙
            LinuxMemFrag.fragPhysMem physRefund) ∨
        ((ret = -ENOMEM ∨ ret = EFAULT_RET) ∧ fPost = fPre)) := by
  simpa only [Bool.false_eq_true, ↓reduceIte, LinuxMemFrag.empty_op] using
    linuxStep_mremap_maymove_gen_oom env (allowOom := allowOom) g false
      (onExit := onExit) (onOom := onOom) hflags hpg hold_pos hnew_pos hnew hold_lim hbs_le

theorem linuxStep_mremap_maymove_vma_at_oom (env : LinuxSyscallEnv) {allowOom : Bool}
    (g : VaGranularity) {args : SyscallArgs} {bs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hflags : args.a3 = MREMAP_MAYMOVE)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < args.a1.toNat)
    (hnew_pos : 0 < args.a2.toNat)
    (hnew : pageAlignUp args.a2.toNat ≤ g.maxVmaBytes)
    (hold_lim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hbs_le : bs.length ≤ pageAlignUp args.a1.toNat) :
    let oldAligned := pageAlignUp args.a1.toNat
    let newAligned := pageAlignUp args.a2.toNat
    let keepLen := min bs.length newAligned
    let physNeed := newAligned - oldAligned
    let physRefund := oldAligned - newAligned
    let fPre :=
      LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
      LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
      LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙
      LinuxMemFrag.fragVmaTokenAt g args.a0 oldAligned ⊙
      LinuxMemFrag.fragVaSlotsAt g 2 ⊙
      LinuxMemFrag.fragPhysMem physNeed
    LinuxSyscallStepOom env allowOom AsmCore.execMremapRel args fPre onExit onOom
      (fun ret fPost =>
        (MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
          ret.toNat + newAligned ≤ env.cfg.vaLimit ∧
          fPost = LinuxMemFrag.fragPtsTo ret (.own 1) (bs.take newAligned) ⊙
            LinuxMemFrag.fragPtsToUninit (ret + BitVec.ofNat 64 keepLen) (newAligned - keepLen) ⊙
            LinuxMemFrag.fragAnonRange ret newAligned ⊙
            LinuxMemFrag.fragVmaTokenAt g ret newAligned ⊙
            LinuxMemFrag.fragVaSlotsAt g 2 ⊙
            LinuxMemFrag.fragPhysMem physRefund) ∨
        ((ret = -ENOMEM ∨ ret = EFAULT_RET) ∧ fPost = fPre)) := by
  have hm := linuxStep_mremap_maymove_gen_oom env (allowOom := allowOom) g true
    (onExit := onExit) (onOom := onOom) hflags hpg hold_pos hnew_pos hnew hold_lim hbs_le
  refine LinuxSyscallStepOom.mono hm (fun _ h => h) (fun _ _ h => h) ?_
  intro ret fPost h
  rcases h with ⟨hmin, hpg_r, hlim_r, hf⟩ | href
  · refine Or.inl ⟨hmin, hpg_r, hlim_r, ?_⟩
    rw [hf]; simp only [↓reduceIte]; ac_rfl
  · exact Or.inr href

theorem linuxStep_mremap_maymove_vma_large_at_oom (env : LinuxSyscallEnv) {allowOom : Bool}
    (g : VaGranularity)
    (hmib : g = .mib64 → 2 ^ 48 ≤ env.cfg.vaLimit ∧ env.cfg.initSupply .mib64 ≤ 4190000)
    {args : SyscallArgs} {bs : List (BitVec 8)} {k : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hflags : args.a3 = MREMAP_MAYMOVE)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < args.a1.toNat)
    (hnew_pos : 0 < args.a2.toNat)
    (hgrow : pageAlignUp args.a1.toNat ≤ pageAlignUp args.a2.toNat)
    (hnew : pageAlignUp args.a2.toNat ≤ g.maxLargeVmaBytes)
    (hk_pos : 0 < k + (vmaTokenSlotCost g (pageAlignUp args.a2.toNat) -
      vmaTokenSlotCost g (pageAlignUp args.a1.toNat)))
    (hk_res : g.largeMmapReserve (pageAlignUp args.a2.toNat) ≤
      k + (vmaTokenSlotCost g (pageAlignUp args.a2.toNat) -
        vmaTokenSlotCost g (pageAlignUp args.a1.toNat)))
    (hold_lim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hbs_le : bs.length ≤ pageAlignUp args.a1.toNat) :
    let oldAligned := pageAlignUp args.a1.toNat
    let newAligned := pageAlignUp args.a2.toNat
    let delta := vmaTokenSlotCost g newAligned - vmaTokenSlotCost g oldAligned
    let fPre :=
      LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
      LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
      LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙
      LinuxMemFrag.fragVmaTokenAt g args.a0 oldAligned ⊙
      LinuxMemFrag.fragPhysMem (newAligned - oldAligned) ⊙
      LinuxMemFrag.fragVaSlotsAt g (k + delta)
    LinuxSyscallStepOom env allowOom AsmCore.execMremapRel args fPre onExit onOom
      (fun ret fPost =>
        (MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
          ret.toNat + newAligned ≤ env.cfg.vaLimit ∧
          fPost = LinuxMemFrag.fragPtsTo ret (.own 1) bs ⊙
            LinuxMemFrag.fragPtsToUninit (ret + BitVec.ofNat 64 bs.length) (newAligned - bs.length) ⊙
            LinuxMemFrag.fragAnonRange ret newAligned ⊙
            LinuxMemFrag.fragVmaTokenAt g ret newAligned ⊙
            LinuxMemFrag.fragVaSlotsAt g k) ∨
        ((ret = -ENOMEM ∨ ret = EFAULT_RET) ∧ fPost = fPre)) := by
  intro oldAligned newAligned delta fPre
  have hmono_cost : vmaTokenSlotCost g oldAligned ≤ vmaTokenSlotCost g newAligned :=
    vmaTokenSlotCost_mono g hgrow
  have hm := linuxStep_mremap_maymove_master_oom env (allowOom := allowOom) g true (k + delta) k hk_pos
    (onExit := onExit) (onOom := onOom) hflags hpg hold_pos hnew_pos hnew hold_lim hbs_le
    (fun _ hvas => vaSlotsRelCore_validMmapAddr_exists_large_at env.cfg g hmib hk_pos hk_res hvas
      (pageAlignUp_pos hnew_pos) hnew (pageAlignUp_mod args.a2.toNat))
    (fun h => by cases h)
    (fun _ => by dsimp only [delta, oldAligned, newAligned] at hmono_cost ⊢; omega)
  have hfPre_eq :
      LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
      LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
      LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙
      (if true then LinuxMemFrag.fragVmaTokenAt g args.a0 oldAligned else {}) ⊙
      LinuxMemFrag.fragVaSlotsAt g (k + delta) ⊙
      LinuxMemFrag.fragPhysMem (newAligned - oldAligned) = fPre := by
    dsimp only [fPre]; simp only [↓reduceIte]; ac_rfl
  dsimp only at hm
  rw [hfPre_eq] at hm
  refine LinuxSyscallStepOom.mono hm (fun _ h => h) (fun _ _ h => h) ?_
  intro ret fPost h
  rcases h with ⟨hmin, hpg_r, hlim_r, hf⟩ | href
  · refine Or.inl ⟨hmin, hpg_r, hlim_r, ?_⟩
    have htake : bs.take newAligned = bs := List.take_of_length_le (by omega)
    have hmin_eq : min bs.length newAligned = bs.length := Nat.min_eq_left (by omega)
    have href_zero : oldAligned - newAligned = 0 := Nat.sub_eq_zero_of_le hgrow
    rw [hf, htake, hmin_eq, href_zero, LinuxMemFrag.fragPhysMem_zero]
    simp only [↓reduceIte, LinuxMemFrag.op_empty]
    ac_rfl
  · exact Or.inr href

theorem linuxStep_mremap_maymove_shrink_vma_at_oom (env : LinuxSyscallEnv) {allowOom : Bool}
    (g : VaGranularity) {args : SyscallArgs} {bs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hflags : args.a3 = MREMAP_MAYMOVE)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < args.a1.toNat)
    (hnew_pos : 0 < args.a2.toNat)
    (hshrink : pageAlignUp args.a2.toNat ≤ pageAlignUp args.a1.toNat)
    (hnew : pageAlignUp args.a2.toNat ≤ g.maxVmaBytes)
    (hold_lim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hbs_le : bs.length ≤ pageAlignUp args.a1.toNat) :
    let oldAligned := pageAlignUp args.a1.toNat
    let newAligned := pageAlignUp args.a2.toNat
    let fPre :=
      LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
      LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
      LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙
      LinuxMemFrag.fragVmaTokenAt g args.a0 oldAligned ⊙
      LinuxMemFrag.fragVaSlotsAt g 2
    LinuxSyscallStepOom env allowOom AsmCore.execMremapRel args fPre onExit onOom
      (fun ret fPost =>
        (MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % PAGE_SIZE = 0 ∧
          ret.toNat + newAligned ≤ env.cfg.vaLimit ∧
          fPost = LinuxMemFrag.fragPtsTo ret (.own 1) (bs.take newAligned) ⊙
            LinuxMemFrag.fragPtsToUninit (ret + BitVec.ofNat 64 (bs.take newAligned).length)
              (newAligned - (bs.take newAligned).length) ⊙
            LinuxMemFrag.fragAnonRange ret newAligned ⊙
            LinuxMemFrag.fragVmaTokenAt g ret newAligned ⊙
            LinuxMemFrag.fragPhysMem (oldAligned - newAligned) ⊙
            LinuxMemFrag.fragVaSlotsAt g 2) ∨
        ((ret = -ENOMEM ∨ ret = EFAULT_RET) ∧ fPost = fPre)) := by
  intro oldAligned newAligned fPre
  have hm := linuxStep_mremap_maymove_vma_at_oom env (allowOom := allowOom) g
    (onExit := onExit) (onOom := onOom) hflags hpg hold_pos hnew_pos hnew hold_lim hbs_le
  have hneed0 : newAligned - oldAligned = 0 := Nat.sub_eq_zero_of_le hshrink
  have hfPre_eq :
      LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
      LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
      LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙
      LinuxMemFrag.fragVmaTokenAt g args.a0 oldAligned ⊙
      LinuxMemFrag.fragVaSlotsAt g 2 ⊙
      LinuxMemFrag.fragPhysMem (newAligned - oldAligned) = fPre := by
    dsimp only [fPre]; rw [hneed0, LinuxMemFrag.fragPhysMem_zero, LinuxMemFrag.op_empty]
  dsimp only at hm
  rw [hfPre_eq] at hm
  refine LinuxSyscallStepOom.mono hm (fun _ h => h) (fun _ _ h => h) ?_
  intro ret fPost h
  rcases h with ⟨hmin, hpg_r, hlim_r, hf⟩ | href
  · refine Or.inl ⟨hmin, hpg_r, hlim_r, ?_⟩
    have htake_len : min bs.length newAligned = (bs.take newAligned).length := by
      simp only [List.length_take]; omega
    rw [hf, htake_len]; ac_rfl
  · exact Or.inr href

/-- OOM-mode in-place `mremap` shrink (`flags = 0`, `newAligned ≤ oldAligned`). -/
theorem linuxStep_mremap_shrink_zero_oom (env : LinuxSyscallEnv) {allowOom : Bool}
    {args : SyscallArgs} {bs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hflags : args.a3 = 0#64)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < args.a1.toNat)
    (hnew_pos : 0 < args.a2.toNat)
    (hshrink : pageAlignUp args.a2.toNat ≤ pageAlignUp args.a1.toNat)
    (hold_lim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hbs_le : bs.length ≤ pageAlignUp args.a1.toNat) :
    let oldAligned := pageAlignUp args.a1.toNat
    let newAligned := pageAlignUp args.a2.toNat
    let fPre :=
      LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
      LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
      LinuxMemFrag.fragAnonRange args.a0 oldAligned
    LinuxSyscallStepOom env allowOom AsmCore.execMremapRel args fPre onExit onOom
      (fun ret fPost =>
        (ret = args.a0 ∧
          fPost = LinuxMemFrag.fragPtsTo args.a0 (.own 1) (bs.take newAligned) ⊙
            LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 (bs.take newAligned).length)
              (newAligned - (bs.take newAligned).length) ⊙
            LinuxMemFrag.fragAnonRange args.a0 newAligned ⊙
            LinuxMemFrag.fragPhysMem (oldAligned - newAligned)) ∨
        ((ret = -ENOMEM ∨ ret = EFAULT_RET) ∧ fPost = fPre)) := by
  intro oldAligned newAligned fPre
  refine (linuxStep_mremap_shrink_zero env hflags hpg hold_pos hnew_pos hshrink hold_lim hbs_le).to_oom_of_perm_mono
    rfl rfl rfl
    (fun _ _ h => by rcases h with ⟨_, hf⟩ | ⟨_, hf⟩ <;> rw [hf] <;> rfl)
    (fun _ _ h => by rcases h with ⟨_, hf⟩ | ⟨_, hf⟩ <;> rw [hf] <;> rfl)
    fun m os P _ _ hrel hP => ?_
  have hlim48 := env.cfg.vaLimit_le
  have hold_al_pos : 0 < oldAligned := pageAlignUp_pos hold_pos
  have hold64 : oldAligned ≤ 2 ^ 64 := by omega
  obtain ⟨_, hall_nf, hcanMap_f, hall_rw, _, hall_anon⟩ :=
    mremap_extract_old hold_al_pos hold64 hbs_le (by
      rwa [show LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙
          LinuxMemFrag.fragPtsToUninit (args.a0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ⊙
          LinuxMemFrag.fragAnonRange args.a0 oldAligned ⊙ {} = fPre by
        dsimp only [fPre]; rw [LinuxMemFrag.op_empty]])
  have hiff := fun Q => execMremapRel_shrink_zero_iff env (m := m) (os := os) (P := Q)
    hflags hpg hold_pos hnew_pos hshrink hold_lim hall_nf hcanMap_f hall_rw hall_anon
  refine (hiff _).mpr ?_
  rcases (hiff P).mp hP with h1 | h2 | h3
  · exact Or.inl ⟨h1, fun _ ha => ha⟩
  · exact Or.inr (Or.inl ⟨h2, fun _ ha => ha⟩)
  · refine Or.inr (Or.inr ⟨h3, fun a ha => ?_⟩)
    have hout_old : ¬ (a - args.a0).toNat < oldAligned := by
      intro hlt
      have hrw := LinuxMem.pointwise_of_allPerm hall_rw hlt
      rw [LinuxMem.add_sub_toNat_cancel, ha] at hrw
      cases hrw
    have hout_new : ¬ (a - args.a0).toNat < newAligned := by omega
    have hnf : (m.perm a).frozen = false := by rw [ha]
    have hcells : (m.remapRw args.a0 oldAligned args.a0 newAligned).cells a = m.cells a := by
      change (if (m.perm a).frozen then m.cells a
        else if (a - args.a0).toNat < newAligned then _
        else if (a - args.a0).toNat < oldAligned then none
        else m.cells a) = m.cells a
      rw [hnf]; simp only [Bool.false_eq_true, ↓reduceIte, hout_new, hout_old]
    dsimp only [SyscallResult.retVal]
    dsimp only [oldAligned, newAligned] at hcells
    simpa [Mem.perm, hcells] using ha

end AtomSep
