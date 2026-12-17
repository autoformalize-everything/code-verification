/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Process.StaticCarve
public import BugInjection.Proofs.Computational.Tier1b.StripExecAvoid
public meta import Lean
public meta import Arm64.Trusted.Surface.IncludeBytes
public meta import ProofLib.Logic
public meta import ProofLib.Core.ObjUnit
public meta import ProofLib.Object.StaticTypes
public meta import ProofLib.Process.ElfInit
public meta import ProofLib.Process.FastElf
public meta import ProofLib.Process.StaticCarve
public meta import BugInjection.Proofs.Computational.Tier1b.StripExecAvoid

/-!
# Stripped-Execute Static ELF64 Memory Carving (`Tier1b.StripExecCarve`)

Kernel-checked `stripExecMem (inRange badLo badHi)` variants of the 10 `StaticCarve` leaf
theorems plus a `RxWordAt` certificate bridge (`rxWordAt_of_phdrMapsFileSlice_rx`) and 3
term elaborators (`__strip_exec_slice_tree%`, `__strip_exec_carve_prop%`,
`__strip_exec_carve_proof%`) that skip entries overlapping `[lo, hi)` and carve the rest
directly from `memPool (stripExecMem (inRange lo hi) s0.mem)`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Tier1b.StripExecCarve

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN)
open AtomSep (
  SepProp SepPersistent Entails memPool ptsTo codeAt addrRangeDom
  bupd_intro ptsTo_persist sepConj_elim_left pure_sepConj_intro_left sepExists_intro
  memPool_range_rx memPool_range_rw
)
open AtomSep.ObjLink (
  CodeAtom ObjDataAtom LinkPlacement TargetRef
  CodeAtomLoaded RODataAtomLoaded RWDataAtomInit BssDataAtomInit GotSlotFrozen
  memPool_range_ro_or_rx
  phdrMapsFileSlice phdrMapsFileSlice_rx_sound phdrMapsFileSlice_ro_sound
  phdrMapsFileSlice_rw_sound checkPhdrSliceCodeAtom checkPhdrSliceCodeAtom_sound
  checkPhdrSliceRODataAtom checkPhdrSliceRODataAtom_sound checkPhdrBssDataAtom
  checkPhdrBssDataAtom_sound codeAtomRealizesSlice dataAtomRealizesSlice
)
open AtomSep.Process (staticRangeDom memPool_sub_addrRange)
open BugInjection.Proofs.Computational.Tier1b.StripExecAvoid (
  inRange stripExecPerm stripExecMem stripExecMem_perm stripExecMem_read8
  stripExecMem_isLazyFree RxWordAt
)

/-! ## 1. Pointwise `stripExecMem` Bridges & Leaf Carving Helpers -/

private theorem stripExecMem_perm_of_rw (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64)
    (h : m.perm a = some Perm.rw) : (stripExecMem bad m).perm a = some Perm.rw := by
  rw [stripExecMem_perm, h]; cases bad a <;> rfl

private theorem stripExecMem_perm_of_ro_or_rx (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64)
    (h : m.perm a = some Perm.ro ∨ m.perm a = some Perm.rx) :
    (stripExecMem bad m).perm a = some Perm.ro ∨ (stripExecMem bad m).perm a = some Perm.rx := by
  rw [stripExecMem_perm]; rcases h with h | h <;> rw [h] <;> cases bad a <;> simp [stripExecPerm]

private theorem stripExecMem_perm_of_disjoint {badLo badHi : Nat} {m : Memory}
    {vaddr : BitVec 64} {len i : Nat}
    (hdisj : decide (vaddr.toNat + len ≤ badLo ∨ badHi ≤ vaddr.toNat) = true)
    (hwrap : vaddr.toNat + len ≤ 2 ^ 64) (hi : i < len) :
    (stripExecMem (inRange badLo badHi) m).perm (vaddr + BitVec.ofNat 64 i) =
      m.perm (vaddr + BitVec.ofNat 64 i) := by
  rw [stripExecMem_perm]
  have hd : vaddr.toNat + len ≤ badLo ∨ badHi ≤ vaddr.toNat := of_decide_eq_true hdisj
  have hsum : (vaddr + BitVec.ofNat 64 i).toNat = vaddr.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : vaddr.toNat + i < 2 ^ 64)]
  have hnot : inRange badLo badHi (vaddr + BitVec.ofNat 64 i) = false := by
    unfold inRange; rw [hsum]
    cases hd with
    | inl hle => simp [show ¬(badLo ≤ vaddr.toNat + i) by omega]
    | inr hge => simp [show ¬(vaddr.toNat + i < badHi) by omega]
  simp only [hnot, Bool.false_eq_true, ↓reduceIte]

private theorem stripExec_carve_ro {bad : BitVec 64 → Bool} {m : Memory}
    {lo hi size : Nat} {vaddr : BitVec 64} {slice : List (BitVec 8)}
    (hlo : decide (lo ≤ vaddr.toNat) = true) (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true) (hlen_eq : slice.length = size)
    (hcells : ∀ i (hi' : i < size),
      (m.perm (vaddr + BitVec.ofNat 64 i) = some Perm.ro ∨
       m.perm (vaddr + BitVec.ofNat 64 i) = some Perm.rx) ∧
      m.isLazyFree (vaddr + BitVec.ofNat 64 i) = false ∧
      m.read8 (vaddr + BitVec.ofNat 64 i) = slice[i]'(by omega)) :
    memPool (stripExecMem bad m) (staticRangeDom lo hi) ⊢ ptsTo vaddr .discarded slice := by
  have hlen : slice.length ≤ 2 ^ 64 := by
    have h1 := of_decide_eq_true hhi; have h2 := of_decide_eq_true hbound; omega
  refine Entails.trans (memPool_sub_addrRange _ hlo hhi hbound) ?_
  rw [← hlen_eq]
  refine memPool_range_ro_or_rx _ vaddr slice hlen fun i hi' => ?_
  have hc := hcells i (hlen_eq ▸ hi')
  exact ⟨stripExecMem_perm_of_ro_or_rx bad m _ hc.1,
    by rw [stripExecMem_isLazyFree]; exact hc.2.1, by rw [stripExecMem_read8]; exact hc.2.2⟩

private theorem stripExec_carve_rw {bad : BitVec 64 → Bool} {m : Memory}
    {lo hi size : Nat} {vaddr : BitVec 64} {bs : List (BitVec 8)} {P : SepProp}
    (hlo : decide (lo ≤ vaddr.toNat) = true) (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true) (hlen_eq : bs.length = size)
    (hcells : ∀ i (hi' : i < size),
      m.perm (vaddr + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (vaddr + BitVec.ofNat 64 i) = false ∧
      m.read8 (vaddr + BitVec.ofNat 64 i) = bs[i]'(by omega))
    (htail : memPool m (addrRangeDom vaddr size) ⊢ P) :
    memPool (stripExecMem bad m) (staticRangeDom lo hi) ⊢ P := by
  have hlen : bs.length ≤ 2 ^ 64 := by
    have h1 := of_decide_eq_true hhi; have h2 := of_decide_eq_true hbound; omega
  refine Entails.trans (memPool_sub_addrRange _ hlo hhi hbound) ?_
  have heq : memPool (stripExecMem bad m) (addrRangeDom vaddr bs.length) =
      memPool m (addrRangeDom vaddr bs.length) := by
    rw [memPool_range_rw m vaddr bs hlen fun i hi' => hcells i (hlen_eq ▸ hi')]
    exact memPool_range_rw (stripExecMem bad m) vaddr bs hlen fun i hi' => by
      have hc := hcells i (hlen_eq ▸ hi')
      exact ⟨stripExecMem_perm_of_rw bad m _ hc.1,
        by rw [stripExecMem_isLazyFree]; exact hc.2.1, by rw [stripExecMem_read8]; exact hc.2.2⟩
  rw [← hlen_eq, heq, hlen_eq]; exact htail

private theorem stripExec_carve_rx {badLo badHi lo hi size : Nat} {m : Memory}
    {vaddr : BitVec 64} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hlo : decide (lo ≤ vaddr.toNat) = true) (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hdisj : decide (vaddr.toNat + size ≤ badLo ∨ badHi ≤ vaddr.toNat) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hslen : slice.length = size)
    (hsz : atom.bytes.length = size)
    (hcells : ∀ i (hi' : i < atom.bytes.length),
      m.perm (pl.atomAddr atom.id + BitVec.ofNat 64 i) = some Perm.rx ∧
      m.isLazyFree (pl.atomAddr atom.id + BitVec.ofNat 64 i) = false ∧
      m.read8 (pl.atomAddr atom.id + BitVec.ofNat 64 i) = slice[i]'(by omega))
    (htail : memPool m (addrRangeDom (pl.atomAddr atom.id) atom.bytes.length) ⊢
      CodeAtomLoaded atom pl) :
    memPool (stripExecMem (inRange badLo badHi) m) (staticRangeDom lo hi) ⊢
      |==> CodeAtomLoaded atom pl := by
  have hwrap : vaddr.toNat + slice.length ≤ 2 ^ 64 := by
    have h1 := of_decide_eq_true hhi; have h2 := of_decide_eq_true hbound; omega
  have hdisj' : decide (vaddr.toNat + slice.length ≤ badLo ∨ badHi ≤ vaddr.toNat) = true := by
    simpa [hslen] using hdisj
  have hrx : ∀ i (hi' : i < slice.length),
      m.perm (vaddr + BitVec.ofNat 64 i) = some Perm.rx ∧
      m.isLazyFree (vaddr + BitVec.ofNat 64 i) = false ∧
      m.read8 (vaddr + BitVec.ofNat 64 i) = slice[i]'hi' := fun i hi' => by
    rw [← hv]; exact hcells i (by omega)
  have heq : memPool (stripExecMem (inRange badLo badHi) m) (addrRangeDom vaddr slice.length) =
      memPool m (addrRangeDom vaddr slice.length) := by
    rw [memPool_range_rx m vaddr slice (by omega) hrx]
    exact memPool_range_rx _ vaddr slice (by omega) fun i hi' => by
      have hc := hrx i hi'
      exact ⟨by rw [stripExecMem_perm_of_disjoint hdisj' hwrap hi']; exact hc.1,
        by rw [stripExecMem_isLazyFree]; exact hc.2.1, by rw [stripExecMem_read8]; exact hc.2.2⟩
  refine Entails.trans (memPool_sub_addrRange _ hlo hhi hbound) ?_
  rw [← hslen, heq, hslen, ← hv, ← hsz]; exact Entails.trans htail (bupd_intro _)

private theorem codeAtomRealizesSlice_length_eq {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} (h : codeAtomRealizesSlice atom pl slice = true) :
    atom.bytes.length = slice.length := by
  unfold codeAtomRealizesSlice at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.2.symm

/-! ## 2. Stripped-Execute Leaf Carving Lemmas (All 10 `StaticAtomKind`s) -/

section LeafCarve
variable {elfBytes : List (BitVec 8)} {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
  {hdrBytes : List (BitVec 8)} {badLo badHi ePhnum lo hi : Nat} {vaddr : BitVec 64}
  (hparse : ElfImage.parse elfBytes = .ok img) (hload : img.loadState inputs = .ok s0)
  (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
  (hlo : decide (lo ≤ vaddr.toNat) = true) (hbound : decide (hi ≤ 2 ^ 64) = true)
include hparse hload hhdr hlo hbound

section Sliced
variable {slice : List (BitVec 8)} {fileOff size : Nat}
  (hhi : decide (vaddr.toNat + size ≤ hi) = true)
  (hslice : slice = (elfBytes.drop fileOff).take size)
include hhi hslice

theorem carve_leaf_rawRoSlice_stripExec
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr size 4 2 = true) :
    memPool (stripExecMem (inRange badLo badHi) s0.mem) (staticRangeDom lo hi) ⊢
      |==> ptsTo vaddr .discarded slice := by
  obtain ⟨_, hlen_eq, _, hcells⟩ := phdrMapsFileSlice_ro_sound hparse hload hhdr hslice hphdr
  exact Entails.trans (stripExec_carve_ro hlo hhi hbound hlen_eq fun i hi' =>
    let hc := hcells i hi'; ⟨hc.1, hc.2.2.1, hc.2.2.2⟩) (bupd_intro _)

theorem carve_leaf_rawRelroSlice_stripExec
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr size 6 1 = true) :
    memPool (stripExecMem (inRange badLo badHi) s0.mem) (staticRangeDom lo hi) ⊢
      |==> ptsTo vaddr .discarded slice := by
  obtain ⟨_, hlen_eq, _, hcells⟩ := phdrMapsFileSlice_rw_sound hparse hload hhdr hslice hphdr
  exact stripExec_carve_rw hlo hhi hbound hlen_eq hcells (Entails.trans
    (Entails.of_eq (AtomSep.Process.memPool_of_phdrMapsFileSlice_rw hparse hload hhdr hslice hphdr))
    (ptsTo_persist vaddr .full slice))

theorem carve_leaf_codeSlice_stripExec {atom : CodeAtom} {pl : LinkPlacement}
    (hdisj : decide (vaddr.toNat + size ≤ badLo ∨ badHi ≤ vaddr.toNat) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hslen : slice.length = size)
    (hcheck : checkPhdrSliceCodeAtom hdrBytes fileOff atom pl slice = true) :
    memPool (stripExecMem (inRange badLo badHi) s0.mem) (staticRangeDom lo hi) ⊢
      |==> CodeAtomLoaded atom pl := by
  have hreal : codeAtomRealizesSlice atom pl slice = true := by
    unfold checkPhdrSliceCodeAtom at hcheck; simp only [Bool.and_eq_true] at hcheck; exact hcheck.2
  have hsz : atom.bytes.length = size := (codeAtomRealizesSlice_length_eq hreal).trans hslen
  have hslice' : slice = (elfBytes.drop fileOff).take atom.bytes.length := hsz ▸ hslice
  obtain ⟨_, _, _, _, _, _, _, hcells⟩ := checkPhdrSliceCodeAtom_sound hparse hload hhdr hslice' hcheck
  exact stripExec_carve_rx hlo hhi hbound hdisj hv hslen hsz hcells
    (CodeAtomLoaded.of_checkPhdrSlice hparse hload hhdr hslice' hcheck)

theorem carve_leaf_codePhdrAndRealizes_stripExec {atom : CodeAtom} {pl : LinkPlacement}
    (hdisj : decide (vaddr.toNat + size ≤ badLo ∨ badHi ≤ vaddr.toNat) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hslen : slice.length = size)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id) atom.bytes.length 5 2 = true)
    (hreal : codeAtomRealizesSlice atom pl slice = true) :
    memPool (stripExecMem (inRange badLo badHi) s0.mem) (staticRangeDom lo hi) ⊢
      |==> CodeAtomLoaded atom pl := by
  have hsz : atom.bytes.length = size := (codeAtomRealizesSlice_length_eq hreal).trans hslen
  have hslice' : slice = (elfBytes.drop fileOff).take atom.bytes.length := hsz ▸ hslice
  obtain ⟨_, _, _, hcells⟩ := phdrMapsFileSlice_rx_sound hparse hload hhdr hslice' hphdr
  exact stripExec_carve_rx hlo hhi hbound hdisj hv hslen hsz hcells
    (CodeAtomLoaded.of_phdrAndRealizes hparse hload hhdr hslice' hphdr hreal)

theorem carve_leaf_roDataSlice_stripExec {atom : ObjDataAtom} {pl : LinkPlacement}
    (hv : pl.atomAddr atom.id = vaddr) (hsz : atom.size = size)
    (hcheck : checkPhdrSliceRODataAtom hdrBytes fileOff atom pl slice = true) :
    memPool (stripExecMem (inRange badLo badHi) s0.mem) (staticRangeDom lo hi) ⊢
      |==> RODataAtomLoaded atom pl := by
  have hslice' : slice = (elfBytes.drop fileOff).take atom.size := hsz ▸ hslice
  obtain ⟨_, _, _, hlen_eq, hreal, _, hcells⟩ :=
    checkPhdrSliceRODataAtom_sound hparse hload hhdr hslice' hcheck
  refine Entails.trans (stripExec_carve_ro hlo hhi hbound (hlen_eq.trans hsz) fun i hi' => by
    rw [← hv]; have hc := hcells i (hsz.symm ▸ hi'); exact ⟨hc.1, hc.2.2.1, hc.2.2.2⟩) ?_
  rw [← hv]; unfold RODataAtomLoaded
  exact Entails.trans (Entails.trans (pure_sepConj_intro_left hreal Entails.rfl)
    (sepExists_intro (fun sl => ⌜dataAtomRealizesSlice atom pl sl = true⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded sl) slice)) (bupd_intro _)

theorem carve_leaf_relroDataAtom_stripExec {atom : ObjDataAtom} {pl : LinkPlacement}
    (hv : pl.atomAddr atom.id = vaddr) (hsz : atom.size = size)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id) atom.size 6 1 = true)
    (hreal : dataAtomRealizesSlice atom pl slice = true) :
    memPool (stripExecMem (inRange badLo badHi) s0.mem) (staticRangeDom lo hi) ⊢
      |==> RODataAtomLoaded atom pl := by
  have hslice' : slice = (elfBytes.drop fileOff).take atom.size := hsz ▸ hslice
  obtain ⟨_, hlen_eq, _, hcells⟩ := phdrMapsFileSlice_rw_sound hparse hload hhdr hslice' hphdr
  exact stripExec_carve_rw hlo hhi hbound (hlen_eq.trans hsz)
    (fun i hi' => by rw [← hv]; exact hcells i (hsz.symm ▸ hi'))
    (by rw [← hv, ← hsz]; exact RODataAtomLoaded.of_phdrRw_freeze hparse hload hhdr hslice' hphdr hreal)

theorem carve_leaf_rwDataAtom_stripExec {atom : ObjDataAtom} {pl : LinkPlacement}
    (hv : pl.atomAddr atom.id = vaddr) (hsz : atom.size = size)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id) atom.size 6 1 = true)
    (hreal : dataAtomRealizesSlice atom pl slice = true) :
    memPool (stripExecMem (inRange badLo badHi) s0.mem) (staticRangeDom lo hi) ⊢
      |==> RWDataAtomInit atom pl := by
  have hslice' : slice = (elfBytes.drop fileOff).take atom.size := hsz ▸ hslice
  obtain ⟨_, hlen_eq, _, hcells⟩ := phdrMapsFileSlice_rw_sound hparse hload hhdr hslice' hphdr
  exact stripExec_carve_rw hlo hhi hbound (hlen_eq.trans hsz)
    (fun i hi' => by rw [← hv]; exact hcells i (hsz.symm ▸ hi'))
    (by rw [← hv, ← hsz]
        exact Entails.trans
          (RWDataAtomInit.of_phdrAndRealizes hparse hload hhdr hslice' hphdr hreal) (bupd_intro _))

theorem carve_leaf_bssInFileSlice_stripExec {atom : ObjDataAtom} {pl : LinkPlacement}
    (hv : pl.atomAddr atom.id = vaddr) (hsz : atom.size = size)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id) atom.size 6 1 = true)
    (hreal : dataAtomRealizesSlice atom pl slice = true)
    (hzero : (atom.relocs.isEmpty && atom.bytes.all (· == 0#8)) = true) :
    memPool (stripExecMem (inRange badLo badHi) s0.mem) (staticRangeDom lo hi) ⊢
      |==> BssDataAtomInit atom pl := by
  have hslice' : slice = (elfBytes.drop fileOff).take atom.size := hsz ▸ hslice
  obtain ⟨_, hlen_eq, _, hcells⟩ := phdrMapsFileSlice_rw_sound hparse hload hhdr hslice' hphdr
  exact stripExec_carve_rw hlo hhi hbound (hlen_eq.trans hsz)
    (fun i hi' => by rw [← hv]; exact hcells i (hsz.symm ▸ hi'))
    (by rw [← hv, ← hsz]
        exact Entails.trans (Entails.trans
          (RWDataAtomInit.of_phdrAndRealizes hparse hload hhdr hslice' hphdr hreal)
          (BssDataAtomInit.of_rwDataAtomInit_zero hzero)) (bupd_intro _))

end Sliced

section GotSlot
variable {slice : List (BitVec 8)} {fileOff : Nat} {pl : LinkPlacement} {tgt : TargetRef}
  (hhi : decide (vaddr.toNat + 8 ≤ hi) = true) (hv : pl.gotSlot tgt = vaddr)
  (hslice : slice = (elfBytes.drop fileOff).take 8)
  (hval : slice = Arm64.Obj.bytesLE 8 (pl.targetBase tgt))
include hhi hv hslice hval

theorem carve_leaf_gotSlot_ro_stripExec
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.gotSlot tgt) 8 4 2 = true) :
    memPool (stripExecMem (inRange badLo badHi) s0.mem) (staticRangeDom lo hi) ⊢
      |==> GotSlotFrozen pl tgt := by
  obtain ⟨_, hlen_eq, _, hcells⟩ := phdrMapsFileSlice_ro_sound hparse hload hhdr hslice hphdr
  refine Entails.trans (stripExec_carve_ro hlo hhi hbound hlen_eq fun i hi' => by
    rw [← hv]; have hc := hcells i hi'; exact ⟨hc.1, hc.2.2.1, hc.2.2.2⟩) ?_
  unfold GotSlotFrozen; rw [hv, ← hval]; exact bupd_intro _

theorem carve_leaf_gotSlot_rw_stripExec
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.gotSlot tgt) 8 6 1 = true) :
    memPool (stripExecMem (inRange badLo badHi) s0.mem) (staticRangeDom lo hi) ⊢
      |==> GotSlotFrozen pl tgt := by
  obtain ⟨_, hlen_eq, _, hcells⟩ := phdrMapsFileSlice_rw_sound hparse hload hhdr hslice hphdr
  exact stripExec_carve_rw hlo hhi hbound hlen_eq
    (fun i hi' => by rw [← hv]; exact hcells i hi')
    (by rw [← hv]; exact GotSlotFrozen.of_phdr_rw hparse hload hhdr hslice hphdr hval)

end GotSlot

theorem carve_leaf_bssDataAtom_stripExec {size : Nat} {atom : ObjDataAtom} {pl : LinkPlacement}
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hsz : atom.size = size)
    (hcheck : checkPhdrBssDataAtom hdrBytes atom pl = true) :
    memPool (stripExecMem (inRange badLo badHi) s0.mem) (staticRangeDom lo hi) ⊢
      |==> BssDataAtomInit atom pl := by
  obtain ⟨_, _, _, hcells⟩ := checkPhdrBssDataAtom_sound hparse hload hhdr hcheck
  exact stripExec_carve_rw (bs := List.replicate atom.size 0#8) hlo hhi hbound
    (List.length_replicate.trans hsz)
    (fun i hi' => by
      rw [← hv]; have hc := hcells i (hsz.symm ▸ hi')
      exact ⟨hc.1, hc.2.1, by rw [List.getElem_replicate]; exact hc.2.2⟩)
    (by rw [← hv, ← hsz]
        exact Entails.trans
          (BssDataAtomInit.of_checkPhdrBss hparse hload hhdr hcheck) (bupd_intro _))

end LeafCarve

/-! ## 3. `RxWordAt` Certificate Bridge for Trampoline Unreachability -/

/-- Certifies `RxWordAt s0.mem (base + 4*k) w` from `phdrMapsFileSlice ... 5 2 = true` and a
    matching ELF file slice `slice` whose 32-bit little-endian word at byte offset `4*k` is `w`. -/
theorem rxWordAt_of_phdrMapsFileSlice_rx {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff len k : Nat}
    {base : BitVec 64} {w : BitVec 32}
    (hparse : ElfImage.parse elfBytes = .ok img) (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff base len 5 2 = true)
    (hal : base.toNat % 4 = 0) (hk : 4 * k + 4 ≤ len)
    (hw : Arm64.word32OfBytesLE slice (4 * k) = w) :
    RxWordAt s0.mem (base + BitVec.ofNat 64 (4 * k)) w := by
  obtain ⟨hbrk_le, hlen_eq, _, hcells⟩ :=
    phdrMapsFileSlice_rx_sound hparse hload hhdr hslice hphdr
  have hbrk_lt : img.brkStart.toNat < 2 ^ 64 := img.brkStart.isLt
  have hpc_toNat : (base + BitVec.ofNat 64 (4 * k)).toNat = base.toNat + 4 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 4 * k < 2 ^ 64)]
  have haddr : ∀ j < 4, (base + BitVec.ofNat 64 (4 * k)) + BitVec.ofNat 64 j =
      base + BitVec.ofNat 64 (4 * k + j) := fun j hj => by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 4 * k + j < 2 ^ 64)]
  have hread : ∀ j (hj : j < 4),
      s0.mem.read8 (base + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 j) =
        slice.getD (4 * k + j) 0#8 := fun j hj => by
    rw [haddr j hj, (hcells (4 * k + j) (by omega)).2.2]
    simp [List.getD, List.getElem?_eq_getElem (by omega : 4 * k + j < slice.length)]
  refine ⟨by omega, fun j hj => by rw [haddr j hj]; exact (hcells (4 * k + j) (by omega)).1, ?_⟩
  unfold Mem.read32
  have h0 := hread 0 (by decide); have h1 := hread 1 (by decide)
  have h2 := hread 2 (by decide); have h3 := hread 3 (by decide)
  dsimp only at h0 h1 h2 h3 ⊢; rw [h0, h1, h2, h3]; simpa [Arm64.word32OfBytesLE] using hw

/-! ## 4. Stripped-Execute Term Elaborators (Mirrors `StaticCarve` with `[lo, hi)` Filter) -/

meta section

open Lean Elab Meta

private inductive StripAtomKind where
  | rawRoSlice (fileOff : Nat) (sliceConst phdrThm : Name)
  | rawRelroSlice (fileOff : Nat) (sliceConst phdrThm : Name)
  | codeSlice (fileOff : Nat) (atomConst sliceConst sliceThm : Name)
  | codePhdrAndRealizes (fileOff : Nat) (atomConst sliceConst phdrThm realizesThm : Name)
  | roDataSlice (fileOff : Nat) (atomConst sliceConst sliceThm : Name)
  | relroDataAtom (fileOff : Nat) (atomConst sliceConst phdrThm realizesThm : Name)
  | gotSlot (fileOff : Nat) (isRw : Bool) (targetExpr : Expr) (sliceConst phdrThm bytesThm : Name)
  | rwDataAtom (fileOff : Nat) (atomConst sliceConst phdrThm realizesThm : Name)
  | bssDataAtom (atomConst bssThm : Name)
  | bssInFileSlice (fileOff : Nat) (atomConst sliceConst phdrThm realizesThm : Name)
  deriving Inhabited

private structure StripEntry where
  vaddrNat : Nat
  vaddrExpr : Expr
  size : Nat
  kind : StripAtomKind
  deriving Inhabited

private structure StripConfig where
  placementConst : Name
  hdrBytesConst : Name
  ePhnum : Nat
  entries : Array StripEntry

private structure StripSliceReq where
  fileOff : Nat
  size : Nat
  sliceConst : Name
  entryIdx : Nat
  deriving Inhabited

private inductive StripSliceTree where
  | leaf (req : StripSliceReq) (treeExpr : Expr)
  | node (l r : StripSliceTree) (treeExpr : Expr)
  deriving Inhabited

private def StripSliceTree.treeExpr : StripSliceTree → Expr
  | .leaf _ e | .node _ _ e => e

private def decNat (e : Expr) : MetaM Nat := do
  if let some n := e.rawNatLit? then return n
  if let some n ← Lean.Meta.evalNat e then return n
  let ew ← whnf e
  if let some n := ew.rawNatLit? then return n
  if let some n ← Lean.Meta.evalNat ew then return n
  throwError "strip_exec_carve: expected concrete Nat, got:\n  {e}"

private def decString (e : Expr) : MetaM String := do
  if let .lit (.strVal s) ← whnf e then return s
  throwError "strip_exec_carve: expected concrete String, got:\n  {e}"

private def decBool (e : Expr) : MetaM Bool := do
  let ew ← whnf e
  if ew.isConstOf ``Bool.true then return true
  if ew.isConstOf ``Bool.false then return false
  throwError "strip_exec_carve: expected concrete Bool, got:\n  {e}"

private partial def decName (e : Expr) : MetaM Name := do
  if let some n := e.name? then return n
  let ew ← whnf e
  if let some n := ew.name? then return n
  let fn := ew.getAppFn; let args := ew.getAppArgs
  if fn.isConstOf ``Name.anonymous then return .anonymous
  if fn.isConstOf ``Name.str && args.size == 2 then
    return Name.str (← decName args[0]!) (← decString args[1]!)
  if fn.isConstOf ``Name.num && args.size == 2 then
    return Name.num (← decName args[0]!) (← decNat args[1]!)
  throwError "strip_exec_carve: expected concrete Name, got:\n  {e}"

private partial def decList {α : Type} (f : Expr → MetaM α) (e : Expr) : MetaM (Array α) := do
  let mut cur := e; let mut acc : Array α := #[]
  while true do
    let cw ← whnf cur
    if cw.isAppOfArity ``List.nil 1 then return acc
    else if cw.isAppOfArity ``List.cons 3 then
      let args := cw.getAppArgs; acc := acc.push (← f args[1]!); cur := args[2]!
    else throwError "strip_exec_carve: expected concrete List, got:\n  {cw}"
  return acc

private def decAtomKind (e : Expr) : MetaM StripAtomKind := do
  let ew ← whnf e; let fn := ew.getAppFn; let args := ew.getAppArgs
  let dNat (i : Nat) := decNat args[i]!; let dNm (i : Nat) := decName args[i]!
  match fn.constName?, args.size with
  | some ``AtomSep.ObjLink.StaticAtomKind.rawRoSlice, 3 =>
    return .rawRoSlice (← dNat 0) (← dNm 1) (← dNm 2)
  | some ``AtomSep.ObjLink.StaticAtomKind.rawRelroSlice, 3 =>
    return .rawRelroSlice (← dNat 0) (← dNm 1) (← dNm 2)
  | some ``AtomSep.ObjLink.StaticAtomKind.codeSlice, 4 =>
    return .codeSlice (← dNat 0) (← dNm 1) (← dNm 2) (← dNm 3)
  | some ``AtomSep.ObjLink.StaticAtomKind.codePhdrAndRealizes, 5 =>
    return .codePhdrAndRealizes (← dNat 0) (← dNm 1) (← dNm 2) (← dNm 3) (← dNm 4)
  | some ``AtomSep.ObjLink.StaticAtomKind.roDataSlice, 4 =>
    return .roDataSlice (← dNat 0) (← dNm 1) (← dNm 2) (← dNm 3)
  | some ``AtomSep.ObjLink.StaticAtomKind.relroDataAtom, 5 =>
    return .relroDataAtom (← dNat 0) (← dNm 1) (← dNm 2) (← dNm 3) (← dNm 4)
  | some ``AtomSep.ObjLink.StaticAtomKind.gotSlot, 6 =>
    return .gotSlot (← dNat 0) (← decBool args[1]!) args[2]! (← dNm 3) (← dNm 4) (← dNm 5)
  | some ``AtomSep.ObjLink.StaticAtomKind.rwDataAtom, 5 =>
    return .rwDataAtom (← dNat 0) (← dNm 1) (← dNm 2) (← dNm 3) (← dNm 4)
  | some ``AtomSep.ObjLink.StaticAtomKind.bssDataAtom, 2 =>
    return .bssDataAtom (← dNm 0) (← dNm 1)
  | some ``AtomSep.ObjLink.StaticAtomKind.bssInFileSlice, 5 =>
    return .bssInFileSlice (← dNat 0) (← dNm 1) (← dNm 2) (← dNm 3) (← dNm 4)
  | _, _ => throwError "strip_exec_carve: unexpected StaticAtomKind:\n  {ew}"

private def decEntry (e : Expr) : MetaM StripEntry := do
  let ew ← whnf e
  if ew.isAppOfArity ``AtomSep.ObjLink.StaticAtomEntry.mk 3 then
    let args := ew.getAppArgs
    let vNat ← decNat (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) args[0]!)
    let size ← decNat args[1]!
    let kind ← decAtomKind args[2]!
    return { vaddrNat := vNat, vaddrExpr := Arm64.IncludeBytes.bv64Expr vNat, size, kind }
  throwError "strip_exec_carve: expected StaticAtomEntry.mk, got:\n  {ew}"

private def decFilteredConfig (cfgConst : Name) (badLo badHi : Nat) : MetaM StripConfig := do
  let ew ← whnf (mkConst cfgConst)
  if ew.isAppOfArity ``AtomSep.ObjLink.StaticElfConfig.mk 9 then
    let args := ew.getAppArgs
    let arrW ← whnf args[8]!
    unless arrW.isAppOfArity ``Array.mk 2 do
      throwError "strip_exec_carve: expected concrete Array, got:\n  {arrW}"
    let allEntries ← decList decEntry arrW.appArg!
    let kept := allEntries.filter fun e => !(e.vaddrNat < badHi && badLo < e.vaddrNat + e.size)
    let placementConst ← decName args[0]!
    let hdrBytesConst ← decName args[1]!
    let ePhnum ← decNat args[5]!
    return { placementConst, hdrBytesConst, ePhnum, entries := kept }
  throwError "strip_exec_carve: expected StaticElfConfig.mk from `{cfgConst}`"

private def mkReflBoolTrue : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

private def mkReflBv64 (e : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp (mkConst ``BitVec) (mkNatLit 64)) e

private def mkReflNat (e : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) e

private inductive StripTree (α : Type) where
  | pers (prop persInst : Expr) (val : α)
  | rw (prop : Expr) (val : α)
  | both (persProp persInst rwProp : Expr) (val : α)
  deriving Inhabited

private def stripEntryLeaf {α : Type} (plExpr : Expr) (entry : StripEntry) (val : α) :
    StripTree α :=
  match entry.kind with
  | .rawRoSlice _ s _ | .rawRelroSlice _ s _ =>
    let sliceE := mkConst s
    .pers (mkApp3 (mkConst ``AtomSep.ptsTo) entry.vaddrExpr (mkConst ``AtomSep.Dfrac.discarded) sliceE)
      (mkApp2 (mkConst ``AtomSep.sepPersistent_ptsTo_discarded) entry.vaddrExpr sliceE) val
  | .codeSlice _ a _ _ | .codePhdrAndRealizes _ a _ _ _ =>
    let atomE := mkConst a
    .pers (mkApp2 (mkConst ``AtomSep.ObjLink.CodeAtomLoaded) atomE plExpr)
      (mkApp2 (mkConst ``AtomSep.ObjLink.instSepPersistentCodeAtomLoaded) atomE plExpr) val
  | .roDataSlice _ a _ _ | .relroDataAtom _ a _ _ _ =>
    let atomE := mkConst a
    .pers (mkApp2 (mkConst ``AtomSep.ObjLink.RODataAtomLoaded) atomE plExpr)
      (mkApp2 (mkConst ``AtomSep.ObjLink.instSepPersistentRODataAtomLoaded) atomE plExpr) val
  | .gotSlot _ _ tgtE _ _ _ =>
    .pers (mkApp2 (mkConst ``AtomSep.ObjLink.GotSlotFrozen) plExpr tgtE)
      (mkApp2 (mkConst ``AtomSep.ObjLink.instSepPersistentGotSlotFrozen) plExpr tgtE) val
  | .rwDataAtom _ a _ _ _ =>
    .rw (mkApp2 (mkConst ``AtomSep.ObjLink.RWDataAtomInit) (mkConst a) plExpr) val
  | .bssDataAtom a _ | .bssInFileSlice _ a _ _ _ =>
    .rw (mkApp2 (mkConst ``AtomSep.ObjLink.BssDataAtomInit) (mkConst a) plExpr) val

private partial def buildStripTree {α : Type} [Inhabited α] (entries : Array StripEntry)
    (leaf : Nat → Nat → Nat → StripEntry → StripTree α)
    (comb : Nat → Nat → Nat → Name → Array Expr → α → α → α)
    (l r lo hi : Nat) : StripTree α :=
  if r - l ≤ 1 then leaf l lo hi entries[l]!
  else
    let mid := l + (r - l) / 2; let cut := entries[mid]!.vaddrNat
    let left := buildStripTree entries leaf comb l mid lo cut
    let right := buildStripTree entries leaf comb mid r cut hi
    let mkSep p1 p2 := mkApp2 (mkConst ``AtomSep.sepConj) p1 p2
    let mkPers p1 p2 i1 i2 := mkApp4 (mkConst ``AtomSep.sepPersistent_sepConj) p1 p2 i1 i2
    let m := comb lo cut hi
    match left, right with
    | .pers p1 i1 hl, .pers p2 i2 hr =>
      .pers (mkSep p1 p2) (mkPers p1 p2 i1 i2) (m ``AtomSep.Process.carve_merge_adj #[p1, p2] hl hr)
    | .rw w1 hl, .rw w2 hr =>
      .rw (mkSep w1 w2) (m ``AtomSep.Process.carve_merge_adj #[w1, w2] hl hr)
    | .pers p1 i1 hl, .rw w2 hr =>
      .both p1 i1 w2 (m ``AtomSep.Process.carve_merge_adj #[p1, w2] hl hr)
    | .rw w1 hl, .pers p2 i2 hr =>
      .both p2 i2 w1 (m ``AtomSep.Process.carve_merge_wp #[w1, p2] hl hr)
    | .pers p1 i1 hl, .both p2 i2 w2 hr =>
      .both (mkSep p1 p2) (mkPers p1 p2 i1 i2) w2 (m ``AtomSep.Process.carve_merge_pb #[p1, p2, w2] hl hr)
    | .both p1 i1 w1 hl, .pers p2 i2 hr =>
      .both (mkSep p1 p2) (mkPers p1 p2 i1 i2) w1 (m ``AtomSep.Process.carve_merge_bp #[p1, w1, p2] hl hr)
    | .rw w1 hl, .both p2 i2 w2 hr =>
      .both p2 i2 (mkSep w1 w2) (m ``AtomSep.Process.carve_merge_wb #[w1, p2, w2] hl hr)
    | .both p1 i1 w1 hl, .rw w2 hr =>
      .both p1 i1 (mkSep w1 w2) (m ``AtomSep.Process.carve_merge_bw #[p1, w1, w2] hl hr)
    | .both p1 i1 w1 hl, .both p2 i2 w2 hr =>
      .both (mkSep p1 p2) (mkPers p1 p2 i1 i2) (mkSep w1 w2)
        (m ``AtomSep.Process.carve_merge_bb #[p1, w1, p2, w2] hl hr)

private def stripEntryFileSlice? (entry : StripEntry) : Option (Nat × Name × Nat) :=
  match entry.kind with
  | .rawRoSlice off s _ | .rawRelroSlice off s _
  | .codeSlice off _ s _ | .codePhdrAndRealizes off _ s _ _
  | .roDataSlice off _ s _ | .relroDataAtom off _ s _ _
  | .rwDataAtom off _ s _ _ | .bssInFileSlice off _ s _ _ => some (off, s, entry.size)
  | .gotSlot off _ _ s _ _ => some (off, s, 8)
  | .bssDataAtom _ _ => none

private def buildStripSliceRuns (entries : Array StripEntry) : Array (Array StripSliceReq) := Id.run do
  let mut reqs : Array StripSliceReq := #[]
  for idx in [0:entries.size] do
    if let some (off, s, sz) := stripEntryFileSlice? entries[idx]! then
      reqs := reqs.push { fileOff := off, size := sz, sliceConst := s, entryIdx := idx }
  let sorted := reqs.qsort fun a b =>
    a.fileOff < b.fileOff ||
    (a.fileOff == b.fileOff && (a.size < b.size || (a.size == b.size && a.entryIdx < b.entryIdx)))
  let mut remaining := sorted; let mut runs : Array (Array StripSliceReq) := #[]
  while !remaining.isEmpty do
    let mut curRun : Array StripSliceReq := #[]; let mut leftover : Array StripSliceReq := #[]
    let mut curEnd : Nat := 0
    for item in remaining do
      if curRun.isEmpty || curEnd ≤ item.fileOff then
        curRun := curRun.push item; curEnd := item.fileOff + item.size
      else leftover := leftover.push item
    runs := runs.push curRun; remaining := leftover
  return runs

private partial def buildStripSliceTree (run : Array StripSliceReq) (lo hi : Nat) : StripSliceTree :=
  if hi - lo ≤ 1 then
    let req := run[lo]!
    .leaf req (mkApp3 (mkConst ``AtomSep.Process.SliceTree.leaf)
      (mkNatLit req.fileOff) (mkNatLit req.size) (mkConst req.sliceConst))
  else
    let mid := lo + (hi - lo) / 2
    let l := buildStripSliceTree run lo mid; let r := buildStripSliceTree run mid hi
    .node l r (mkApp2 (mkConst ``AtomSep.Process.SliceTree.node) l.treeExpr r.treeExpr)

private partial def collectStripSliceProofs (elfBytesE : Expr) (t : StripSliceTree) (curPrf : Expr)
    (acc : Std.HashMap Nat (Expr × Expr)) : Std.HashMap Nat (Expr × Expr) :=
  match t with
  | .leaf req _ =>
    let offE := mkNatLit req.fileOff; let szE := mkNatLit req.size
    let sliceE := mkConst req.sliceConst
    acc.insert req.entryIdx
      (mkApp5 (mkConst ``AtomSep.Process.AllSlicesMatch.leaf_len) elfBytesE offE szE sliceE curPrf,
       mkApp5 (mkConst ``AtomSep.Process.AllSlicesMatch.leaf_eq) elfBytesE offE szE sliceE curPrf)
  | .node l r _ =>
    let pL := mkApp4 (mkConst ``AtomSep.Process.AllSlicesMatch.left) elfBytesE l.treeExpr r.treeExpr curPrf
    let pR := mkApp4 (mkConst ``AtomSep.Process.AllSlicesMatch.right) elfBytesE l.treeExpr r.treeExpr curPrf
    collectStripSliceProofs elfBytesE r pR (collectStripSliceProofs elfBytesE l pL acc)

private def buildStripCarveLeaf (cfg : StripConfig) (sliceMap : Std.HashMap Nat (Expr × Expr))
    (badLoE badHiE elfBytesE hdrEqE imgE inputsE s0E hparseE hloadE : Expr)
    (idx lo hi : Nat) (entry : StripEntry) : StripTree Expr :=
  let plE := mkConst cfg.placementConst; let hdrE := mkConst cfg.hdrBytesConst
  let szE := mkNatLit entry.size; let vE := entry.vaddrExpr; let eqT := mkReflBoolTrue
  let reflV := mkReflBv64 vE; let reflSz := mkReflNat szE
  let pre := #[elfBytesE, imgE, inputsE, s0E, hdrE, badLoE, badHiE, mkNatLit cfg.ePhnum,
    mkNatLit lo, mkNatLit hi, vE, hparseE, hloadE, hdrEqE, eqT, eqT]
  let slPre (s : Name) (off : Nat) := pre ++ #[mkConst s, mkNatLit off, szE, eqT, sliceMap[idx]!.2]
  let atPre (s : Name) (off : Nat) (a : Name) := slPre s off ++ #[mkConst a, plE]
  let prf := match entry.kind with
    | .rawRoSlice off s phdrThm =>
      mkAppN (mkConst ``carve_leaf_rawRoSlice_stripExec) (slPre s off ++ #[mkConst phdrThm])
    | .rawRelroSlice off s phdrThm =>
      mkAppN (mkConst ``carve_leaf_rawRelroSlice_stripExec) (slPre s off ++ #[mkConst phdrThm])
    | .codeSlice off a s sliceThm =>
      mkAppN (mkConst ``carve_leaf_codeSlice_stripExec)
        (atPre s off a ++ #[eqT, reflV, sliceMap[idx]!.1, mkConst sliceThm])
    | .codePhdrAndRealizes off a s phdrThm realThm =>
      mkAppN (mkConst ``carve_leaf_codePhdrAndRealizes_stripExec)
        (atPre s off a ++ #[eqT, reflV, sliceMap[idx]!.1, mkConst phdrThm, mkConst realThm])
    | .roDataSlice off a s sliceThm =>
      mkAppN (mkConst ``carve_leaf_roDataSlice_stripExec)
        (atPre s off a ++ #[reflV, reflSz, mkConst sliceThm])
    | .relroDataAtom off a s phdrThm realThm =>
      mkAppN (mkConst ``carve_leaf_relroDataAtom_stripExec)
        (atPre s off a ++ #[reflV, reflSz, mkConst phdrThm, mkConst realThm])
    | .gotSlot off isRw tgtE s phdrThm bytesThm =>
      let thm := if isRw then ``carve_leaf_gotSlot_rw_stripExec else ``carve_leaf_gotSlot_ro_stripExec
      mkAppN (mkConst thm)
        (pre ++ #[mkConst s, mkNatLit off, plE, tgtE, eqT, reflV, sliceMap[idx]!.2,
          mkConst bytesThm, mkConst phdrThm])
    | .rwDataAtom off a s phdrThm realThm =>
      mkAppN (mkConst ``carve_leaf_rwDataAtom_stripExec)
        (atPre s off a ++ #[reflV, reflSz, mkConst phdrThm, mkConst realThm])
    | .bssDataAtom a bssThm =>
      mkAppN (mkConst ``carve_leaf_bssDataAtom_stripExec)
        (pre ++ #[szE, mkConst a, plE, eqT, reflV, reflSz, mkConst bssThm])
    | .bssInFileSlice off a s phdrThm realThm =>
      mkAppN (mkConst ``carve_leaf_bssInFileSlice_stripExec)
        (atPre s off a ++ #[reflV, reflSz, mkConst phdrThm, mkConst realThm, eqT])
  stripEntryLeaf plE entry prf

syntax (name := stripExecSliceTreeTerm)
  "__strip_exec_slice_tree% " num ppSpace ident ppSpace num ppSpace num : term

@[term_elab stripExecSliceTreeTerm]
def elabStripExecSliceTreeTerm : Term.TermElab := fun stx _ => do
  match stx with
  | `(__strip_exec_slice_tree% $idxNum:num $cfgId:ident $loNum:num $hiNum:num) =>
    let cfg ← decFilteredConfig (← realizeGlobalConstNoOverload cfgId) loNum.getNat hiNum.getNat
    let run := (buildStripSliceRuns cfg.entries)[idxNum.getNat]!
    return (buildStripSliceTree run 0 run.size).treeExpr
  | _ => throwUnsupportedSyntax

syntax (name := stripExecPropTerm)
  "__strip_exec_carve_prop% " num ppSpace ident ppSpace num ppSpace num : term

@[term_elab stripExecPropTerm]
def elabStripExecPropTerm : Term.TermElab := fun stx _ => do
  match stx with
  | `(__strip_exec_carve_prop% $kindNum:num $cfgId:ident $loNum:num $hiNum:num) =>
    let cfg ← decFilteredConfig (← realizeGlobalConstNoOverload cfgId) loNum.getNat hiNum.getNat
    let empE := mkConst ``AtomSep.emp; let empPers := mkConst ``AtomSep.sepPersistent_emp
    let plE := mkConst cfg.placementConst
    let (loadedE, persE, writableE) :=
      if cfg.entries.isEmpty then (empE, empPers, empE)
      else match buildStripTree cfg.entries (fun _ _ _ e => stripEntryLeaf plE e ())
          (fun _ _ _ _ _ _ _ => ()) 0 cfg.entries.size 0 0 with
        | .both p inst w _ => (p, inst, w)
        | .pers p inst _ => (p, inst, empE)
        | .rw w _ => (empE, empPers, w)
    match kindNum.getNat with | 0 => return loadedE | 1 => return persE | _ => return writableE
  | _ => throwUnsupportedSyntax

syntax (name := stripExecProofTerm)
  "__strip_exec_carve_proof% " ident ppSpace ident ppSpace num ppSpace num ppSpace
    ident ppSpace ident ppSpace ident ppSpace ident ppSpace ident ppSpace ident ppSpace ident : term

@[term_elab stripExecProofTerm]
def elabStripExecProofTerm : Term.TermElab := fun stx _ => do
  match stx with
  | `(__strip_exec_carve_proof% $matchId:ident $cfgId:ident $loNum:num $hiNum:num
        $elfBytesT:ident $hdrEqT:ident $imgT:ident $inputsT:ident $s0T:ident
        $hparseT:ident $hloadT:ident) =>
    let badLo := loNum.getNat; let badHi := hiNum.getNat
    let cfg ← decFilteredConfig (← realizeGlobalConstNoOverload cfgId) badLo badHi
    let el (t : Ident) := Term.elabTerm t none
    let elfBytesE ← el elfBytesT; let hdrEqE ← el hdrEqT; let imgE ← el imgT
    let inputsE ← el inputsT; let s0E ← el s0T; let hparseE ← el hparseT
    let hloadE ← el hloadT; let matchE ← el matchId
    let runs := buildStripSliceRuns cfg.entries
    if runs.size != 1 then
      throwError "strip_exec_carve: expected 1 slice run, got {runs.size}"
    let run := runs[0]!
    let sliceMap := collectStripSliceProofs elfBytesE (buildStripSliceTree run 0 run.size) matchE {}
    let badLoE := mkNatLit badLo; let badHiE := mkNatLit badHi
    let s0MemE := mkApp3 (mkConst ``Arm64.CpuState.mem)
      (mkConst ``Arm64.LinuxOsState) (mkConst ``Arm64.LinuxVmMeta) s0E
    let stripMemE := mkApp2 (mkConst ``stripExecMem)
      (mkApp2 (mkConst ``inRange) badLoE badHiE) s0MemE
    let boundE := mkConst ``Arm64.Process.STACK_BASE_MIN
    if cfg.entries.isEmpty then
      return mkApp2 (mkConst ``AtomSep.Process.carve_root_empty) stripMemE boundE
    let eqT := mkReflBoolTrue
    let root := buildStripTree cfg.entries
      (buildStripCarveLeaf cfg sliceMap badLoE badHiE elfBytesE hdrEqE imgE inputsE s0E hparseE hloadE)
      (fun lo cut hi thm ps hl hr =>
        mkAppN (mkConst thm) (#[stripMemE, mkNatLit lo, mkNatLit cut, mkNatLit hi] ++ ps ++ #[eqT, eqT, hl, hr]))
      0 cfg.entries.size 0 Arm64.Process.STACK_BASE_MIN
    match root with
    | .both p _ w prf =>
      return mkAppN (mkConst ``AtomSep.Process.carve_root_both) #[stripMemE, boundE, p, w, prf]
    | .pers p _ prf =>
      return mkAppN (mkConst ``AtomSep.Process.carve_root_pers) #[stripMemE, boundE, p, prf]
    | .rw w prf =>
      return mkAppN (mkConst ``AtomSep.Process.carve_root_rw) #[stripMemE, boundE, w, prf]
  | _ => throwUnsupportedSyntax

end

end BugInjection.Proofs.Computational.Tier1b.StripExecCarve
