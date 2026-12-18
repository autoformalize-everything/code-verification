/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttB -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttLoops -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper

/-!
# Full `InvNTT(w)` Hardware Block `[0x1e54 .. 0x37e4]` (`Decaps768InvNttW`)

Assembles pre-Stage-1 setup (`+0x1e54..+0x1e84`), `step_stage1_w` (`+0x1e84..+0x1ef4`),
inter-Stage setup (`+0x1ef4..+0x1f28`), `step_stage2_w` (`+0x1f28..+0x1f80`), and an 8-slice
`AutoFastNttStepper` Stages 3–7 + Barrett sweep (`+0x1f80..+0x37e4`) into a clean `Poly16`-level
`neonInvNttMontgomery16` contract (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttW

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails MachineRegs Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded RelocSite)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc (
  subRelId subAtomRel shiftPlSub codeAtomLoaded_subslice
)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
  libcrux_ml_kem_cst16_off3f0Atom libcrux_ml_kem_cst16_off400Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly16 neonInvNttStage16 neonInvNttMontgomery16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 dup8x16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (scratchSlot)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom decapsulateNeonAtom_len zetasAtom decapsRodata16Ids
  Decaps768Placement Decaps768LoadedCtx Decaps768RodataCtx Decaps768RodataMisc16Ctx
  reaches_with_subCtx vec32ToBytes poly16ToBytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttB (
  hwStage2_eq_polyVec128 natVecSlots5160 ptsTo_poly16_eq_st0_5160 stOut_5160_eq_ptsTo_poly16
  unpack_scratchSlot with_subAtom_h align_regs resolve_atom_248 resolve_atom_124
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttLoops (
  hwStage1Vecs hwStage1Vecs_pair hwStage2Vecs hwStage2Vecs_pair
  stage1Mask16 stage1Regs step_stage1_w stage2Mask7 stage2Regs step_stage2_w
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure (st0 stOut)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (
  with_sub_front drop_sub_front bind_regs2
)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper (
  sub_pc_adv_gen sub_pc_enter_gen
)

private theorem rodata16_align_bound {pl : LinkPlacement} (hpl : Decaps768Placement pl)
    (id : AtomId) (hmem : id ∈ decapsRodata16Ids := by decide) :
    (pl.atomAddr id).toNat % 16 = 0 ∧ (pl.atomAddr id).toNat + 16 ≤ 2 ^ 64 :=
  of_decide_eq_true (List.all_eq_true.mp hpl.rodata16_ok id hmem)

private theorem drop_discarded {onExit : ProcessOutcome → Prop} {pc a : BitVec 64}
    {bs : List (BitVec 8)} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hpull : P ⊢ ptsTo a .discarded bs ∗ R)
    (hcont : Reaches onExit pc R post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hpull (AtomSep.sepConj_elim_right _ R)) hcont

private theorem roData_off3f0 (pl0 : LinkPlacement) :
    RODataAtomLoaded libcrux_ml_kem_cst16_off3f0Atom pl0 ⊢
      RODataAtomLoaded libcrux_ml_kem_cst16_off3f0Atom pl0 ∗
        ptsTo (pl0.atomAddr libcrux_ml_kem_cst16_off3f0Atom.id) .discarded (leBytes128 stage1Mask16) := by
  conv => lhs; rw [AtomSep.pers_dup (RODataAtomLoaded libcrux_ml_kem_cst16_off3f0Atom pl0)]
  have hex := AtomSep.ObjLink.roDataAtomLoaded_extract_slice
    (atom := libcrux_ml_kem_cst16_off3f0Atom) (pl := pl0) (off := 0) (len := 16) (by decide) rfl rfl
  rw [BitVec.add_zero] at hex
  exact AtomSep.sepConj_mono_right _ hex

private theorem roData_off400 (pl0 : LinkPlacement) :
    RODataAtomLoaded libcrux_ml_kem_cst16_off400Atom pl0 ⊢
      RODataAtomLoaded libcrux_ml_kem_cst16_off400Atom pl0 ∗
        ptsTo (pl0.atomAddr libcrux_ml_kem_cst16_off400Atom.id) .discarded (leBytes128 stage2Mask7) := by
  conv => lhs; rw [AtomSep.pers_dup (RODataAtomLoaded libcrux_ml_kem_cst16_off400Atom pl0)]
  have hex := AtomSep.ObjLink.roDataAtomLoaded_extract_slice
    (atom := libcrux_ml_kem_cst16_off400Atom) (pl := pl0) (off := 0) (len := 16) (by decide) rfl rfl
  rw [BitVec.add_zero] at hex
  exact AtomSep.sepConj_mono_right _ hex

@[expose] def invNttScratch7 (sp : BitVec 64) : SepProp :=
  scratchSlot (sp + 0x8e0#64) ∗
  scratchSlot (sp + 0x8f0#64) ∗
  scratchSlot (sp + 0x900#64) ∗
  scratchSlot (sp + 0x910#64) ∗
  scratchSlot (sp + 0x920#64) ∗
  scratchSlot (sp + 0x930#64) ∗
  scratchSlot (sp + 0x940#64)

@[expose] def invNttWExitRegs (rb0 rbS : MachineRegs) (sp x23Val : BitVec 64) : MachineRegs :=
  { rb0 with
    sp := sp
    x0 := sp + 0x2ed0#64
    x1 := sp + 0x5160#64
    x2 := 0x200#64
    x8 := 64778#64
    x9 := 573#64
    x10 := sp + 0x5160#64
    x11 := rbS.x11
    x12 := 62209#64
    x13 := 3329#64
    x14 := rbS.x14
    x19 := sp + 0x2ed0#64
    x23 := x23Val
    pstate := rbS.pstate
    fpsr := rbS.fpsr
    simd := rbS.simd }

private theorem fast_slice_eq {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true) :
    sub = (xs.drop start).take len := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

private def wAllWin : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1e54 0x1990

private theorem wAllWin_eq :
    wAllWin = (decapsulateNeonAtom.bytes.drop 0x1e54).take 0x1990 :=
  fast_slice_eq rfl rfl

private theorem wWin_slice_eq {sub : List (BitVec 8)} {start len : Nat}
    (hge : 0x1e54 ≤ start := by decide)
    (hbnd : start - 0x1e54 + len ≤ 0x1990 := by decide)
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub
      (AtomSep.Process.fastDropBytes (start - 0x1e54) wAllWin)).isSome = true := by rfl) :
    sub = (decapsulateNeonAtom.bytes.drop start).take len := by
  have hsub := fast_slice_eq (xs := wAllWin) (start := start - 0x1e54) (len := len) hlen hm
  rw [wAllWin_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega), show 0x1e54 + (start - 0x1e54) = start by omega] at hsub
  exact hsub

private theorem with_subRel_h {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    {idx start len endOff : Nat} {bs : List (BitVec 8)} {rels : List RelocSite}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hSub : CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtomRel idx bs rels) (shiftPlSub pl0 (subRelId idx) decapsulateNeonAtom.id start))
    (hend : start + len = endOff)
    (hstep :
      let plSub := shiftPlSub pl0 (subRelId idx) decapsulateNeonAtom.id start
      (∀ (P Q : SepProp),
        (P ⊢ CodeAtomLoaded (subAtomRel idx bs rels) plSub ∗ CodeAtomLoaded decapsulateNeonAtom pl0 ∗ Q) →
        Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 endOff)
          (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ Q) post →
        Reaches onExit (plSub.atomAddr (subAtomRel idx bs rels).id + BitVec.ofNat 64 len) P post) →
      Reaches onExit (plSub.atomAddr (subAtomRel idx bs rels).id + 0#64)
        (CodeAtomLoaded (subAtomRel idx bs rels) plSub ∗ CodeAtomLoaded decapsulateNeonAtom pl0 ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ R) post := by
  let plSub := shiftPlSub pl0 (subRelId idx) decapsulateNeonAtom.id start
  have hpc0 : pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start =
      plSub.atomAddr (subAtomRel idx bs rels).id + 0#64 := by
    simp only [plSub, subAtomRel, shiftPlSub, beq_self_eq_true, ↓reduceIte, BitVec.add_zero]
  have hpc1 : plSub.atomAddr (subAtomRel idx bs rels).id + BitVec.ofNat 64 len =
      pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 endOff := by
    simp only [plSub, subAtomRel, shiftPlSub, beq_self_eq_true, ↓reduceIte]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hend]
  rw [hpc0]
  have hdup : CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtomRel idx bs rels) plSub ∗ CodeAtomLoaded decapsulateNeonAtom pl0 :=
    AtomSep.extract_pers hSub
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left R hdup |>.trans (by sep_perm)) (hstep fun P Q hP hCont => ?_)
  rw [hpc1]
  exact Reaches.mono_pre (hP.trans (AtomSep.sepConj_elim_right _ _)) hCont

private def wPre1TailBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1e6c 0x18
private def wInter1Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1ef4 0x08
private def wInter3Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1f0c 0x0c
private def wInter4Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1f20 0x08

private theorem wPre1Tail_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtom 305 wPre1TailBytes) (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x1e6c#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x18) wWin_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)
private theorem wInter1_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtom 309 wInter1Bytes) (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x1ef4#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x08) wWin_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)
private theorem wInter3_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtom 319 wInter3Bytes) (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x1f0c#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0c) wWin_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)
private theorem wInter4_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtom 320 wInter4Bytes) (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x1f20#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x08) wWin_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)

private def wReloc1e54Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1e54 0x10
private def wReloc1e54Relocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1e54 0x10
private theorem wReloc1e54_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtomRel 672 wReloc1e54Bytes wReloc1e54Relocs)
        (shiftPlSub pl0 (subRelId 672) decapsulateNeonAtom.id 0x1e54) :=
  codeAtomLoaded_subslice (idx := 672) (start := 0x1e54) (len := 0x10)
    wWin_slice_eq rfl (by decide) (by decide) (by decide)
    (by rw [decapsulateNeonAtom_len]; omega) (by decide) (by decide) (by decide) (by decide)

private def wReloc1e64Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1e64 0x08
private def wReloc1e64Relocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1e64 0x08
private theorem wReloc1e64_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtomRel 673 wReloc1e64Bytes wReloc1e64Relocs)
        (shiftPlSub pl0 (subRelId 673) decapsulateNeonAtom.id 0x1e64) :=
  codeAtomLoaded_subslice (idx := 673) (start := 0x1e64) (len := 0x08)
    wWin_slice_eq rfl (by decide) (by decide) (by decide)
    (by rw [decapsulateNeonAtom_len]; omega) (by decide) (by decide) (by decide) (by decide)

private def wReloc1efcBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1efc 0x10
private def wReloc1efcRelocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1efc 0x10
private theorem wReloc1efc_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtomRel 674 wReloc1efcBytes wReloc1efcRelocs)
        (shiftPlSub pl0 (subRelId 674) decapsulateNeonAtom.id 0x1efc) :=
  codeAtomLoaded_subslice (idx := 674) (start := 0x1efc) (len := 0x10)
    wWin_slice_eq rfl (by decide) (by decide) (by decide)
    (by rw [decapsulateNeonAtom_len]; omega) (by decide) (by decide) (by decide) (by decide)

private def wReloc1f18Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1f18 0x08
private def wReloc1f18Relocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1f18 0x08
private theorem wReloc1f18_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtomRel 675 wReloc1f18Bytes wReloc1f18Relocs)
        (shiftPlSub pl0 (subRelId 675) decapsulateNeonAtom.id 0x1f18) :=
  codeAtomLoaded_subslice (idx := 675) (start := 0x1f18) (len := 0x08)
    wWin_slice_eq rfl (by decide) (by decide) (by decide)
    (by rw [decapsulateNeonAtom_len]; omega) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_reloc_1e54 {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : ∀ x11' : BitVec 64,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1e64#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          RODataAtomLoaded libcrux_ml_kem_cst16_off3f0Atom pl0 ∗
          regsOwn { rb with
            x8 := 0#64, x10 := rb.sp + 0x5000#64, x11 := x11',
            simd := { rb.simd with v16 := stage1Mask16 } } ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1e54#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded libcrux_ml_kem_cst16_off3f0Atom pl0 ∗ regsOwn rb ∗ R) post := by
  have ⟨hal3f0, hbnd3f0⟩ := rodata16_align_bound hpl libcrux_ml_kem_cst16_off3f0Atom.id
  refine Reaches.mono_pre
    (AtomSep.sepConj_mono (Entails.refl _) (AtomSep.sepConj_mono (roData_off3f0 pl0) (Entails.refl _))) ?_
  refine with_subRel_h (idx := 672) (start := 0x1e54) (len := 0x10) (endOff := 0x1e64)
    wReloc1e54_sub rfl fun exitSub => ?_
  have hc_eq : (shiftPlSub pl0 (subRelId 672) decapsulateNeonAtom.id 0x1e54).atomAddr libcrux_ml_kem_cst16_off3f0Atom.id =
      pl0.atomAddr libcrux_ml_kem_cst16_off3f0Atom.id := rfl
  rw [← hc_eq] at hal3f0 hbnd3f0 ⊢
  ntt768_chunk_steps (chunk := 4, latch := false) to 0x10
  rw [hc_eq]
  refine exitSub _ _ (by sep_perm) ?_
  refine drop_discarded (a := pl0.atomAddr libcrux_ml_kem_cst16_off3f0Atom.id)
    (by sep_cancel; exact Entails.refl _) ?_
  exact Reaches.mono_pre (by sep_perm)
    (hNext (Arm64.Obj.pageOf (pl0.atomAddr libcrux_ml_kem_cst16_off3f0Atom.id)))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_reloc_1e64 {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1e6c#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        regsOwn { rb with x9 := pl0.atomAddr zetasAtom.id + 248#64 } ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1e64#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb ∗ R) post := by
  refine with_subRel_h (idx := 673) (start := 0x1e64) (len := 0x08) (endOff := 0x1e6c)
    wReloc1e64_sub rfl fun exitSub => ?_
  have hz_eq : (shiftPlSub pl0 (subRelId 673) decapsulateNeonAtom.id 0x1e64).atomAddr zetasAtom.id =
      pl0.atomAddr zetasAtom.id := rfl
  have hzBnd : ((shiftPlSub pl0 (subRelId 673) decapsulateNeonAtom.id 0x1e64).atomAddr zetasAtom.id).toNat + 256 ≤ 2 ^ 64 := by
    rw [hz_eq]; exact hpl.zetas_bound
  ntt768_chunk_steps (chunk := 4, latch := false) to 0x08
  rw [resolve_atom_248]
  have hz_id : (shiftPlSub pl0 (subRelId 673) decapsulateNeonAtom.id 0x1e64).atomAddr
      LibsignalBinary.Generated.Crypto.lanon_20fd3809e27370e8d94213001821c248_0AtomId =
      pl0.atomAddr zetasAtom.id := rfl
  rw [hz_id]
  refine exitSub _ (regsOwn { rb with x9 := pl0.atomAddr zetasAtom.id + 248#64 } ∗ R) (by sep_perm) ?_
  exact Reaches.mono_pre (by sep_perm) hNext

private theorem step_pre_stage1_w {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb0 : MachineRegs) {sp : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hrbSp : rb0.sp = sp)
    (hNext : Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1e84#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded libcrux_ml_kem_cst16_off3f0Atom pl0 ∗
        regsOwn (stage1Regs rb0 rb0 sp 0#64 (pl0.atomAddr zetasAtom.id + 248#64)) ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1e54#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded libcrux_ml_kem_cst16_off3f0Atom pl0 ∗ regsOwn rb0 ∗ R) post := by
  subst hrbSp
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_reloc_1e54 hpl rb0 fun x11' => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_reloc_1e64 hpl _ ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (with_subAtom_h (len := 0x18) (endOff := 0x1e84) wPre1Tail_sub rfl fun plSub exitSub => ?_)
  ntt768_chunk_steps (chunk := 8, latch := false) to 0x18
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine align_regs (by sep_cancel; exact Entails.refl _) ?_ (by sep_cancel) hNext
  unfold stage1Regs
  have h10 : Add.add (rb0.sp + 0x5000#64) 0x160#64 = rb0.sp + 0x5160#64 := by
    change (rb0.sp + 0x5000#64) + 0x160#64 = _; rw [BitVec.add_assoc]; rfl
  rw [h10]; rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_reloc_1efc {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hx9 : rb.x9 = 62209#64) (hx10 : rb.x10 = 3329#64)
    (hNext : ∀ x11' : BitVec 64,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1f0c#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          RODataAtomLoaded libcrux_ml_kem_cst16_off400Atom pl0 ∗
          regsOwn { rb with
            x11 := x11',
            simd := { rb.simd with
              v0 := dup8x16 62209#16, v1 := dup8x16 3329#16, v7 := stage2Mask7 } } ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1efc#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded libcrux_ml_kem_cst16_off400Atom pl0 ∗ regsOwn rb ∗ R) post := by
  have ⟨hal400, hbnd400⟩ := rodata16_align_bound hpl libcrux_ml_kem_cst16_off400Atom.id
  refine Reaches.mono_pre
    (AtomSep.sepConj_mono (Entails.refl _) (AtomSep.sepConj_mono (roData_off400 pl0) (Entails.refl _))) ?_
  rw [show rb = { rb with x9 := 62209#64, x10 := 3329#64 } by cases rb; subst hx9 hx10; rfl]
  refine with_subRel_h (idx := 674) (start := 0x1efc) (len := 0x10) (endOff := 0x1f0c)
    wReloc1efc_sub rfl fun exitSub => ?_
  have hc_eq : (shiftPlSub pl0 (subRelId 674) decapsulateNeonAtom.id 0x1efc).atomAddr libcrux_ml_kem_cst16_off400Atom.id =
      pl0.atomAddr libcrux_ml_kem_cst16_off400Atom.id := rfl
  rw [← hc_eq] at hal400 hbnd400 ⊢
  ntt768_chunk_steps (chunk := 4, latch := false) to 0x10
  rw [hc_eq]
  refine exitSub _ _ (by sep_perm) ?_
  refine drop_discarded (a := pl0.atomAddr libcrux_ml_kem_cst16_off400Atom.id)
    (by sep_cancel; exact Entails.refl _) ?_
  refine align_regs (by sep_cancel; exact Entails.refl _) ?_ (by sep_cancel)
    (hNext (Arm64.Obj.pageOf (pl0.atomAddr libcrux_ml_kem_cst16_off400Atom.id)))
  cases rb; subst hx9 hx10; rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_reloc_1f18 {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1f20#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        regsOwn { rb with x9 := pl0.atomAddr zetasAtom.id + 124#64 } ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1f18#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb ∗ R) post := by
  refine with_subRel_h (idx := 675) (start := 0x1f18) (len := 0x08) (endOff := 0x1f20)
    wReloc1f18_sub rfl fun exitSub => ?_
  have hz_eq : (shiftPlSub pl0 (subRelId 675) decapsulateNeonAtom.id 0x1f18).atomAddr zetasAtom.id =
      pl0.atomAddr zetasAtom.id := rfl
  have hzBnd : ((shiftPlSub pl0 (subRelId 675) decapsulateNeonAtom.id 0x1f18).atomAddr zetasAtom.id).toNat + 256 ≤ 2 ^ 64 := by
    rw [hz_eq]; exact hpl.zetas_bound
  ntt768_chunk_steps (chunk := 4, latch := false) to 0x08
  rw [resolve_atom_124]
  have hz_id : (shiftPlSub pl0 (subRelId 675) decapsulateNeonAtom.id 0x1f18).atomAddr
      LibsignalBinary.Generated.Crypto.lanon_20fd3809e27370e8d94213001821c248_0AtomId =
      pl0.atomAddr zetasAtom.id := rfl
  rw [hz_id]
  refine exitSub _ (regsOwn { rb with x9 := pl0.atomAddr zetasAtom.id + 124#64 } ∗ R) (by sep_perm) ?_
  exact Reaches.mono_pre (by sep_perm) hNext

private theorem step_inter_stage_w {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb0 rbS1 : MachineRegs) {sp x23Val : BitVec 64} {dq810 : Dfrac}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS1' : MachineRegs,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1f28#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          RODataAtomLoaded libcrux_ml_kem_cst16_off400Atom pl0 ∗
          regsOwn (stage2Regs
            { rb0 with x12 := 62209#64, x13 := 3329#64, x14 := rbS1.x14, x23 := x23Val }
            rbS1' sp 0#64 (pl0.atomAddr zetasAtom.id + 124#64)) ∗
          ptsTo (sp + 0xa0#64) .full libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
          ptsTo (sp + 0x810#64) dq810 (leBytes64 x23Val) ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1ef4#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded libcrux_ml_kem_cst16_off400Atom pl0 ∗
        regsOwn (stage1Regs rb0 rbS1 sp 0x200#64 (pl0.atomAddr zetasAtom.id + 120#64)) ∗
        ptsToUninit (sp + 0xa0#64) 16 ∗
        ptsTo (sp + 0x810#64) dq810 (leBytes64 x23Val) ∗ R) post := by
  unfold stage1Regs
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (with_subAtom_h (len := 0x08) (endOff := 0x1efc) wInter1_sub rfl fun plSub exitSub => ?_)
  ntt768_chunk_steps (chunk := 8, latch := false) to 0x08
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_reloc_1efc hpl _ rfl rfl fun x11' => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (with_subAtom_h (len := 0x0c) (endOff := 0x1f18) wInter3_sub rfl fun plSub exitSub => ?_)
  ntt768_chunk_steps (chunk := 8, latch := false) to 0x0c
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_reloc_1f18 hpl _ ?_)
  refine with_subAtom_h (len := 0x08) (endOff := 0x1f28) wInter4_sub rfl fun plSub exitSub => ?_
  ntt768_chunk_steps (chunk := 8, latch := false) to 0x08
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  have hb3f0 : leBytes128 stage1Mask16 = libcrux_ml_kem_cst16_off3f0Atom.bytes := rfl
  rw [hb3f0]
  refine align_regs (by sep_cancel; exact Entails.refl _) ?_ (by sep_cancel)
    (hNext { rbS1 with x11 := x11', simd := { rbS1.simd with
      v0 := dup8x16 62209#16, v1 := dup8x16 3329#16, v7 := stage2Mask7, v16 := stage1Mask16 } })
  unfold stage2Regs
  have h10 : Add.add (sp + 0x5000#64) 0x160#64 = sp + 0x5160#64 := by
    change (sp + 0x5000#64) + 0x160#64 = _; rw [BitVec.add_assoc]; rfl
  rw [h10]

set_option maxRecDepth 8192 in
private def w37s0 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1f80 0x30c
set_option maxRecDepth 8192 in
private def w37s1 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x228c 0x30c
set_option maxRecDepth 8192 in
private def w37s2 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x2598 0x30c
set_option maxRecDepth 8192 in
private def w37s3 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x28a4 0x30c
set_option maxRecDepth 8192 in
private def w37s4 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x2bb0 0x30c
set_option maxRecDepth 8192 in
private def w37s5 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x2ebc 0x30c
set_option maxRecDepth 8192 in
private def w37s6 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x31c8 0x30c
set_option maxRecDepth 8192 in
private def w37s7 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x34d4 0x310

private theorem cal_w37s0 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8310 w37s0) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x1f80#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8310) (start := 0x1f80) (len := 0x30c) wWin_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)
private theorem cal_w37s1 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8311 w37s1) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x228c#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8311) (start := 0x228c) (len := 0x30c) wWin_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)
private theorem cal_w37s2 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8312 w37s2) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x2598#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8312) (start := 0x2598) (len := 0x30c) wWin_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)
private theorem cal_w37s3 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8313 w37s3) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x28a4#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8313) (start := 0x28a4) (len := 0x30c) wWin_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)
private theorem cal_w37s4 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8314 w37s4) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x2bb0#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8314) (start := 0x2bb0) (len := 0x30c) wWin_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)
private theorem cal_w37s5 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8315 w37s5) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x2ebc#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8315) (start := 0x2ebc) (len := 0x30c) wWin_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)
private theorem cal_w37s6 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8316 w37s6) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x31c8#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8316) (start := 0x31c8) (len := 0x30c) wWin_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)
private theorem cal_w37s7 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8317 w37s7) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x34d4#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8317) (start := 0x34d4) (len := 0x310) wWin_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)

set_option maxHeartbeats 600000 in
set_option maxRecDepth 262144 in
private theorem step_w37 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} {rb : MachineRegs} {p0 p2 : Poly16} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hx10 : rb.x10 = sp + 0x5160#64) (hx12 : rb.x12 = 62209#64) (hx13 : rb.x13 = 3329#64)
    (hv0 : rb.simd.v0 = dup8x16 62209#16) (hv1 : rb.simd.v1 = dup8x16 3329#16)
    (hv7 : rb.simd.v7 = stage2Mask7)
    (hp0 : p0.size = 256)
    (hp2 : p2 = (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true p0).1).1)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x37e4#64)
        (CodeAtomLoaded decapsulateNeonAtom pl ∗
          regsOwn { rb with
            sp := sp, x0 := sp + 0x2ed0#64, x1 := sp + 0x5160#64, x2 := 0x200#64,
            x8 := 64778#64, x9 := 573#64, x10 := sp + 0x5160#64,
            x12 := 62209#64, x13 := 3329#64, x19 := sp + 0x2ed0#64,
            fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          ptsTo (sp + 0x90#64) .full libcrux_ml_kem_cst16_off400Atom.bytes ∗
          ptsTo (sp + 0x8e0#64) .full (leBytes128 (dup8x16 20159#16)) ∗
          ptsToUninit (sp + 0x8f0#64) 64 ∗
          ptsTo (sp + 0x930#64) .full (leBytes128 (dup8x16 3329#16)) ∗
          ptsToUninit (sp + 0x940#64) 16 ∗
          ptsTo (sp + 0x5160#64) .full (poly16ToBytes (neonInvNttMontgomery16 p0)) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x1f80#64)
      (CodeAtomLoaded decapsulateNeonAtom pl ∗ regsOwn rb ∗
        ptsToUninit (sp + 0x90#64) 16 ∗
        invNttScratch7 sp ∗
        ptsTo (sp + 0x5160#64) .full (vec32ToBytes (PolyVec128 p2)) ∗ R) post := by
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ ptsToUninit (sp + 0x90#64) 16 ∗ _) ?_
  rw [show sp + 0x90#64 = sp + BitVec.ofNat 64 (16 * 9) from rfl, show (16 : Nat) = 16 * 1 from rfl]
  refine Encaps1SampleBase.materialize_rawSlots16 sp 9 1 (by decide) fun f90 => ?_
  unfold invNttScratch7
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x8e0#64) ∗ _) (unpack_scratchSlot fun s0 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x8f0#64) ∗ _) (unpack_scratchSlot fun s1 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x900#64) ∗ _) (unpack_scratchSlot fun s2 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x910#64) ∗ _) (unpack_scratchSlot fun s3 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x920#64) ∗ _) (unpack_scratchSlot fun s4 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x930#64) ∗ _) (unpack_scratchSlot fun s5 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x940#64) ∗ _) (unpack_scratchSlot fun s6 => ?_)
  dsimp only [Encaps1SampleBase.rawSlots16, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  simp only [AtomSep.sepConj_emp]
  refine Reaches.mono_pre (by sep_perm : _ ⊢ CodeAtomLoaded decapsulateNeonAtom pl ∗ regsOwn rb ∗
    ptsTo (sp + 0x90#64) .full (leBytes128 (f90 9)) ∗
    ptsTo (sp + 0x8e0#64) .full (leBytes128 s0) ∗ ptsTo (sp + 0x8f0#64) .full (leBytes128 s1) ∗
    ptsTo (sp + 0x900#64) .full (leBytes128 s2) ∗ ptsTo (sp + 0x910#64) .full (leBytes128 s3) ∗
    ptsTo (sp + 0x920#64) .full (leBytes128 s4) ∗ ptsTo (sp + 0x930#64) .full (leBytes128 s5) ∗
    ptsTo (sp + 0x940#64) .full (leBytes128 s6) ∗
    ptsTo (sp + 0x5160#64) .full (vec32ToBytes (PolyVec128 p2)) ∗ R) ?_
  rw [ptsTo_poly16_eq_st0_5160 sp p2]
  dsimp only [natVecSlots5160, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp]
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, spR, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp hx10 hx12 hx13 hv0 hv1 hv7 ⊢
  cases hsp.symm
  subst hx10 hx12 hx13 hv0 hv1 hv7
  apply with_sub_front (cal_w37s0 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8310 w37s0 0x1f80#64]
  fast_invntt_steps to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl 8310 w37s0 0x1f80#64 0x30c#64 0x228c#64 rfl]
  apply with_sub_front (cal_w37s1 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8311 w37s1 0x228c#64]
  fast_invntt_steps to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl 8311 w37s1 0x228c#64 0x30c#64 0x2598#64 rfl]
  apply with_sub_front (cal_w37s2 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8312 w37s2 0x2598#64]
  fast_invntt_steps to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl 8312 w37s2 0x2598#64 0x30c#64 0x28a4#64 rfl]
  apply with_sub_front (cal_w37s3 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8313 w37s3 0x28a4#64]
  fast_invntt_steps to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl 8313 w37s3 0x28a4#64 0x30c#64 0x2bb0#64 rfl]
  apply with_sub_front (cal_w37s4 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8314 w37s4 0x2bb0#64]
  fast_invntt_steps to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl 8314 w37s4 0x2bb0#64 0x30c#64 0x2ebc#64 rfl]
  apply with_sub_front (cal_w37s5 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8315 w37s5 0x2ebc#64]
  fast_invntt_steps to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl 8315 w37s5 0x2ebc#64 0x30c#64 0x31c8#64 rfl]
  apply with_sub_front (cal_w37s6 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8316 w37s6 0x31c8#64]
  fast_invntt_steps to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl 8316 w37s6 0x31c8#64 0x30c#64 0x34d4#64 rfl]
  apply with_sub_front (cal_w37s7 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8317 w37s7 0x34d4#64]
  fast_invntt_steps to 0x310
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl 8317 w37s7 0x34d4#64 0x310#64 0x37e4#64 rfl]
  apply bind_regs2; intro rb' hrb'
  sponge_free_range sp 0x8f0 0x930
  sponge_free_range sp 0x940 0x950
  have ha1 : (sp + 0x2000#64) + 0xed0#64 = sp + 0x2ed0#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : (sp + 0x5000#64) + 0x160#64 = sp + 0x5160#64 := by rw [BitVec.add_assoc]; rfl
  have hb400 : leBytes128 stage2Mask7 = libcrux_ml_kem_cst16_off400Atom.bytes := rfl
  rw [ha1, ha2] at hrb'
  have hc := hNext rb'
  subst hrb'
  dsimp only at hc
  rw [← hb400, ← stOut_5160_eq_ptsTo_poly16 sp hp0 hp2] at hc
  dsimp only [natVecSlots5160, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero] at hc
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp] at hc
  exact Reaches.mono_pre (by invntt_frame) hc

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
/-- Full `InvNTT(w)` hardware contract (`+0x1e54` -> `+0x37e4`) on `Poly16`. -/
theorem step_invNtt_w {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (rb0 : MachineRegs) {sp x23Val : BitVec 64} {dq810 : Dfrac}
    (p0 : Poly16) {R : SepProp} {post : BitVec 64 → SepProp}
    (hrbSp : rb0.sp = sp) (hsp : sp.toNat % 16 = 0) (hp0 : p0.size = 256)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x37e4#64)
        (Decaps768LoadedCtx pl ∗
          regsOwn (invNttWExitRegs rb0 rbS' sp x23Val) ∗
          ptsTo (sp + 0x90#64) .full libcrux_ml_kem_cst16_off400Atom.bytes ∗
          ptsTo (sp + 0xa0#64) .full libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
          ptsTo (sp + 0x810#64) dq810 (leBytes64 x23Val) ∗
          ptsTo (sp + 0x8e0#64) .full (leBytes128 (dup8x16 20159#16)) ∗
          ptsToUninit (sp + 0x8f0#64) 64 ∗
          ptsTo (sp + 0x930#64) .full (leBytes128 (dup8x16 3329#16)) ∗
          ptsToUninit (sp + 0x940#64) 16 ∗
          ptsTo (sp + 0x5160#64) .full (poly16ToBytes (neonInvNttMontgomery16 p0)) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x1e54#64)
      (Decaps768LoadedCtx pl ∗
        regsOwn rb0 ∗
        ptsToUninit (sp + 0x90#64) 16 ∗
        ptsToUninit (sp + 0xa0#64) 16 ∗
        ptsTo (sp + 0x810#64) dq810 (leBytes64 x23Val) ∗
        invNttScratch7 sp ∗
        ptsTo (sp + 0x5160#64) .full (poly16ToBytes p0) ∗ R) post := by
  refine reaches_with_subCtx
    (subCtx := CodeAtomLoaded decapsulateNeonAtom pl ∗
      RODataAtomLoaded zetasAtom pl ∗
      RODataAtomLoaded libcrux_ml_kem_cst16_off3f0Atom pl ∗
      RODataAtomLoaded libcrux_ml_kem_cst16_off400Atom pl)
    (by unfold Decaps768LoadedCtx Decaps768RodataCtx Decaps768RodataMisc16Ctx; sep_cancel) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_pre_stage1_w hpl rb0 hrbSp ?_)
  have hp0Bytes : poly16ToBytes p0 = vec32ToBytes (PolyVec128 p0) := rfl
  rw [hp0Bytes]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_stage1_w rb0 rb0 (PolyVec128 p0) fun rbS1 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_inter_stage_w hpl rb0 rbS1 hsp fun rbS1' => ?_)
  let rbBase2 : MachineRegs :=
    { rb0 with x12 := 62209#64, x13 := 3329#64, x14 := rbS1.x14, x23 := x23Val }
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_stage2_w rbBase2 rbS1' (hwStage1Vecs (PolyVec128 p0)) fun rbS2 => ?_)
  have hv2_eq : hwStage2Vecs (hwStage1Vecs (PolyVec128 p0)) =
      PolyVec128 (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true p0).1).1 :=
    hwStage2_eq_polyVec128 hp0 (fun _ hc => hwStage1Vecs_pair hc _) (fun _ hc => hwStage2Vecs_pair hc _)
  rw [hv2_eq]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_w37 (sp := sp) rfl hsp rfl rfl rfl rfl rfl rfl hp0 rfl fun rbS' => ?_)
  dsimp only [stage2Regs, rbBase2]
  exact Reaches.mono_pre (by sep_cancel) (hNext { rbS' with x11 := rbS2.x11, x14 := rbS1.x14, pstate := rbS2.pstate })

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttW
