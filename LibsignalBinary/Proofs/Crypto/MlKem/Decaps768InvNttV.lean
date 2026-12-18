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
# Full `InvNTT(v')` Hardware Block `[0xc17c .. 0xdaf8]` (`Decaps768InvNttV`)

Assembles pre-Stage-1 setup (`+0xc17c..+0xc1a8`), `step_stage1_v` (`+0xc1a8..+0xc218`),
inter-Stage setup (`+0xc218..+0xc240`), `step_stage2_v` (`+0xc240..+0xc298`), and an 8-slice
`AutoFastNttStepper` Stages 3–7 + Barrett sweep (`+0xc298..+0xdaf8`) into a clean `Poly16`-level
`neonInvNttMontgomery16` contract (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttV

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails MachineRegs Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded RelocSite)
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
  decapsulateNeonAtom decapsulateNeonAtom_len zetasAtom Decaps768Placement Decaps768LoadedCtx
  Decaps768RodataCtx reaches_with_subCtx vec32ToBytes poly16ToBytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttB (
  hwStage2_eq_polyVec128 natVecSlots5160 ptsTo_poly16_eq_st0_5160 stOut_5160_eq_ptsTo_poly16
  unpack_scratchSlot with_subAtom_h align_regs resolve_atom_248 resolve_atom_124
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttLoops (
  hwStage1Vecs hwStage1Vecs_pair hwStage2Vecs hwStage2Vecs_pair
  stage1Mask16 stage1Regs step_stage1_v stage2Mask7 stage2Regs step_stage2_v
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure (st0 stOut)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (
  with_sub_front drop_sub_front bind_regs2
)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper (
  sub_pc_adv_gen sub_pc_enter_gen
)

@[expose] def invNttScratch7 (sp : BitVec 64) : SepProp :=
  scratchSlot (sp + 0x8e0#64) ∗
  scratchSlot (sp + 0x8f0#64) ∗
  scratchSlot (sp + 0x900#64) ∗
  scratchSlot (sp + 0x910#64) ∗
  scratchSlot (sp + 0x920#64) ∗
  scratchSlot (sp + 0x930#64) ∗
  scratchSlot (sp + 0x940#64)

@[expose] def invNttVExitRegs (rb0 rbS : MachineRegs) (sp : BitVec 64) : MachineRegs :=
  { rb0 with
    sp := sp
    x0 := sp + 0x5e00#64
    x1 := sp + 0x5160#64
    x2 := 0x200#64
    x8 := 64778#64
    x9 := 573#64
    x10 := sp + 0x5160#64
    x11 := rbS.x11
    x12 := 62209#64
    x13 := 3329#64
    x14 := rbS.x14
    x19 := sp + 0x5e00#64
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

private def vAllWin : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc17c 0x197c

private theorem vAllWin_eq :
    vAllWin = (decapsulateNeonAtom.bytes.drop 0xc17c).take 0x197c :=
  fast_slice_eq rfl rfl

private theorem vWin_slice_eq {sub : List (BitVec 8)} {start len : Nat}
    (hge : 0xc17c ≤ start := by decide)
    (hbnd : start - 0xc17c + len ≤ 0x197c := by decide)
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub
      (AtomSep.Process.fastDropBytes (start - 0xc17c) vAllWin)).isSome = true := by rfl) :
    sub = (decapsulateNeonAtom.bytes.drop start).take len := by
  have hsub := fast_slice_eq (xs := vAllWin) (start := start - 0xc17c) (len := len) hlen hm
  rw [vAllWin_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega), show 0xc17c + (start - 0xc17c) = start by omega] at hsub
  exact hsub

private def vPre1ABytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc17c 0x14
private def vPre1BBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc198 0x10
private def vInterABytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc218 0x1c
private def vInterBBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc23c 0x04

private theorem vPre1A_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtom 306 vPre1ABytes) (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0xc17c#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x14) vWin_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)
private theorem vPre1B_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtom 307 vPre1BBytes) (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0xc198#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x10) vWin_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)
private theorem vInterA_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtom 308 vInterABytes) (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0xc218#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x1c) vWin_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)
private theorem vInterB_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtom 321 vInterBBytes) (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0xc23c#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x04) vWin_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)

private def vRelocC190Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc190 0x08
private def vRelocC190Relocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc190 0x08
private theorem vRelocC190_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtomRel 670 vRelocC190Bytes vRelocC190Relocs)
        (shiftPlSub pl0 (subRelId 670) decapsulateNeonAtom.id 0xc190) :=
  codeAtomLoaded_subslice (idx := 670) (start := 0xc190) (len := 0x08)
    vWin_slice_eq rfl (by decide) (by decide) (by decide)
    (by rw [decapsulateNeonAtom_len]; omega) (by decide) (by decide) (by decide) (by decide)

private def vRelocC234Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc234 0x08
private def vRelocC234Relocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc234 0x08
private theorem vRelocC234_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtomRel 671 vRelocC234Bytes vRelocC234Relocs)
        (shiftPlSub pl0 (subRelId 671) decapsulateNeonAtom.id 0xc234) :=
  codeAtomLoaded_subslice (idx := 671) (start := 0xc234) (len := 0x08)
    vWin_slice_eq rfl (by decide) (by decide) (by decide)
    (by rw [decapsulateNeonAtom_len]; omega) (by decide) (by decide) (by decide) (by decide)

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

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_reloc_c190 {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc198#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        regsOwn { rb with x9 := pl0.atomAddr zetasAtom.id + 248#64 } ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc190#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb ∗ R) post := by
  refine with_subRel_h (idx := 670) (start := 0xc190) (len := 0x08) (endOff := 0xc198)
    vRelocC190_sub rfl fun exitSub => ?_
  have hz_eq : (shiftPlSub pl0 (subRelId 670) decapsulateNeonAtom.id 0xc190).atomAddr zetasAtom.id =
      pl0.atomAddr zetasAtom.id := rfl
  have hzBnd : ((shiftPlSub pl0 (subRelId 670) decapsulateNeonAtom.id 0xc190).atomAddr zetasAtom.id).toNat + 256 ≤ 2 ^ 64 := by
    rw [hz_eq]; exact hpl.zetas_bound
  ntt768_chunk_steps (chunk := 4, latch := false) to 0x08
  rw [resolve_atom_248]
  have hz_id : (shiftPlSub pl0 (subRelId 670) decapsulateNeonAtom.id 0xc190).atomAddr
      LibsignalBinary.Generated.Crypto.lanon_20fd3809e27370e8d94213001821c248_0AtomId =
      pl0.atomAddr zetasAtom.id := rfl
  rw [hz_id]
  refine exitSub _ (regsOwn { rb with x9 := pl0.atomAddr zetasAtom.id + 248#64 } ∗ R) (by sep_perm) ?_
  exact Reaches.mono_pre (by sep_perm) hNext

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_reloc_c234 {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc23c#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        regsOwn { rb with x9 := pl0.atomAddr zetasAtom.id + 124#64 } ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc234#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb ∗ R) post := by
  refine with_subRel_h (idx := 671) (start := 0xc234) (len := 0x08) (endOff := 0xc23c)
    vRelocC234_sub rfl fun exitSub => ?_
  have hz_eq : (shiftPlSub pl0 (subRelId 671) decapsulateNeonAtom.id 0xc234).atomAddr zetasAtom.id =
      pl0.atomAddr zetasAtom.id := rfl
  have hzBnd : ((shiftPlSub pl0 (subRelId 671) decapsulateNeonAtom.id 0xc234).atomAddr zetasAtom.id).toNat + 256 ≤ 2 ^ 64 := by
    rw [hz_eq]; exact hpl.zetas_bound
  ntt768_chunk_steps (chunk := 4, latch := false) to 0x08
  rw [resolve_atom_124]
  have hz_id : (shiftPlSub pl0 (subRelId 671) decapsulateNeonAtom.id 0xc234).atomAddr
      LibsignalBinary.Generated.Crypto.lanon_20fd3809e27370e8d94213001821c248_0AtomId =
      pl0.atomAddr zetasAtom.id := rfl
  rw [hz_id]
  refine exitSub _ (regsOwn { rb with x9 := pl0.atomAddr zetasAtom.id + 124#64 } ∗ R) (by sep_perm) ?_
  exact Reaches.mono_pre (by sep_perm) hNext

private theorem step_pre_stage1_v {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb0 : MachineRegs) {sp : BitVec 64} {dqA0 : Dfrac}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hrbSp : rb0.sp = sp) (hsp : sp.toNat % 16 = 0)
    (hNext : Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc1a8#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        regsOwn (stage1Regs rb0 rb0 sp 0#64 (pl0.atomAddr zetasAtom.id + 248#64)) ∗
        ptsTo (sp + 0xa0#64) dqA0 libcrux_ml_kem_cst16_off3f0Atom.bytes ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc17c#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb0 ∗
        ptsTo (sp + 0xa0#64) dqA0 libcrux_ml_kem_cst16_off3f0Atom.bytes ∗ R) post := by
  subst hrbSp
  have hb3f0 : libcrux_ml_kem_cst16_off3f0Atom.bytes = leBytes128 stage1Mask16 := rfl
  rw [hb3f0]
  refine with_subAtom_h (len := 0x14) (endOff := 0xc190) vPre1A_sub rfl fun plSub exitSub => ?_
  ntt768_chunk_steps (chunk := 8, latch := false) to 0x14
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_reloc_c190 hpl _ ?_)
  refine with_subAtom_h (len := 0x10) (endOff := 0xc1a8) vPre1B_sub rfl fun plSub exitSub => ?_
  ntt768_chunk_steps (chunk := 8, latch := false) to 0x10
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  rw [← hb3f0]
  refine align_regs (by sep_cancel; exact Entails.refl _) ?_ (by sep_cancel) hNext
  unfold stage1Regs
  have h10 : Add.add (rb0.sp + 0x5000#64) 0x160#64 = rb0.sp + 0x5160#64 := by
    change (rb0.sp + 0x5000#64) + 0x160#64 = _; rw [BitVec.add_assoc]; rfl
  rw [h10]; rfl

private theorem step_inter_stage_v {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb0 rbS1 : MachineRegs) {sp : BitVec 64} {dq90 : Dfrac}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS1' : MachineRegs,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc240#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          regsOwn (stage2Regs
            { rb0 with x11 := 20159#64, x12 := 62209#64, x13 := 3329#64, x14 := rbS1.x14 }
            rbS1' sp 0#64 (pl0.atomAddr zetasAtom.id + 124#64)) ∗
          ptsTo (sp + 0x90#64) dq90 libcrux_ml_kem_cst16_off400Atom.bytes ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc218#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        regsOwn (stage1Regs rb0 rbS1 sp 0x200#64 (pl0.atomAddr zetasAtom.id + 120#64)) ∗
        ptsTo (sp + 0x90#64) dq90 libcrux_ml_kem_cst16_off400Atom.bytes ∗ R) post := by
  have hb400 : libcrux_ml_kem_cst16_off400Atom.bytes = leBytes128 stage2Mask7 := rfl
  rw [hb400]; unfold stage1Regs
  refine with_subAtom_h (len := 0x1c) (endOff := 0xc234) vInterA_sub rfl fun plSub exitSub => ?_
  ntt768_chunk_steps (chunk := 8, latch := false) to 0x1c
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_reloc_c234 hpl _ ?_)
  refine with_subAtom_h (len := 0x04) (endOff := 0xc240) vInterB_sub rfl fun plSub exitSub => ?_
  ntt768_chunk_steps (chunk := 8, latch := false) to 0x04
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  rw [← hb400]
  refine align_regs (by sep_cancel; exact Entails.refl _) ?_ (by sep_cancel)
    (hNext { rbS1 with x11 := 20159#64, simd := { rbS1.simd with
      v0 := dup8x16 62209#16, v1 := dup8x16 3329#16, v7 := stage2Mask7, v16 := stage1Mask16 } })
  unfold stage2Regs
  have h10 : Add.add (sp + 0x5000#64) 0x160#64 = sp + 0x5160#64 := by
    change (sp + 0x5000#64) + 0x160#64 = _; rw [BitVec.add_assoc]; rfl
  rw [h10]; rfl

set_option maxRecDepth 8192 in
private def v37s0 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc298 0x30c
set_option maxRecDepth 8192 in
private def v37s1 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc5a4 0x30c
set_option maxRecDepth 8192 in
private def v37s2 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc8b0 0x30c
set_option maxRecDepth 8192 in
private def v37s3 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xcbbc 0x30c
set_option maxRecDepth 8192 in
private def v37s4 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xcec8 0x30c
set_option maxRecDepth 8192 in
private def v37s5 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xd1d4 0x30c
set_option maxRecDepth 8192 in
private def v37s6 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xd4e0 0x30c
set_option maxRecDepth 8192 in
private def v37s7 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xd7ec 0x30c

private theorem cal_v37s0 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8300 v37s0) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xc298#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8300) (start := 0xc298) (len := 0x30c) vWin_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)
private theorem cal_v37s1 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8301 v37s1) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xc5a4#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8301) (start := 0xc5a4) (len := 0x30c) vWin_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)
private theorem cal_v37s2 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8302 v37s2) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xc8b0#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8302) (start := 0xc8b0) (len := 0x30c) vWin_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)
private theorem cal_v37s3 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8303 v37s3) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xcbbc#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8303) (start := 0xcbbc) (len := 0x30c) vWin_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)
private theorem cal_v37s4 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8304 v37s4) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xcec8#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8304) (start := 0xcec8) (len := 0x30c) vWin_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)
private theorem cal_v37s5 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8305 v37s5) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xd1d4#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8305) (start := 0xd1d4) (len := 0x30c) vWin_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)
private theorem cal_v37s6 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8306 v37s6) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xd4e0#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8306) (start := 0xd4e0) (len := 0x30c) vWin_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)
private theorem cal_v37s7 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8307 v37s7) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xd7ec#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8307) (start := 0xd7ec) (len := 0x30c) vWin_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)

set_option maxHeartbeats 600000 in
set_option maxRecDepth 262144 in
private theorem step_v37 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} {rb : MachineRegs} {p0 p2 : Poly16} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hx10 : rb.x10 = sp + 0x5160#64) (hx12 : rb.x12 = 62209#64) (hx13 : rb.x13 = 3329#64)
    (hv0 : rb.simd.v0 = dup8x16 62209#16) (hv1 : rb.simd.v1 = dup8x16 3329#16)
    (hp0 : p0.size = 256)
    (hp2 : p2 = (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true p0).1).1)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xdaf8#64)
        (CodeAtomLoaded decapsulateNeonAtom pl ∗
          regsOwn { rb with
            sp := sp, x0 := sp + 0x5e00#64, x1 := sp + 0x5160#64, x2 := 0x200#64,
            x8 := 64778#64, x9 := 573#64, x10 := sp + 0x5160#64,
            x12 := 62209#64, x13 := 3329#64, x19 := sp + 0x5e00#64,
            fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          ptsTo (sp + 0x8e0#64) .full (leBytes128 (dup8x16 20159#16)) ∗
          ptsToUninit (sp + 0x8f0#64) 64 ∗
          ptsTo (sp + 0x930#64) .full (leBytes128 (dup8x16 3329#16)) ∗
          ptsToUninit (sp + 0x940#64) 16 ∗
          ptsTo (sp + 0x5160#64) .full (poly16ToBytes (neonInvNttMontgomery16 p0)) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xc298#64)
      (CodeAtomLoaded decapsulateNeonAtom pl ∗ regsOwn rb ∗
        invNttScratch7 sp ∗
        ptsTo (sp + 0x5160#64) .full (vec32ToBytes (PolyVec128 p2)) ∗ R) post := by
  unfold invNttScratch7
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x8e0#64) ∗ _) (unpack_scratchSlot fun s0 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x8f0#64) ∗ _) (unpack_scratchSlot fun s1 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x900#64) ∗ _) (unpack_scratchSlot fun s2 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x910#64) ∗ _) (unpack_scratchSlot fun s3 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x920#64) ∗ _) (unpack_scratchSlot fun s4 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x930#64) ∗ _) (unpack_scratchSlot fun s5 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x940#64) ∗ _) (unpack_scratchSlot fun s6 => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢ CodeAtomLoaded decapsulateNeonAtom pl ∗ regsOwn rb ∗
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
  dsimp only at hsp hx10 hx12 hx13 hv0 hv1 ⊢
  cases hsp.symm
  subst hx10 hx12 hx13 hv0 hv1
  apply with_sub_front (cal_v37s0 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8300 v37s0 0xc298#64]
  fast_invntt_steps to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl 8300 v37s0 0xc298#64 0x30c#64 0xc5a4#64 rfl]
  apply with_sub_front (cal_v37s1 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8301 v37s1 0xc5a4#64]
  fast_invntt_steps to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl 8301 v37s1 0xc5a4#64 0x30c#64 0xc8b0#64 rfl]
  apply with_sub_front (cal_v37s2 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8302 v37s2 0xc8b0#64]
  fast_invntt_steps to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl 8302 v37s2 0xc8b0#64 0x30c#64 0xcbbc#64 rfl]
  apply with_sub_front (cal_v37s3 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8303 v37s3 0xcbbc#64]
  fast_invntt_steps to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl 8303 v37s3 0xcbbc#64 0x30c#64 0xcec8#64 rfl]
  apply with_sub_front (cal_v37s4 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8304 v37s4 0xcec8#64]
  fast_invntt_steps to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl 8304 v37s4 0xcec8#64 0x30c#64 0xd1d4#64 rfl]
  apply with_sub_front (cal_v37s5 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8305 v37s5 0xd1d4#64]
  fast_invntt_steps to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl 8305 v37s5 0xd1d4#64 0x30c#64 0xd4e0#64 rfl]
  apply with_sub_front (cal_v37s6 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8306 v37s6 0xd4e0#64]
  fast_invntt_steps to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl 8306 v37s6 0xd4e0#64 0x30c#64 0xd7ec#64 rfl]
  apply with_sub_front (cal_v37s7 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8307 v37s7 0xd7ec#64]
  fast_invntt_steps to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl 8307 v37s7 0xd7ec#64 0x30c#64 0xdaf8#64 rfl]
  apply bind_regs2; intro rb' hrb'
  sponge_free_range sp 0x8f0 0x930
  sponge_free_range sp 0x940 0x950
  have ha1 : (sp + 0x5000#64) + 0xe00#64 = sp + 0x5e00#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : (sp + 0x5000#64) + 0x160#64 = sp + 0x5160#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha1, ha2] at hrb'
  have hc := hNext rb'
  subst hrb'
  dsimp only at hc
  rw [← stOut_5160_eq_ptsTo_poly16 sp hp0 hp2] at hc
  dsimp only [natVecSlots5160, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero] at hc
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp] at hc
  exact Reaches.mono_pre (by invntt_frame) hc

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
/-- Full `InvNTT(v')` hardware contract (`+0xc17c` -> `+0xdaf8`) on `Poly16`. -/
theorem step_invNtt_v {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (rb0 : MachineRegs) {sp : BitVec 64} {dq90 dqA0 : Dfrac}
    (p0 : Poly16) {R : SepProp} {post : BitVec 64 → SepProp}
    (hrbSp : rb0.sp = sp) (hsp : sp.toNat % 16 = 0) (hp0 : p0.size = 256)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xdaf8#64)
        (Decaps768LoadedCtx pl ∗
          regsOwn (invNttVExitRegs rb0 rbS' sp) ∗
          ptsTo (sp + 0x90#64) dq90 libcrux_ml_kem_cst16_off400Atom.bytes ∗
          ptsTo (sp + 0xa0#64) dqA0 libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
          ptsTo (sp + 0x8e0#64) .full (leBytes128 (dup8x16 20159#16)) ∗
          ptsToUninit (sp + 0x8f0#64) 64 ∗
          ptsTo (sp + 0x930#64) .full (leBytes128 (dup8x16 3329#16)) ∗
          ptsToUninit (sp + 0x940#64) 16 ∗
          ptsTo (sp + 0x5160#64) .full (poly16ToBytes (neonInvNttMontgomery16 p0)) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xc17c#64)
      (Decaps768LoadedCtx pl ∗
        regsOwn rb0 ∗
        ptsTo (sp + 0x90#64) dq90 libcrux_ml_kem_cst16_off400Atom.bytes ∗
        ptsTo (sp + 0xa0#64) dqA0 libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
        invNttScratch7 sp ∗
        ptsTo (sp + 0x5160#64) .full (poly16ToBytes p0) ∗ R) post := by
  refine reaches_with_subCtx
    (subCtx := CodeAtomLoaded decapsulateNeonAtom pl ∗ RODataAtomLoaded zetasAtom pl)
    (by unfold Decaps768LoadedCtx Decaps768RodataCtx; sep_cancel) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_pre_stage1_v hpl rb0 hrbSp hsp ?_)
  have hp0Bytes : poly16ToBytes p0 = vec32ToBytes (PolyVec128 p0) := rfl
  rw [hp0Bytes]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_stage1_v rb0 rb0 (PolyVec128 p0) fun rbS1 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_inter_stage_v hpl rb0 rbS1 hsp fun rbS1' => ?_)
  let rbBase2 : MachineRegs :=
    { rb0 with x11 := 20159#64, x12 := 62209#64, x13 := 3329#64, x14 := rbS1.x14 }
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_stage2_v rbBase2 rbS1' (hwStage1Vecs (PolyVec128 p0)) fun rbS2 => ?_)
  have hv2_eq : hwStage2Vecs (hwStage1Vecs (PolyVec128 p0)) =
      PolyVec128 (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true p0).1).1 :=
    hwStage2_eq_polyVec128 hp0 (fun _ hc => hwStage1Vecs_pair hc _) (fun _ hc => hwStage2Vecs_pair hc _)
  rw [hv2_eq]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_v37 (sp := sp) rfl hsp rfl rfl rfl rfl rfl hp0 rfl fun rbS' => ?_)
  dsimp only [stage2Regs, rbBase2]
  exact Reaches.mono_pre (by sep_cancel) (hNext { rbS' with x11 := rbS2.x11, x14 := rbS1.x14, pstate := rbS2.pstate })

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttV
