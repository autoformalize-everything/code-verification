/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVPrep -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVA
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVDot
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttV

/-!
# FO Re-encryption `v'` Block `[0xb814 .. 0xdcec]` (`Decaps768ReencV`)

Composes `step_reencV_prep` (`+0xb814..+0xbc84`), `step_reencV_dot` (`+0xbc84..+0xc17c`),
`step_invNtt_v` (`+0xc17c..+0xdaf8`), `step_add_loop_from` (`+0xdaf8..+0xdbbc`),
`step_ser4_loop_from` (`+0xdbbc..+0xdcd4`), and the final `1088`-byte `ct1' || ct2'` `memcpy`
(`+0xdcd4..+0xdcec`) (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencV

open Arm64 (leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails MachineRegs Reaches StackBelow
  regsOwn ptsTo ptsToUninit
)
open AtomSep.ObjLink (
  AtomId CodeAtom RelocSite LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_noRelocs
)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
  libcrux_ml_kem_cst16_off3f0Atom
  libcrux_ml_kem_cst16_off400Atom
  libcrux_ml_kem_cst16_off5d0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly Poly16 polyAdd polyInvNtt vecDotNtt compressAndEncode decodeAndDecompress
  neonPolyNttMul16 neonInvNttMontgomery16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents polyAdd16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (vecDotNtt_canonical)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom decapsulateNeonAtom_len decapsRodata16Ids
  Decaps768Placement Decaps768LoadedCtx Decaps768RodataCtx Decaps768RodataMisc16Ctx
  poly16ToBytes poly16ToBytes_length vec32SlotsFrom
  ptsTo_vec32ToBytes_eq_slots16 ptsTo_vec32ToBytes_eq_pairs32 uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc (
  subRelId subAtomRel shiftPlSub codeAtomLoaded_subslice with_decaps_subAtom with_decaps_subAtomRel
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure (vecDot3_polyAdd16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase (step_decaps_memcpy_uninit)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVPure (reencVPoly16 reencV_compress4_eq_polyAdd)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVA (
  outSlots8 list_flatten_length_8 outSlots8_eq_ptsTo
  addLoopAtom addLoop_sub step_add_loop_from
  ser4LoopAtom ser4Loop_sub ser4ChunkAt ser4ChunkAt_length step_ser4_loop_from
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVPrep (mSpillSlots step_reencV_prep)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVDot (step_reencV_dot)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttV (invNttVExitRegs step_invNtt_v)

/-! ## 1. Setup Sub-Atoms & Slot Merging Helpers -/

private theorem vec32SlotsFrom_add (base : BitVec 64) (dq : Dfrac)
    (vecs : Fin 32 → BitVec 128) (s a b : Nat) :
    vec32SlotsFrom base dq vecs s (a + b) =
      (vec32SlotsFrom base dq vecs s a ∗ vec32SlotsFrom base dq vecs (s + a) b) := by
  induction a generalizing s with
  | zero => simp [vec32SlotsFrom]
  | succ k ih =>
    have hk : k + 1 + b = (k + b) + 1 := by omega
    rw [hk]
    dsimp only [vec32SlotsFrom]
    have hs : s + (k + 1) = (s + 1) + k := by omega
    rw [hs, ih (s + 1), AtomSep.sepConj_assoc]

private theorem merge_mPoly_slots (sp : BitVec 64) (v : Fin 32 → BitVec 128) :
    (vec32SlotsFrom (sp + 0x4b60#64) .full v 0 28 ∗
      ptsTo (sp + 0x4d20#64) .full (leBytes128 (v ⟨28, by decide⟩)) ∗
      ptsTo (sp + 0x4d30#64) .full (leBytes128 (v ⟨29, by decide⟩)) ∗
      ptsTo (sp + 0x4d40#64) .full (leBytes128 (v ⟨30, by decide⟩)) ∗
      ptsTo (sp + 0x4d50#64) .full (leBytes128 (v ⟨31, by decide⟩))) =
    ptsTo (sp + 0x4b60#64) .full (Decaps768Defs.vec32ToBytes v) := by
  rw [ptsTo_vec32ToBytes_eq_slots16,
      show vec32SlotsFrom (sp + 0x4b60#64) .full v 0 32 =
        vec32SlotsFrom (sp + 0x4b60#64) .full v 0 (28 + 4) from rfl,
      vec32SlotsFrom_add]
  dsimp only [vec32SlotsFrom]
  have ha1 : (sp + 0x4b60#64) + BitVec.ofNat 64 (16 * 28) = sp + 0x4d20#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha2 : (sp + 0x4b60#64) + BitVec.ofNat 64 (16 * 29) = sp + 0x4d30#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha3 : (sp + 0x4b60#64) + BitVec.ofNat 64 (16 * 30) = sp + 0x4d40#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha4 : (sp + 0x4b60#64) + BitVec.ofNat 64 (16 * 31) = sp + 0x4d50#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [ha1, ha2, ha3, ha4]
  simp [AtomSep.sepConj_assoc]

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

private def winReencV : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xdaf8 0x01f4

private theorem winReencV_eq :
    winReencV = (decapsulateNeonAtom.bytes.drop 0xdaf8).take 0x01f4 :=
  fast_slice_eq rfl rfl

private theorem reencV_slice_eq (sub : List (BitVec 8)) {off len : Nat}
    (hbound : off + len ≤ 0x01f4)
    (hsub : sub = (winReencV.drop off).take len) :
    sub = (decapsulateNeonAtom.bytes.drop (0xdaf8 + off)).take len := by
  rw [hsub, winReencV_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega)]

private theorem reencV_word32_eq {off : Nat} {w : BitVec 32}
    (hbound : off + 4 ≤ 0x01f4)
    (hw : Arm64.word32OfBytesLE winReencV off = w) :
    Arm64.word32OfBytesLE decapsulateNeonAtom.bytes (0xdaf8 + off) = w := by
  have htake : (decapsulateNeonAtom.bytes.drop (0xdaf8 + off)).take 4 =
      (winReencV.drop off).take 4 := by
    rw [winReencV_eq, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
  have hget : ∀ k, k < 4 →
      decapsulateNeonAtom.bytes.getD (0xdaf8 + off + k) 0#8 = winReencV.getD (off + k) 0#8 := by
    intro k hk
    have h1 := congrArg (fun l => l.getD k 0#8) htake
    simpa [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hk] using h1
  have h0 : decapsulateNeonAtom.bytes.getD (0xdaf8 + off) 0#8 = winReencV.getD off 0#8 := by
    simpa only [Nat.add_zero] using hget 0 (by decide)
  rw [← hw]
  unfold Arm64.word32OfBytesLE
  simp only [h0, hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)]

private def addSetupBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xdafc 0x0034

private def addSetupAtom : CodeAtom := subAtom 605 addSetupBytes

private theorem addSetup_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded addSetupAtom
        (Ntt768SimdBase.shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xdafc)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0034)
    (reencV_slice_eq addSetupBytes (off := 0x0004) (len := 0x0034) (by decide) (by decide))
    (by decide) (by decide) (by decide)
    (by rw [decapsulateNeonAtom_len]; omega) (by decide)

private def ser4SetupBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xdbbc 0x0048

private def ser4SetupRelocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xdbbc 0x0048

private def ser4SetupSubAtom : CodeAtom := subAtomRel 607 ser4SetupBytes ser4SetupRelocs

private theorem ser4Setup_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded ser4SetupSubAtom (shiftPlSub pl (subRelId 607) decapsulateNeonAtom.id 0xdbbc) :=
  codeAtomLoaded_subslice (idx := 607) (start := 0xdbbc) (len := 0x0048)
    (reencV_slice_eq ser4SetupBytes (off := 0x00c4) (len := 0x0048) (by decide) (by decide))
    rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega)
    (by decide) (by decide) (by decide) (by decide)

private def ct2CopyPrepBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xdcd4 0x0014

private def ct2CopyPrepAtom : CodeAtom := subAtom 609 ct2CopyPrepBytes

private theorem ct2CopyPrep_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded ct2CopyPrepAtom
        (Ntt768SimdBase.shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xdcd4)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0014)
    (reencV_slice_eq ct2CopyPrepBytes (off := 0x01dc) (len := 0x0014) (by decide) (by decide))
    (by decide) (by decide) (by decide)
    (by rw [decapsulateNeonAtom_len]; omega) (by decide)

private theorem cst5d0_word :
    word128OfBytesLE libcrux_ml_kem_cst16_off5d0Atom.bytes 0 =
      0x000c000800040000000c000800040000#128 := by decide

private theorem cp1_hrel :
    AtomSep.ObjLink.relocSiteAt decapsulateNeonAtom.relocs 0xdaf8 =
      some { offset := 0xdaf8, kind := .call26, target := .sym "memcpy" false, addend := 0 } := by
  decide

private theorem cp1_hw :
    Arm64.word32OfBytesLE decapsulateNeonAtom.bytes 0xdaf8 &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [reencV_word32_eq (off := 0) (w := Arm64.word32OfBytesLE winReencV 0) (by decide) rfl]
  decide

private theorem cp2_hrel :
    AtomSep.ObjLink.relocSiteAt decapsulateNeonAtom.relocs 0xdce8 =
      some { offset := 0xdce8, kind := .call26, target := .sym "memcpy" false, addend := 0 } := by
  decide

private theorem cp2_hw :
    Arm64.word32OfBytesLE decapsulateNeonAtom.bytes 0xdce8 &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [reencV_word32_eq (off := 0x01f0) (w := Arm64.word32OfBytesLE winReencV 0x01f0) (by decide) rfl]
  decide

private theorem rodata16_facts {pl : LinkPlacement} (hpl : Decaps768Placement pl) (id : AtomId)
    (hmem : id ∈ decapsRodata16Ids := by decide) :
    (pl.atomAddr id).toNat % 16 = 0 ∧ (pl.atomAddr id).toNat + 16 ≤ 2 ^ 64 :=
  of_decide_eq_true (List.all_eq_true.mp hpl.rodata16_ok id hmem)

private theorem affine_emp (P : SepProp) : P ⊢ AtomSep.emp := by
  simpa [AtomSep.sepConj_emp] using AtomSep.sepConj_elim_right P AtomSep.emp

private theorem reaches_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp}
    (hstep : Reaches onExit pc P' post) (hframe : P ⊢ P') :
    Reaches onExit pc P post :=
  Reaches.mono_pre hframe hstep

private theorem bind_regs2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rb : MachineRegs}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (P ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit pc (P ∗ regsOwn rb ∗ R) post := h rb rfl

private theorem bind_regs_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pl : LinkPlacement} {P : SepProp} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpull : P ⊢ Decaps768LoadedCtx pl ∗ regsOwn rb ∗ R)
    (h : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hpull (h rb rfl)

private theorem ctx_cst5d0 {pl plSub : LinkPlacement}
    (heq : plSub.atomAddr libcrux_ml_kem_cst16_off5d0Atom.id =
      pl.atomAddr libcrux_ml_kem_cst16_off5d0Atom.id) :
    Decaps768LoadedCtx pl ⊢
      ptsTo (plSub.atomAddr libcrux_ml_kem_cst16_off5d0Atom.id) .discarded
        libcrux_ml_kem_cst16_off5d0Atom.bytes := by
  rw [heq]
  have hRo : RODataAtomLoaded libcrux_ml_kem_cst16_off5d0Atom pl ⊢
      ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off5d0Atom.id) .discarded
        libcrux_ml_kem_cst16_off5d0Atom.bytes :=
    roDataAtomLoaded_noRelocs rfl
  refine Entails.trans ?_ hRo
  unfold Decaps768LoadedCtx Decaps768RodataCtx Decaps768RodataMisc16Ctx
  sep_cancel

/-! ## 2. Full `ReencV` Contract (`+0xb814 -> +0xdcec`) -/

section TopIrred
attribute [local irreducible] leBytes128 PolyVec128 decodeAndDecompress compressAndEncode reencVPoly16
  neonInvNttMontgomery16 neonPolyNttMul16 polyAdd16
  vec32SlotsFrom Decaps768Defs.vec16PairsFrom uninitSlots outSlots8 mSpillSlots
  Decaps768LoadedCtx CodeAtomLoaded

set_option maxHeartbeats 800000 in
/-- Full FO re-encryption `v'` block (`+0xb814` -> `+0xdcec`), writing `ct2'` to `sp + 0x4ab0` and
copying `ct1' || ct2'` (`1088` B) to `sp + 0x5800 .. 0x5c40`. -/
theorem step_reencV {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (rb0 : MachineRegs) {sp : BitVec 64} {cap : Nat}
    {dq90 dqA0 dqT0 dqT1 dqT2 dqR0 dqR1 dqR2 : Dfrac}
    (t0 t1 t2 r0 r1 r2 e2 : Poly16) (ft0 ft1 ft2 fr0 fr1 fr2 fe2 : Poly)
    (m' ct1' : List (BitVec 8))
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x2ed0#64)
    (ht0 : PolyBounded16 4095 t0) (ht1 : PolyBounded16 4095 t1) (ht2 : PolyBounded16 4095 t2)
    (hr0 : PolyBounded16 4095 r0) (hr1 : PolyBounded16 4095 r1) (hr2 : PolyBounded16 4095 r2)
    (hrt0 : PolyRepresents t0 ft0) (hrt1 : PolyRepresents t1 ft1) (hrt2 : PolyRepresents t2 ft2)
    (hrr0 : PolyRepresents r0 fr0) (hrr1 : PolyRepresents r1 fr1) (hrr2 : PolyRepresents r2 fr2)
    (he2_b : PolyBounded16 2 e2) (he2_r : PolyRepresents e2 fe2)
    (hm : m'.length = 32) (hct1' : ct1'.length = 960)
    (hNext : ∀ rbOut : MachineRegs,
      let ct2' := compressAndEncode 4
        (polyAdd (polyAdd (polyInvNtt (vecDotNtt 3 #[ft0, ft1, ft2] #[fr0, fr1, fr2])) fe2)
          (decodeAndDecompress 1 m'))
      rbOut.sp = sp →
      rbOut.x29 = rb0.x29 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xdcec#64)
        (Decaps768LoadedCtx pl ∗
          regsOwn rbOut ∗ StackBelow sp cap ∗
          mSpillSlots sp m' ∗
          ptsTo (sp + 0x90#64) dq90 libcrux_ml_kem_cst16_off400Atom.bytes ∗
          ptsTo (sp + 0xa0#64) dqA0 libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
          vec32SlotsFrom (sp + 0x590#64) .full (PolyVec128 e2) 0 30 ∗
          ptsTo (sp + 0x780#64) .full (leBytes128 (PolyVec128 e2 ⟨30, by decide⟩)) ∗
          ptsTo (sp + 0x7a0#64) .full (leBytes128 (PolyVec128 e2 ⟨31, by decide⟩)) ∗
          ptsToUninit (sp + 0x880#64) 208 ∗
          ptsTo (sp + 0x16b0#64) dqT0 (poly16ToBytes t0) ∗
          ptsTo (sp + 0x18b0#64) dqT1 (poly16ToBytes t1) ∗
          ptsTo (sp + 0x1ab0#64) dqT2 (poly16ToBytes t2) ∗
          ptsTo (sp + 0x2ed0#64) dqR0 (poly16ToBytes r0) ∗
          ptsTo (sp + 0x30d0#64) dqR1 (poly16ToBytes r1) ∗
          ptsTo (sp + 0x32d0#64) dqR2 (poly16ToBytes r2) ∗
          ptsTo (sp + 0x46f0#64) .full (ct1' ++ ct2') ∗
          ptsToUninit (sp + 0x4b60#64) 0x200 ∗
          ptsToUninit (sp + 0x5160#64) 0x200 ∗
          ptsTo (sp + 0x5800#64) .full (ct1' ++ ct2') ∗
          ptsToUninit (sp + 0x5e00#64) 0x400 ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xb814#64)
      (Decaps768LoadedCtx pl ∗
        regsOwn rb0 ∗ StackBelow sp cap ∗
        mSpillSlots sp m' ∗
        ptsTo (sp + 0x90#64) dq90 libcrux_ml_kem_cst16_off400Atom.bytes ∗
        ptsTo (sp + 0xa0#64) dqA0 libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
        vec32SlotsFrom (sp + 0x590#64) .full (PolyVec128 e2) 0 30 ∗
        ptsTo (sp + 0x780#64) .full (leBytes128 (PolyVec128 e2 ⟨30, by decide⟩)) ∗
        ptsTo (sp + 0x7a0#64) .full (leBytes128 (PolyVec128 e2 ⟨31, by decide⟩)) ∗
        ptsToUninit (sp + 0x880#64) 208 ∗
        ptsTo (sp + 0x16b0#64) dqT0 (poly16ToBytes t0) ∗
        ptsTo (sp + 0x18b0#64) dqT1 (poly16ToBytes t1) ∗
        ptsTo (sp + 0x1ab0#64) dqT2 (poly16ToBytes t2) ∗
        ptsTo (sp + 0x2ed0#64) dqR0 (poly16ToBytes r0) ∗
        ptsTo (sp + 0x30d0#64) dqR1 (poly16ToBytes r1) ∗
        ptsTo (sp + 0x32d0#64) dqR2 (poly16ToBytes r2) ∗
        ptsTo (sp + 0x46f0#64) .full ct1' ∗
        ptsToUninit (sp + 0x4ab0#64) 0x80 ∗
        ptsToUninit (sp + 0x4b60#64) 0x200 ∗
        ptsToUninit (sp + 0x5160#64) 0x200 ∗
        ptsToUninit (sp + 0x5800#64) 0x440 ∗
        ptsToUninit (sp + 0x5e00#64) 0x400 ∗ R) post := by
  have h4b60_s : ptsToUninit (sp + 0x4b60#64) 0x200 =
      (ptsToUninit (sp + 0x4b60#64) 0x1c0 ∗ ptsToUninit (sp + 0x4d20#64) 0x40) := by
    rw [show (0x200 : Nat) = 0x1c0 + 0x40 from rfl,
        AtomSep.ptsToUninit_add (addr := sp + 0x4b60#64) (by decide),
        show (sp + 0x4b60#64) + 0x1c0#64 = sp + 0x4d20#64 by rw [BitVec.add_assoc]; rfl]
  have h5800_s : ptsToUninit (sp + 0x5800#64) 0x440 =
      (ptsToUninit (sp + 0x5800#64) 0x200 ∗ ptsToUninit (sp + 0x5a00#64) 0x240) := by
    rw [show (0x440 : Nat) = 0x200 + 0x240 from rfl,
        AtomSep.ptsToUninit_add (addr := sp + 0x5800#64) (by decide),
        show (sp + 0x5800#64) + 0x200#64 = sp + 0x5a00#64 by rw [BitVec.add_assoc]; rfl]
  have h5e00_s : ptsToUninit (sp + 0x5e00#64) 0x400 =
      (ptsToUninit (sp + 0x5e00#64) 0x200 ∗ ptsToUninit (sp + 0x6000#64) 0x200) := by
    rw [show (0x400 : Nat) = 0x200 + 0x200 from rfl,
        AtomSep.ptsToUninit_add (addr := sp + 0x5e00#64) (by decide),
        show (sp + 0x5e00#64) + 0x200#64 = sp + 0x6000#64 by rw [BitVec.add_assoc]; rfl]
  rw [h4b60_s, h5800_s, h5e00_s]
  -- 1. `step_reencV_prep` (`+0xb814 -> +0xbc84`):
  refine reaches_frame
    (step_reencV_prep hpl rb0 e2 m' hsp hsp_hi hrsp hm
      fun rb1 hm_b hm_r hsp1 hx8_1 hx9_1 hx10_1 hx11_1 hx12_1 hx13_1
          h19_1 _ _ _ _ _ _ _ _ _ h29_1 _ hv3_1 hv4_1 hv1_1 hv2_1 => ?_)
    (by sep_cancel; exact Entails.refl _)
  let mPoly16 : Poly16 := (decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c
  -- 2. `step_reencV_dot` (`+0xbc84 -> +0xc17c`):
  refine reaches_frame
    (step_reencV_dot (dqT0 := dqT0) (dqT1 := dqT1) (dqT2 := dqT2)
      (dqR0 := dqR0) (dqR1 := dqR1) (dqR2 := dqR2)
      rb1 t0 t1 t2 r0 r1 r2
      (PolyVec128 mPoly16 ⟨28, by decide⟩) (PolyVec128 mPoly16 ⟨29, by decide⟩)
      (PolyVec128 mPoly16 ⟨30, by decide⟩) (PolyVec128 mPoly16 ⟨31, by decide⟩)
      hsp1 hsp hx8_1 hx9_1 hx10_1 hx11_1 hx12_1 hx13_1 (h19_1.trans hr19)
      hv3_1 hv4_1 hv1_1 hv2_1 fun rbS_dot => ?_)
    (by sep_cancel; exact Entails.refl _)
  dsimp only
  let dot16 := polyAdd16 (polyAdd16 (neonPolyNttMul16 t0 r0) (neonPolyNttMul16 t1 r1))
    (neonPolyNttMul16 t2 r2)
  obtain ⟨hdot_b, hdot_r⟩ := vecDot3_polyAdd16_spec ht0 ht1 ht2 hr0 hr1 hr2 hrt0 hrt1 hrt2 hrr0 hrr1 hrr2
  have hdot_can := vecDotNtt_canonical 3 #[ft0, ft1, ft2] #[fr0, fr1, fr2]
  have hmMerge :
      (vec32SlotsFrom (sp + 0x4b60#64) .full (PolyVec128 mPoly16) 0 28 ∗
        ptsTo (sp + 0x4d20#64) .full (leBytes128 (PolyVec128 mPoly16 ⟨28, by decide⟩)) ∗
        ptsTo (sp + 0x4d30#64) .full (leBytes128 (PolyVec128 mPoly16 ⟨29, by decide⟩)) ∗
        ptsTo (sp + 0x4d40#64) .full (leBytes128 (PolyVec128 mPoly16 ⟨30, by decide⟩)) ∗
        ptsTo (sp + 0x4d50#64) .full (leBytes128 (PolyVec128 mPoly16 ⟨31, by decide⟩))) =
      ptsTo (sp + 0x4b60#64) .full (poly16ToBytes mPoly16) :=
    merge_mPoly_slots sp (PolyVec128 mPoly16)
  -- 3. `step_invNtt_v` (`+0xc17c -> +0xdaf8`):
  refine reaches_frame
    (step_invNtt_v (dq90 := dq90) (dqA0 := dqA0) hpl _ dot16 rfl hsp hdot_b.1 fun rbS_inv => ?_)
    (by
      refine Entails.trans (by sep_cancel; exact Entails.refl _ : _ ⊢
        (vec32SlotsFrom (sp + 0x4b60#64) .full (PolyVec128 mPoly16) 0 28 ∗
          ptsTo (sp + 0x4d20#64) .full (leBytes128 (PolyVec128 mPoly16 ⟨28, by decide⟩)) ∗
          ptsTo (sp + 0x4d30#64) .full (leBytes128 (PolyVec128 mPoly16 ⟨29, by decide⟩)) ∗
          ptsTo (sp + 0x4d40#64) .full (leBytes128 (PolyVec128 mPoly16 ⟨30, by decide⟩)) ∗
          ptsTo (sp + 0x4d50#64) .full (leBytes128 (PolyVec128 mPoly16 ⟨31, by decide⟩))) ∗ _) ?_
      rw [hmMerge]; sep_cancel; exact Entails.refl _)
  -- 4. `memcpy(sp + 0x5e00, sp + 0x5160, 0x200)` at `+0xdaf8`:
  let inv16 := neonInvNttMontgomery16 dot16
  apply bind_regs2; intro rbInv hrbInv
  refine reaches_frame
    (step_decaps_memcpy_uninit hpl .full (poly16ToBytes inv16)
      (off := 0xdaf8) (nextOff := 0xdafc)
      (r := { offset := 0xdaf8, kind := .call26, target := .sym "memcpy" false, addend := 0 })
      (rb := rbInv) (cap := cap)
      (hrel := cp1_hrel) (hw := cp1_hw)
      (hsp := by
        subst hrbInv
        dsimp only [invNttVExitRegs, Decaps768ReencVDot.reencVDotExitRegs,
          Decaps768ReencVDot.innerRegs, Decaps768ReencVDot.outerRegs]
        exact hsp)
      (hlen := by subst hrbInv; dsimp only [invNttVExitRegs]; exact poly16ToBytes_length inv16)
      (hdst_bnd := by
        subst hrbInv
        dsimp only [invNttVExitRegs, Decaps768ReencVDot.reencVDotExitRegs,
          Decaps768ReencVDot.innerRegs, Decaps768ReencVDot.outerRegs]
        rw [BitVec.toNat_add_of_lt (by simp; omega)]; simp; omega)
      (hsrc_bnd := by
        subst hrbInv
        dsimp only [invNttVExitRegs, Decaps768ReencVDot.reencVDotExitRegs,
          Decaps768ReencVDot.innerRegs, Decaps768ReencVDot.outerRegs]
        rw [BitVec.toNat_add_of_lt (by simp; omega)]; simp; omega)
      (hcont := fun rbCp1 hcs1 _ => ?_))
    (by
      subst hrbInv
      dsimp only [invNttVExitRegs, Decaps768ReencVDot.reencVDotExitRegs,
        Decaps768ReencVDot.innerRegs, Decaps768ReencVDot.outerRegs]
      sep_cancel; exact Entails.refl _)
  subst hrbInv
  dsimp only [invNttVExitRegs, Decaps768ReencVDot.reencVDotExitRegs,
    Decaps768ReencVDot.innerRegs, Decaps768ReencVDot.outerRegs] at hcs1 ⊢
  have hspCp1 : rbCp1.sp = sp := hcs1.sp_eq
  have h19Cp1 : rbCp1.x19 = sp + 0x5e00#64 := hcs1.x19_eq
  have h29Cp1 : rbCp1.x29 = rb0.x29 := hcs1.x29_eq.trans h29_1
  -- 5. Setup `+0xdafc .. +0xdb30` (`addSetupAtom`):
  refine with_decaps_subAtom (idx := 605) (start := 0xdafc) (len := 0x0034) (endOff := 0xdb30)
    addSetup_sub (by decide) fun plSubA exitSubA => ?_
  rcases rbCp1 with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, rx19, x20, x21, x22, x23, x24, x25, x26, x27, x28, rx29, x30, rsp, pst, fpsr, sr⟩
  dsimp only at hspCp1 h19Cp1 h29Cp1; rw [hspCp1, h19Cp1]
  decaps_fast_steps to 0x0034
  refine exitSubA _ _ (by sep_cancel; exact Entails.refl _) ?_
  -- 6. Loop `+0xdb30 .. +0xdbbc` (`addLoopAtom`):
  rw [show poly16ToBytes inv16 = Decaps768Defs.vec32ToBytes (PolyVec128 inv16) from rfl,
      show poly16ToBytes e2 = Decaps768Defs.vec32ToBytes (PolyVec128 e2) from rfl,
      show poly16ToBytes mPoly16 = Decaps768Defs.vec32ToBytes (PolyVec128 mPoly16) from rfl,
      ptsTo_vec32ToBytes_eq_pairs32 (sp + 0x5e00#64) .full (PolyVec128 inv16),
      ptsTo_vec32ToBytes_eq_pairs32 (sp + 0x6000#64) .full (PolyVec128 e2),
      ptsTo_vec32ToBytes_eq_pairs32 (sp + 0x4b60#64) .full (PolyVec128 mPoly16)]
  refine bind_regs_any (by sep_cancel; exact Entails.refl _) fun rbPreB hrbPreB => ?_
  refine with_decaps_subAtom (idx := 606) (start := 0xdb30) (len := 0x008c) (endOff := 0xdbbc)
    addLoop_sub (by decide) fun plSubB exitSubB => ?_
  refine reaches_frame
    (step_add_loop_from (dqE2 := .full) (dqM := .full) inv16 e2 mPoly16 hsp hsp_hi 16 0
      (rb := rbPreB) rfl (by decide)
      (by subst hrbPreB; rfl)
      (by subst hrbPreB; change (sp + 0x5e00#64) + 16#64 = ((sp + 0x5e00#64) + 0#64) + 16#64; simp only [BitVec.add_assoc, BitVec.add_zero])
      (by subst hrbPreB; change ((sp + 0x4000#64) + 0xb60#64) + 16#64 = ((sp + 0x4b60#64) + 0#64) + 16#64; simp only [BitVec.add_assoc, BitVec.add_zero]; rfl)
      (by subst hrbPreB; change (sp + 0x6000#64) + 16#64 = ((sp + 0x6000#64) + 0#64) + 16#64; simp only [BitVec.add_assoc, BitVec.add_zero])
      (by subst hrbPreB; rfl) (by subst hrbPreB; rfl) (by subst hrbPreB; rfl)
      (by subst hrbPreB; rfl) (by subst hrbPreB; rfl)
      (by subst hrbPreB; dsimp only; decide) (by subst hrbPreB; dsimp only; decide)
      fun rbAdd gspAdd _ _ _ _ _ _ _ _ _ _ g29Add _ => ?_)
    (by subst hrbPreB; sep_cancel; exact Entails.refl _)
  subst hrbPreB
  refine exitSubB _ _ (by sep_cancel; exact Entails.refl _) ?_
  have h29Add : rbAdd.x29 = rb0.x29 := g29Add.trans h29Cp1
  -- 7. Setup `+0xdbbc .. +0xdc04` (`ser4SetupSubAtom`):
  let plSubC := shiftPlSub pl (subRelId 607) decapsulateNeonAtom.id 0xdbbc
  obtain ⟨h5d0_al, h5d0_bd⟩ :
      (plSubC.atomAddr libcrux_ml_kem_cst16_off5d0Atom.id).toNat % 16 = 0 ∧
      (plSubC.atomAddr libcrux_ml_kem_cst16_off5d0Atom.id).toNat + 16 ≤ 2 ^ 64 :=
    rodata16_facts hpl libcrux_ml_kem_cst16_off5d0Atom.id
  have hCtxC : Decaps768LoadedCtx pl ⊢
      ptsTo (plSubC.atomAddr libcrux_ml_kem_cst16_off5d0Atom.id) .discarded
        libcrux_ml_kem_cst16_off5d0Atom.bytes :=
    ctx_cst5d0 rfl
  refine with_decaps_subAtomRel (idx := 607) (start := 0xdbbc) (len := 0x0048) (endOff := 0xdc04)
    ser4Setup_sub hCtxC (by decide) fun exitSubC => ?_
  rcases rbAdd with ⟨ax0, ax1, ax2, ax3, ax4, ax5, ax6, ax7, ax8, ax9, ax10, ax11, ax12, ax13,
    ax14, ax15, ax16, ax17, ax18, ax19, ax20, ax21, ax22, ax23, ax24, ax25, ax26, ax27, ax28,
    ax29, ax30, arsp, apst, afpsr, asr⟩
  dsimp only at gspAdd h29Add; rw [gspAdd]
  decaps_fast_steps to 0x0048
  refine exitSubC _ _ (by sep_cancel; exact Entails.refl _) ?_
  -- 8. Loop `+0xdc04 .. +0xdcd4` (`ser4LoopAtom`):
  let v16 := reencVPoly16 inv16 e2 mPoly16
  have huninit8 : ptsToUninit (sp + 0x4ab0#64) 0x80 =
      uninitSlots (sp + 0x4ab0#64) 0 8 16 := by
    simpa [BitVec.add_assoc] using ptsToUninit_eq_uninitSlots (sp + 0x4ab0#64) 0 8 16 (by omega)
  rw [huninit8]
  refine bind_regs_any (by sep_cancel; exact Entails.refl _) fun rbPreD hrbPreD => ?_
  refine with_decaps_subAtom (idx := 608) (start := 0xdc04) (len := 0x00d0) (endOff := 0xdcd4)
    ser4Loop_sub (by decide) fun plSubD exitSubD => ?_
  refine reaches_frame
    (step_ser4_loop_from (dqV := .full) v16 hsp hsp_hi 16 0
      (rb := rbPreD) rfl (by decide)
      (by subst hrbPreD; rfl)
      (by subst hrbPreD; change ((sp + 0x5000#64) + 0xe00#64) + 16#64 = ((sp + 0x5e00#64) + 0#64) + 16#64; simp only [BitVec.add_assoc, BitVec.add_zero]; rfl)
      (by subst hrbPreD; rfl)
      (by subst hrbPreD; change (sp + 0x4000#64) + 0x6f0#64 = _; simp only [BitVec.add_assoc]; rfl)
      (by subst hrbPreD; dsimp only; rfl)
      (by subst hrbPreD; dsimp only)
      (by subst hrbPreD; dsimp only)
      (by subst hrbPreD; dsimp only)
      (by subst hrbPreD; dsimp only)
      (by subst hrbPreD; exact cst5d0_word)
      fun rbSer gspSer _ _ _ _ _ _ _ _ _ _ g29Ser _ => ?_)
    (by subst hrbPreD; sep_cancel; exact Entails.refl _)
  subst hrbPreD
  refine exitSubD _ _ (by sep_cancel; exact Entails.refl _) ?_
  have h29Ser : rbSer.x29 = rb0.x29 := g29Ser.trans h29Add
  let ct2' := compressAndEncode 4
    (polyAdd (polyAdd (polyInvNtt (vecDotNtt 3 #[ft0, ft1, ft2] #[fr0, fr1, fr2])) fe2)
      (decodeAndDecompress 1 m'))
  have hct2Eq : ((List.range 16).map (ser4ChunkAt v16)).flatten = ct2' := by
    with_unfolding_all
      exact reencV_compress4_eq_polyAdd hdot_b hdot_r hdot_can he2_b he2_r hm_b hm_r
  have houtMerge : outSlots8 (sp + 0x4ab0#64) (ser4ChunkAt v16) 0 16 =
      ptsTo (sp + 0x4ab0#64) .full ct2' := by
    rw [outSlots8_eq_ptsTo _ _ (fun c _ => ser4ChunkAt_length v16 c) 0 16 (by decide)]
    simp only [Nat.mul_zero, BitVec.add_zero, Nat.zero_add]
    rw [hct2Eq]
  have hct2Len : ct2'.length = 128 := by
    rw [← hct2Eq]
    simpa using list_flatten_length_8 (ser4ChunkAt v16) (fun c _ => ser4ChunkAt_length v16 c) 0 16 (by decide)
  have hctMerge :
      (ptsTo (sp + 0x46f0#64) .full ct1' ∗ ptsTo (sp + 0x4ab0#64) .full ct2') =
        ptsTo (sp + 0x46f0#64) .full (ct1' ++ ct2') := by
    have had : sp + 0x4ab0#64 = (sp + 0x46f0#64) + BitVec.ofNat 64 ct1'.length := by
      rw [hct1', BitVec.add_assoc]; rfl
    rw [had, ← AtomSep.ptsTo_append (by rw [hct1', hct2Len]; omega)]
  -- 9. Prep `+0xdcd4 .. +0xdce8` + `memcpy(sp + 0x5800, sp + 0x46f0, 0x440)` at `+0xdce8`:
  refine with_decaps_subAtom (idx := 609) (start := 0xdcd4) (len := 0x0014) (endOff := 0xdce8)
    ct2CopyPrep_sub (by decide) fun plSubE exitSubE => ?_
  rcases rbSer with ⟨sx0, sx1, sx2, sx3, sx4, sx5, sx6, sx7, sx8, sx9, sx10, sx11, sx12, sx13,
    sx14, sx15, sx16, sx17, sx18, sx19, sx20, sx21, sx22, sx23, sx24, sx25, sx26, sx27, sx28,
    sx29, sx30, srsp, spst, sfpsr, ssr⟩
  dsimp only at gspSer h29Ser; rw [gspSer]
  decaps_fast_steps to 0x0014
  refine exitSubE _ _ (by sep_cancel; exact Entails.refl _) ?_
  have hx0E : Add.add (sp + 0x5000#64) 0x800#64 = sp + 0x5800#64 := by
    change (sp + 0x5000#64) + 0x800#64 = _; rw [BitVec.add_assoc]; rfl
  have hx1E : Add.add (sp + 0x4000#64) 0x6f0#64 = sp + 0x46f0#64 := by
    change (sp + 0x4000#64) + 0x6f0#64 = _; rw [BitVec.add_assoc]; rfl
  refine bind_regs_any (by sep_cancel; exact Entails.refl _) fun rbPreE hrbPreE => ?_
  refine reaches_frame
    (step_decaps_memcpy_uninit hpl .full (ct1' ++ ct2')
      (off := 0xdce8) (nextOff := 0xdcec)
      (r := { offset := 0xdce8, kind := .call26, target := .sym "memcpy" false, addend := 0 })
      (rb := rbPreE) (cap := cap)
      (hrel := cp2_hrel) (hw := cp2_hw)
      (hsp := by subst hrbPreE; exact hsp)
      (hlen := by subst hrbPreE; dsimp only; rw [List.length_append, hct1', hct2Len]; rfl)
      (hdst_bnd := by
        subst hrbPreE; dsimp only
        rw [hx0E, BitVec.toNat_add_of_lt (by simp; omega)]; simp; omega)
      (hsrc_bnd := by
        subst hrbPreE; dsimp only
        rw [hx1E, BitVec.toNat_add_of_lt (by simp; omega)]; simp; omega)
      (hcont := fun rbOut hcsOut _ => ?_))
    (by
      subst hrbPreE; dsimp only
      rw [houtMerge]
      refine Entails.trans (by sep_cancel; exact Entails.refl _ : _ ⊢
        (ptsTo (sp + 0x46f0#64) .full ct1' ∗ ptsTo (sp + 0x4ab0#64) .full ct2') ∗
        (ptsToUninit (sp + 0x5800#64) 0x200 ∗ ptsToUninit (sp + 0x5a00#64) 0x240) ∗ _) ?_
      rw [hctMerge, ← h5800_s, ← hx0E, ← hx1E]
      sep_cancel; exact Entails.refl _)
  subst hrbPreE; dsimp only at hcsOut ⊢
  rw [hx0E, hx1E,
      ← ptsTo_vec32ToBytes_eq_pairs32 (sp + 0x5e00#64) .full (PolyVec128 v16),
      ← ptsTo_vec32ToBytes_eq_pairs32 (sp + 0x6000#64) .full (PolyVec128 e2),
      ← ptsTo_vec32ToBytes_eq_pairs32 (sp + 0x4b60#64) .full (PolyVec128 mPoly16)]
  open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (reaches_forget_ptsTo) in
  have h8e0 : (leBytes128 (dup8x16 20159#16)).length = 16 := AtomSep.length_leBytes128 _
  have h930 : (leBytes128 (dup8x16 3329#16)).length = 16 := AtomSep.length_leBytes128 _
  have hlen512 : ∀ v : Fin 32 → BitVec 128, (Decaps768Defs.vec32ToBytes v).length = 0x200 :=
    Decaps768Defs.vec32ToBytes_length
  refine Decaps768Defs.reaches_forget_ptsTo (addr := sp + 0x8e0#64) (by sep_cancel; exact Entails.refl _) ?_
  refine Decaps768Defs.reaches_forget_ptsTo (addr := sp + 0x930#64) (by sep_cancel; exact Entails.refl _) ?_
  refine Decaps768Defs.reaches_forget_ptsTo (addr := sp + 0x4b60#64) (by sep_cancel; exact Entails.refl _) ?_
  refine Decaps768Defs.reaches_forget_ptsTo (addr := sp + 0x5160#64) (by sep_cancel; exact Entails.refl _) ?_
  refine Decaps768Defs.reaches_forget_ptsTo (addr := sp + 0x5e00#64) (by sep_cancel; exact Entails.refl _) ?_
  refine Decaps768Defs.reaches_forget_ptsTo (addr := sp + 0x6000#64) (by sep_cancel; exact Entails.refl _) ?_
  rw [h8e0, h930, hlen512, hlen512, hlen512, hlen512]
  refine Reaches.mono_pre ?_ (hNext rbOut hcsOut.sp_eq (hcsOut.x29_eq.trans h29Ser))
  have hm880 :
      (ptsToUninit (sp + 0x880#64) 96 ∗
        ptsToUninit (sp + 0x8e0#64) 16 ∗
        ptsToUninit (sp + 0x8f0#64) 64 ∗
        ptsToUninit (sp + 0x930#64) 16 ∗
        ptsToUninit (sp + 0x940#64) 16) =
      ptsToUninit (sp + 0x880#64) 208 := by
    rw [show (208 : Nat) = 96 + (16 + (64 + (16 + 16))) from rfl,
        AtomSep.ptsToUninit_add (by decide),
        show (sp + 0x880#64) + 96#64 = sp + 0x8e0#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (by decide),
        show (sp + 0x8e0#64) + 16#64 = sp + 0x8f0#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (by decide),
        show (sp + 0x8f0#64) + 64#64 = sp + 0x930#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (by decide),
        show (sp + 0x930#64) + 16#64 = sp + 0x940#64 by rw [BitVec.add_assoc]; rfl]
  rw [← hm880, h5e00_s]
  sep_cancel

end TopIrred

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencV
