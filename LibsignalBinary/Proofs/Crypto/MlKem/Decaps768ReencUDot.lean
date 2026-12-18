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
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DotBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNtt12
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNtt12

/-!
# Per-Row 3-Way NTT Dot Product `[0x9af8 .. 0x9e54]` (`Decaps768ReencUDot`)

Proves `step_reencU_dot_row` (`+0x9af8 -> +0x9e54`) via `Decaps768DotBase` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUDot

open Arm64 (leBytes16 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails MachineRegs Reaches subPState regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16 neonPolyNttMul16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdAdd8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (polyAdd16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom zetasAtom Decaps768LoadedCtx Decaps768RodataCtx
  reaches_with_subCtx reaches_forget_ptsTo vec32ToBytes poly16ToBytes vec16PairsFrom
  ptsTo_vec32ToBytes_eq_pairs32 uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc (decapsNeon_len with_decaps_subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure (
  hwNttMulOut0 hwNttMulOut1 zeroPoly16 simdAdd8h_comm_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DotBase (
  bind_regs_after_ctx bind_regs_after_code2 drop_discarded4
  zetaTableAt_zext32_ne_0x8000 trunc16_zext64_16 neg32_zext64_trunc16' hwNttZetaVec_fold
  mono_first hwNttMulOut0_eq_mod hwNttMulOut1_eq_mod
  vec16PairsFrom_succ vec16PairsFrom_append1 vec16PairsFrom_split_at
  vec16Pairs_to_vec32Slots vec32Slots_to_poly16 poly16_to_vec32Slots
  bne_0x200_true_of_lt tempZero32_to_pairs step_dot_inner16 step_dot_outer3
)

@[expose] def outerRegs (rb0 rbS : MachineRegs) (pl : LinkPlacement)
    (sp uAddr aRowAddr x11Val jOff aPtr : BitVec 64) : MachineRegs :=
  { rb0 with
    sp := sp, x0 := rbS.x0, x1 := pl.atomAddr zetasAtom.id + 134#64,
    x2 := rbS.x2, x3 := rbS.x3, x4 := rbS.x4, x5 := rbS.x5, x6 := rbS.x6, x7 := rbS.x7,
    x9 := aPtr, x11 := x11Val, x13 := rbS.x13, x14 := sp + 0x4b60#64,
    x15 := 62209#64, x16 := 3329#64, x17 := sp + 0x2ed0#64, x20 := sp + 0x5800#64,
    x26 := uAddr, x27 := jOff, x28 := aRowAddr, x30 := rbS.x30,
    pstate := rbS.pstate, fpsr := rbS.fpsr,
    simd := { rb0.simd with
      v0 := 0#128, v1 := rbS.simd.v1, v2 := rbS.simd.v2, v3 := rbS.simd.v3, v4 := rbS.simd.v4,
      v5 := rbS.simd.v5, v6 := rbS.simd.v6, v7 := rbS.simd.v7, v16 := rbS.simd.v16,
      v17 := rbS.simd.v17, v18 := rbS.simd.v18, v19 := rbS.simd.v19, v20 := rbS.simd.v20, v21 := rbS.simd.v21 } }

@[expose] def innerRegs (rb0 rbS : MachineRegs) (pl : LinkPlacement)
    (sp uAddr aRowAddr x11Val jOffNext aPtr rPtr innerOff zCur : BitVec 64) : MachineRegs :=
  { outerRegs rb0 rbS pl sp uAddr aRowAddr x11Val jOffNext aPtr with
    x0 := rPtr, x13 := zCur, x30 := innerOff,
    simd := { (outerRegs rb0 rbS pl sp uAddr aRowAddr x11Val jOffNext aPtr).simd with
      v16 := if innerOff = 0#64 then rbS.simd.v16 else dup8x16 3329#16,
      v18 := if innerOff = 0#64 then rbS.simd.v18 else dup8x16 62209#16 } }

private abbrev hdrAtom : CodeAtom := subAtom 640
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x9af8 0x0010)
private abbrev loopAtom : CodeAtom := subAtom 641
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x9b08 0x034c)
#derive_code_word_tree loopAtom

/-! ## 1. Inner Iteration (`0x090 .. 0x1bc`) & Outer Iteration (`0x000 .. 0x348`) -/

set_option maxHeartbeats 400000 in
set_option maxRecDepth 200000 in
private theorem step_inner_iter_zptr {onExit : ProcessOutcome → Prop} {plSub pl : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp uAddr aRowAddr x11Val jOffNext aPtr rPtr zPtr : BitVec 64}
    {dqA dqR : Dfrac} (lhs rhs : Poly16) {c : Nat} (hc : c < 16)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr loopAtom.id + 0x1bc#64)
        (CodeAtomLoaded loopAtom plSub ∗
          regsOwn { innerRegs rb0 rbS' pl sp uAddr aRowAddr x11Val jOffNext aPtr rPtr
              (BitVec.ofNat 64 (32 * c) + 32#64) ((zPtr + 8#64) + 6#64) with
            pstate := subPState (BitVec.ofNat 64 (32 * c) + 32#64) 0x200#64 } ∗
          vec16PairsFrom aPtr dqA (PolyVec128 lhs) 0 16 ∗
          vec16PairsFrom rPtr dqR (PolyVec128 rhs) 0 16 ∗
          vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 (c + 1) ∗
          vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 zeroPoly16) (c + 1) (16 - (c + 1)) ∗ R) post) :
    Reaches onExit (plSub.atomAddr loopAtom.id + 0x090#64)
      (CodeAtomLoaded loopAtom plSub ∗
        regsOwn (innerRegs rb0 rbS pl sp uAddr aRowAddr x11Val jOffNext aPtr rPtr
          (BitVec.ofNat 64 (32 * c)) (zPtr + 6#64)) ∗
        ptsTo zPtr .discarded (leBytes16 (zetaTableAt (64 + 4 * c))) ∗
        ptsTo (zPtr + 2#64) .discarded (leBytes16 (zetaTableAt (64 + 4 * c + 1))) ∗
        ptsTo (zPtr + 4#64) .discarded (leBytes16 (zetaTableAt (64 + 4 * c + 2))) ∗
        ptsTo (zPtr + 6#64) .discarded (leBytes16 (zetaTableAt (64 + 4 * c + 3))) ∗
        vec16PairsFrom aPtr dqA (PolyVec128 lhs) 0 16 ∗
        vec16PairsFrom rPtr dqR (PolyVec128 rhs) 0 16 ∗
        vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 c ∗
        vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 zeroPoly16) c (16 - c) ∗ R) post := by
  have hc_ne0 : BitVec.ofNat 64 (32 * c) + 32#64 ≠ 0#64 :=
    (by decide : ∀ k : Fin 16, BitVec.ofNat 64 (32 * k.1) + 32#64 ≠ 0#64) ⟨c, hc⟩
  rw [show 16 - c = (16 - (c + 1)) + 1 by omega,
      vec16PairsFrom_succ (sp + 0x2ed0#64) .full (PolyVec128 zeroPoly16) c (16 - (c + 1)),
      vec16PairsFrom_split_at aPtr dqA (PolyVec128 lhs) hc,
      vec16PairsFrom_split_at rPtr dqR (PolyVec128 rhs) hc]
  unfold innerRegs outerRegs
  ntt768_chunk_steps (chunk := 4, latch := false) to 0x098; sym_branch hbr1
  · change (_ == 0x8000#32) = true at hbr1; rw [zetaTableAt_zext32_ne_0x8000 (by omega)] at hbr1; cases hbr1
  · ntt768_chunk_steps (chunk := 4, latch := false) to 0x0a4; sym_branch hbr2
    · change (_ == 0x8000#32) = true at hbr2; rw [zetaTableAt_zext32_ne_0x8000 (by omega)] at hbr2; cases hbr2
    · ntt768_chunk_steps (chunk := 4, latch := false) to 0x0b0; sym_branch hbr3
      · change (_ == 0x8000#32) = true at hbr3; rw [zetaTableAt_zext32_ne_0x8000 (by omega)] at hbr3; cases hbr3
      · ntt768_chunk_steps (chunk := 4, latch := false) to 0x0bc; sym_branch hbr4
        · change (_ == 0x8000#32) = true at hbr4; rw [zetaTableAt_zext32_ne_0x8000 (by omega)] at hbr4; cases hbr4
        · decaps_fast_steps to 0x1bc
          refine drop_discarded4 (zPtr := zPtr) (by sep_cancel; exact Entails.refl _) ?_
          apply bind_regs_after_ctx; intro rbS' hrb
          have hrg : rbS' = { innerRegs rb0 rbS' pl sp uAddr aRowAddr x11Val jOffNext aPtr rPtr
              (BitVec.ofNat 64 (32 * c) + 32#64) ((zPtr + 8#64) + 6#64) with
            pstate := subPState (BitVec.ofNat 64 (32 * c) + 32#64) 0x200#64 } := by
            subst hrb; unfold innerRegs outerRegs
            simp only [hc_ne0, ↓reduceIte, show zPtr + BitVec.ofNat 64 (6 + 8) = (zPtr + 8#64) + 6#64 by rw [BitVec.add_assoc]; rfl]; rfl
          have hnx := hNext rbS'; rw [← hrg] at hnx
          refine Reaches.mono_pre ?_ hnx
          rw [vec16PairsFrom_split_at aPtr dqA (PolyVec128 lhs) hc,
              vec16PairsFrom_split_at rPtr dqR (PolyVec128 rhs) hc]
          change (CodeAtomLoaded loopAtom plSub ∗ regsOwn rbS' ∗
            ptsTo ((sp + 0x2ed0#64) + BitVec.ofNat 64 (32 * c)) .full
              (leBytes128 (hwNttMulOut0 _ _ _ _ _ _) ++ leBytes128 (hwNttMulOut1 _ _ _ _ _ _)) ∗ _) ⊢ _
          simp only [trunc16_zext64_16, neg32_zext64_trunc16', hwNttZetaVec_fold]
          rw [hwNttMulOut0_eq_mod lhs rhs hc, hwNttMulOut1_eq_mod lhs rhs hc,
              ← vec16PairsFrom_append1 (sp + 0x2ed0#64) .full (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 c]
          simp only [Nat.zero_add]; sep_perm

private theorem poly16ToBytes_eq_vec32 (p : Poly16) : poly16ToBytes p = vec32ToBytes (PolyVec128 p) := rfl

section OuterAddIrred
attribute [local irreducible] poly16ToBytes vec32ToBytes PolyVec128 neonPolyNttMul16 polyAdd16 zeroPoly16 vec16PairsFrom

set_option maxHeartbeats 800000 in
set_option maxRecDepth 200000 in
private theorem step_outer_iter_add {onExit : ProcessOutcome → Prop} {plSub pl : LinkPlacement}
    (rb0 rbS1 : MachineRegs) {sp uAddr aRowAddr x11Val jOff aPtr : BitVec 64}
    (mulOut acc : Poly16) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr loopAtom.id + 0x348#64)
        (CodeAtomLoaded loopAtom plSub ∗
          regsOwn { innerRegs rb0 rbS' pl sp uAddr aRowAddr x11Val (jOff + 0x200#64)
              (aPtr + 0x200#64) ((sp + 0x4b60#64) + jOff) 0x200#64
              ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64) with
            pstate := subPState (jOff + 0x200#64) 0x600#64 } ∗
          ptsToUninit (sp + 0x2ed0#64) 512 ∗
          ptsTo uAddr .full (poly16ToBytes (polyAdd16 acc mulOut)) ∗ R) post) :
    Reaches onExit (plSub.atomAddr loopAtom.id + 0x1c0#64)
      (CodeAtomLoaded loopAtom plSub ∗
        regsOwn (innerRegs rb0 rbS1 pl sp uAddr aRowAddr x11Val (jOff + 0x200#64) aPtr
          ((sp + 0x4b60#64) + jOff) 0x200#64
          ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64)) ∗
        vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 mulOut) 0 16 ∗
        ptsTo uAddr .full (poly16ToBytes acc) ∗ R) post := by
  refine Reaches.mono_pre
    (mono_first (by sep_cancel; exact Entails.refl _) (vec16Pairs_to_vec32Slots (sp + 0x2ed0#64) mulOut)
      (mono_first (by sep_cancel; exact Entails.refl _) (poly16_to_vec32Slots uAddr acc) (Entails.refl _))) ?_
  dsimp only [Decaps768Defs.vec32SlotsFrom]
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp]
  unfold innerRegs outerRegs; u_raw_steps to 0x2c0; u_raw_steps to 0x348
  simp only [BitVec.add_zero]
  have hFoldTemp := vec32Slots_to_poly16 (sp + 0x2ed0#64) mulOut
  dsimp only [Decaps768Defs.vec32SlotsFrom] at hFoldTemp
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp] at hFoldTemp
  refine Reaches.mono_pre (mono_first (by sep_cancel; exact Entails.refl _) hFoldTemp (Entails.refl _)) ?_
  refine reaches_forget_ptsTo (addr := sp + 0x2ed0#64) (bs := poly16ToBytes mulOut)
    (by sep_cancel; exact Entails.refl _) ?_
  rw [Decaps768Defs.poly16ToBytes_length]
  apply bind_regs_after_code2; intro rbS2 hrb2
  have hadd := simdAdd8h_comm_polyVec128 acc mulOut
  have hFoldU := vec32Slots_to_poly16 uAddr (polyAdd16 acc mulOut)
  dsimp only [Decaps768Defs.vec32SlotsFrom] at hFoldU
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, BitVec.add_zero, AtomSep.sepConj_emp, ← hadd] at hFoldU
  have h200_ne0 : (0x200#64 : BitVec 64) ≠ 0#64 := by decide
  have hrg2 : rbS2 = { innerRegs rb0 rbS2 pl sp uAddr aRowAddr x11Val (jOff + 0x200#64)
      (aPtr + 0x200#64) ((sp + 0x4b60#64) + jOff) 0x200#64
      ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64) with
    pstate := subPState (jOff + 0x200#64) 0x600#64 } := by
    subst hrb2; unfold innerRegs outerRegs; simp only [h200_ne0, ↓reduceIte]
    rw [BitVec.add_assoc sp 0x4b60#64 jOff,
        show (pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64 = pl.atomAddr zetasAtom.id + 262#64 by rw [BitVec.add_assoc]; rfl]; rfl
  have hnx := hNext rbS2; rw [← hrg2] at hnx
  exact Reaches.mono_pre (mono_first (by sep_cancel; exact Entails.refl _) hFoldU (by sep_cancel)) hnx

end OuterAddIrred

section OuterIrred
attribute [local irreducible] poly16ToBytes vec32ToBytes PolyVec128 neonPolyNttMul16 polyAdd16 zeroPoly16 vec16PairsFrom

set_option maxHeartbeats 800000 in
set_option maxRecDepth 200000 in
private theorem step_outer_iter {onExit : ProcessOutcome → Prop} {plSub pl : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp uAddr aRowAddr x11Val jOff aPtr : BitVec 64}
    {dqA dqR : Dfrac} (lhs rhs acc : Poly16) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      let nextAcc := polyAdd16 acc (neonPolyNttMul16 lhs rhs)
      Reaches onExit (plSub.atomAddr loopAtom.id + 0x348#64)
        (CodeAtomLoaded loopAtom plSub ∗ RODataAtomLoaded zetasAtom pl ∗
          regsOwn { innerRegs rb0 rbS' pl sp uAddr aRowAddr x11Val (jOff + 0x200#64)
              (aPtr + 0x200#64) ((sp + 0x4b60#64) + jOff) 0x200#64
              ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64) with
            pstate := subPState (jOff + 0x200#64) 0x600#64 } ∗
          ptsTo aPtr dqA (poly16ToBytes lhs) ∗ ptsTo ((sp + 0x4b60#64) + jOff) dqR (poly16ToBytes rhs) ∗
          ptsToUninit (sp + 0x2ed0#64) 512 ∗ ptsTo uAddr .full (poly16ToBytes nextAcc) ∗ R) post) :
    Reaches onExit (plSub.atomAddr loopAtom.id + 0x000#64)
      (CodeAtomLoaded loopAtom plSub ∗ RODataAtomLoaded zetasAtom pl ∗
        regsOwn (outerRegs rb0 rbS pl sp uAddr aRowAddr x11Val jOff aPtr) ∗
        ptsTo aPtr dqA (poly16ToBytes lhs) ∗ ptsTo ((sp + 0x4b60#64) + jOff) dqR (poly16ToBytes rhs) ∗
        ptsToUninit (sp + 0x2ed0#64) 512 ∗ ptsTo uAddr .full (poly16ToBytes acc) ∗ R) post := by
  have huTemp : ptsToUninit (sp + 0x2ed0#64) 512 = uninitSlots (sp + 0x2ed0#64) 0 16 32 := by
    simpa [BitVec.add_zero] using ptsToUninit_eq_uninitSlots (sp + 0x2ed0#64) 0 16 32 (by decide)
  dsimp only [uninitSlots] at huTemp
  simp only [Nat.reduceAdd, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp] at huTemp
  rw [huTemp]; unfold outerRegs; decaps_fast_steps to 0x090
  have hpL := poly16ToBytes_eq_vec32 lhs; have hpR := poly16ToBytes_eq_vec32 rhs
  rw [hpL, hpR, ptsTo_vec32ToBytes_eq_pairs32 aPtr dqA (PolyVec128 lhs),
      ptsTo_vec32ToBytes_eq_pairs32 ((sp + 0x4b60#64) + jOff) dqR (PolyVec128 rhs)]
  apply bind_regs_after_ctx; intro rbS0 hrb0
  have hrg0 : rbS0 = innerRegs rb0 rbS0 pl sp uAddr aRowAddr x11Val (jOff + 0x200#64) aPtr
      ((sp + 0x4b60#64) + jOff) 0#64 ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 128) + 6#64) := by
    subst hrb0; unfold innerRegs outerRegs
    rw [show pl.atomAddr zetasAtom.id + 134#64 = (pl.atomAddr zetasAtom.id + BitVec.ofNat 64 128) + 6#64 by rw [BitVec.add_assoc]; rfl]; rfl
  have ht0 := tempZero32_to_pairs (sp + 0x2ed0#64) (neonPolyNttMul16 lhs rhs)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at ht0
  rw [hrg0]
  refine Reaches.mono_pre (mono_first (by sep_cancel; exact Entails.refl _) ht0 (by sep_cancel))
    (step_dot_inner16 (loopAtom := loopAtom) (plSub := plSub) (pl := pl)
      (lhsPtr := aPtr) (rhsPtr := (sp + 0x4b60#64) + jOff) (tmpPtr := sp + 0x2ed0#64)
      (innerOff := 0x090#64) (brOff := 0x1bc#64) (exitOff := 0x1c0#64)
      (dqL := dqA) (dqR := dqR)
      lhs rhs (fun r off z => innerRegs rb0 r pl sp uAddr aRowAddr x11Val (jOff + 0x200#64) aPtr ((sp + 0x4b60#64) + jOff) off z)
      (R := ptsTo uAddr .full (poly16ToBytes acc) ∗ R) rbS0
      (fun c hc zPtr r R' h => step_inner_iter_zptr rb0 r lhs rhs hc h)
      (fun c hc r zCur R' h => by
        unfold innerRegs outerRegs at h ⊢; sym_branch hbr
        · exact h
        · rw [bne_0x200_true_of_lt hc] at hbr; cases hbr)
      (fun r zCur R' h => by
        unfold innerRegs outerRegs at h ⊢; sym_branch hbr
        rw [show BitVec.ofNat 64 (32 * 15) + 32#64 = 0x200#64 by decide]; exact h)
      fun rbS1 => ?_)
  rw [← ptsTo_vec32ToBytes_eq_pairs32 aPtr dqA (PolyVec128 lhs), ← hpL,
      ← ptsTo_vec32ToBytes_eq_pairs32 ((sp + 0x4b60#64) + jOff) dqR (PolyVec128 rhs), ← hpR]
  refine Reaches.mono_pre (by sep_perm)
    (step_outer_iter_add (plSub := plSub) (pl := pl) (uAddr := uAddr) (aRowAddr := aRowAddr)
      (x11Val := x11Val) (jOff := jOff) (aPtr := aPtr) rb0 rbS1 (neonPolyNttMul16 lhs rhs) acc hsp
      (R := RODataAtomLoaded zetasAtom pl ∗ ptsTo aPtr dqA (poly16ToBytes lhs) ∗
        ptsTo ((sp + 0x4b60#64) + jOff) dqR (poly16ToBytes rhs) ∗ R)
      fun rbS' => Reaches.mono_pre (by sep_perm) (hNext rbS'))

private theorem bind_regs_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pl : LinkPlacement} {P : SepProp} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpull : P ⊢ Decaps768LoadedCtx pl ∗ regsOwn rb ∗ R)
    (h : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hpull (h rb rfl)

/-! ## 2. Per-Row 3-Way NTT Dot Product (`+0x9af8` -> `+0x9e54`) -/

set_option maxHeartbeats 400000 in
theorem step_reencU_dot_row {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp uAddr aRowAddr : BitVec 64} {i : Nat}
    {dqA0 dqA1 dqA2 dqR0 dqR1 dqR2 : Dfrac} (a0 a1 a2 r0 r1 r2 : Poly16)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hi : i < 3) (hrbSp : rb0.sp = sp) (hsp : sp.toNat % 16 = 0)
    (huAddr : uAddr = sp + BitVec.ofNat 64 (0x5800 + 0x200 * i))
    (hx1 : rb0.x1 = pl.atomAddr zetasAtom.id + 134#64) (hx11 : rb0.x11 = BitVec.ofNat 64 i)
    (hx14 : rb0.x14 = sp + 0x4b60#64) (hx15 : rb0.x15 = 62209#64) (hx16 : rb0.x16 = 3329#64)
    (hx17 : rb0.x17 = sp + 0x2ed0#64) (hx20 : rb0.x20 = sp + 0x5800#64)
    (hx28 : rb0.x28 = aRowAddr) (hv0 : rb0.simd.v0 = 0#128)
    (hNext : ∀ rbOut : MachineRegs,
      let dot16 := polyAdd16 (polyAdd16 (neonPolyNttMul16 a0 r0) (neonPolyNttMul16 a1 r1)) (neonPolyNttMul16 a2 r2)
      rbOut.sp = sp → rbOut.x1 = pl.atomAddr zetasAtom.id + 134#64 →
      rbOut.x8 = rb0.x8 → rbOut.x10 = rb0.x10 →
      rbOut.x11 = BitVec.ofNat 64 (i + 1) → rbOut.x12 = rb0.x12 →
      rbOut.x14 = sp + 0x4b60#64 → rbOut.x15 = 62209#64 →
      rbOut.x16 = 3329#64 → rbOut.x17 = sp + 0x2ed0#64 →
      rbOut.x18 = rb0.x18 → rbOut.x19 = rb0.x19 →
      rbOut.x20 = sp + 0x5800#64 → rbOut.x21 = rb0.x21 → rbOut.x22 = rb0.x22 →
      rbOut.x23 = rb0.x23 → rbOut.x24 = rb0.x24 → rbOut.x25 = rb0.x25 →
      rbOut.x26 = uAddr → rbOut.x28 = aRowAddr → rbOut.x29 = rb0.x29 →
      rbOut.simd.v0 = 0#128 → rbOut.simd.v11 = rb0.simd.v11 →
      rbOut.simd.v16 = dup8x16 3329#16 → rbOut.simd.v18 = dup8x16 62209#16 →
      rbOut.simd.v22 = rb0.simd.v22 → rbOut.simd.v23 = rb0.simd.v23 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rbOut ∗
          ptsTo aRowAddr dqA0 (poly16ToBytes a0) ∗ ptsTo (aRowAddr + 0x200#64) dqA1 (poly16ToBytes a1) ∗
          ptsTo (aRowAddr + 0x400#64) dqA2 (poly16ToBytes a2) ∗
          ptsTo (sp + 0x4b60#64) dqR0 (poly16ToBytes r0) ∗ ptsTo (sp + 0x4d60#64) dqR1 (poly16ToBytes r1) ∗
          ptsTo (sp + 0x4f60#64) dqR2 (poly16ToBytes r2) ∗
          ptsToUninit (sp + 0x2ed0#64) 512 ∗ ptsTo uAddr .full (poly16ToBytes dot16) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x9af8#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb0 ∗
        ptsTo aRowAddr dqA0 (poly16ToBytes a0) ∗ ptsTo (aRowAddr + 0x200#64) dqA1 (poly16ToBytes a1) ∗
        ptsTo (aRowAddr + 0x400#64) dqA2 (poly16ToBytes a2) ∗
        ptsTo (sp + 0x4b60#64) dqR0 (poly16ToBytes r0) ∗ ptsTo (sp + 0x4d60#64) dqR1 (poly16ToBytes r1) ∗
        ptsTo (sp + 0x4f60#64) dqR2 (poly16ToBytes r2) ∗
        ptsToUninit (sp + 0x2ed0#64) 512 ∗ ptsTo uAddr .full (poly16ToBytes zeroPoly16) ∗ R) post := by
  have hsubH : CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded hdrAtom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0x9af8)) :=
    codeAtomLoaded_subslice_noRelocs (len := 0x0010) (by decide +kernel) (by decide) (by decide) (by decide)
      (by rw [decapsNeon_len]; omega) (by decide +kernel)
  have hsubL : CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded loopAtom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0x9b08)) :=
    codeAtomLoaded_subslice_noRelocs (len := 0x034c) (by decide +kernel) (by decide) (by decide) (by decide)
      (by rw [decapsNeon_len]; omega) (by decide +kernel)
  refine with_decaps_subAtom (idx := 640) (start := 0x9af8) (len := 0x0010) (endOff := 0x9b08)
    hsubH (by decide) fun plSubH exitSubH => ?_
  have hu_shl : (sp + 0x5800#64) + (BitVec.ofNat 64 i <<< 9) = uAddr := by
    rw [huAddr, BitVec.add_assoc]; congr 1
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl
  have hx11_inc : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl
  generalize hrbEq : rb0 = rbOrig; rw [← hrbEq]
  cases rb0; rename_i simd0; cases simd0
  dsimp only at hrbSp hx1 hx11 hx14 hx15 hx16 hx17 hx20 hx28 hv0
  rw [hrbSp, hx1, hx11, hx14, hx15, hx16, hx17, hx20, hx28, hv0]
  decaps_fast_steps to 0x0010
  refine exitSubH _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine bind_regs_any (by sep_cancel; exact Entails.refl _) fun rbS0 hrbS0 => ?_
  have hrgS0 : rbS0 = outerRegs rbOrig rbS0 pl sp uAddr aRowAddr (BitVec.ofNat 64 (i + 1)) 0#64 aRowAddr := by
    subst hrbS0; subst hrbEq; unfold outerRegs; dsimp only
    change MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ (BitVec.ofNat 64 i + 1#64) _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ((sp + 0x5800#64) + (BitVec.ofNat 64 i <<< 9)) _ _ _ _ _ _ _ _ = _
    rw [hx11_inc, hu_shl]
  rw [hrgS0]
  refine reaches_with_subCtx (subCtx := RODataAtomLoaded zetasAtom pl)
    (by unfold Decaps768LoadedCtx Decaps768RodataCtx; sep_cancel) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (with_decaps_subAtom (len := 0x034c) (endOff := 0x9e54) hsubL rfl fun plSub exitSub => ?_)
  have h4d : (sp + 0x4b60#64) + 0x200#64 = sp + 0x4d60#64 := by rw [BitVec.add_assoc]; rfl
  have h4f : (sp + 0x4b60#64) + 0x400#64 = sp + 0x4f60#64 := by rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (by
      rw [ite_eq_left (by decide : 0 < 3), h4d, h4f]
      change _ ⊢ _ ∗ _ ∗ regsOwn (outerRegs rbOrig rbS0 pl sp uAddr aRowAddr (BitVec.ofNat 64 (i + 1)) 0#64 (aRowAddr + 0#64)) ∗ _
      rw [BitVec.add_zero]; sep_cancel; exact Entails.refl _)
    (step_dot_outer3 (loopAtom := loopAtom) (plSub := plSub) (pl := pl)
      (lhsBase := aRowAddr) (rhsBase := sp + 0x4b60#64) (tmpPtr := sp + 0x2ed0#64) (exitOff := 0x34c#64)
      a0 a1 a2 r0 r1 r2
      (fun acc => ptsTo uAddr .full (poly16ToBytes acc))
      (fun j _ r => regsOwn (if j < 3 then
          outerRegs rbOrig r pl sp uAddr aRowAddr (BitVec.ofNat 64 (i + 1))
            (BitVec.ofNat 64 (0x200 * j)) (aRowAddr + BitVec.ofNat 64 (0x200 * j))
        else { innerRegs rbOrig r pl sp uAddr aRowAddr (BitVec.ofNat 64 (i + 1)) 0x600#64
            (aRowAddr + 0x600#64) ((sp + 0x4b60#64) + 0x400#64) 0x200#64
            ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64) with pstate := subPState 0x600#64 0x600#64 }))
      (rbS0 := rbS0)
      (fun j lhs rhs acc dqL dqR rbS R' h => by
        simp only [j.isLt, ↓reduceIte]
        refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_outer_iter (plSub := plSub) (pl := pl) rbOrig rbS lhs rhs acc hsp fun rbS' => ?_)
        dsimp only; unfold innerRegs outerRegs
        rcases j with ⟨jv, hjv⟩
        rcases (by omega : jv = 0 ∨ jv = 1 ∨ jv = 2) with rfl | rfl | rfl
        · sym_branch hbr
          refine Reaches.mono_pre ?_ (h { rbS' with x0 := sp + 0x4b60#64, x13 := (pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64, x30 := 0x200#64, pstate := subPState 0x200#64 0x600#64, simd := { rbS'.simd with v16 := dup8x16 3329#16, v18 := dup8x16 62209#16 } })
          simp only [Nat.reduceAdd, Nat.reduceLT, Nat.mul_zero, Nat.mul_one, ↓reduceIte,
            show (0x200#64 = 0#64) = False by decide, BitVec.add_zero, BitVec.zero_add]
          dsimp only [outerRegs]; sep_cancel
        · sym_branch hbr
          refine Reaches.mono_pre ?_ (h { rbS' with x0 := (sp + 0x4b60#64) + 0x200#64, x13 := (pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64, x30 := 0x200#64, pstate := subPState 0x400#64 0x600#64, simd := { rbS'.simd with v16 := dup8x16 3329#16, v18 := dup8x16 62209#16 } })
          simp only [Nat.reduceAdd, Nat.reduceLT, Nat.mul_one, Nat.reduceMul, ↓reduceIte,
            show (0x200#64 = 0#64) = False by decide, show (0x200#64 + 0x200#64 : BitVec 64) = 0x400#64 from rfl]
          dsimp only [outerRegs]
          rw [show (aRowAddr + 0x200#64) + 0x200#64 = aRowAddr + 0x400#64 by rw [BitVec.add_assoc]; rfl]; sep_cancel
        · sym_branch hbr
          refine Reaches.mono_pre ?_ (h rbS')
          simp only [Nat.reduceAdd, Nat.reduceLT, Nat.reduceMul, ↓reduceIte,
            show (0x400#64 + 0x200#64 : BitVec 64) = 0x600#64 from rfl]
          dsimp only [innerRegs, outerRegs]
          rw [show (aRowAddr + 0x400#64) + 0x200#64 = aRowAddr + 0x600#64 by rw [BitVec.add_assoc]; rfl]; sep_cancel)
      fun rbS3 => ?_)
  rw [ite_eq_right (by decide : ¬ (3 < 3))]
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine bind_regs_any (by sep_cancel; exact Entails.refl _) fun rbOut hrbOut => ?_
  refine Reaches.mono_pre (by
      rw [h4d, h4f]
      refine Entails.trans (by sep_perm : _ ⊢ (Decaps768LoadedCtx pl ∗ RODataAtomLoaded zetasAtom pl) ∗ _) ?_
      exact Entails.trans (AtomSep.sepConj_mono (AtomSep.sepConj_elim_left _ _) (Entails.refl _)) (by sep_perm))
    (hNext rbOut
      (by subst hrbOut; rfl) (by subst hrbOut; rfl) (by subst hrbOut hrbEq; rfl) (by subst hrbOut hrbEq; rfl)
      (by subst hrbOut; rfl) (by subst hrbOut hrbEq; rfl) (by subst hrbOut; rfl) (by subst hrbOut; rfl)
      (by subst hrbOut; rfl) (by subst hrbOut; rfl) (by subst hrbOut hrbEq; rfl) (by subst hrbOut hrbEq; rfl)
      (by subst hrbOut; rfl) (by subst hrbOut hrbEq; rfl) (by subst hrbOut hrbEq; rfl) (by subst hrbOut hrbEq; rfl)
      (by subst hrbOut hrbEq; rfl) (by subst hrbOut hrbEq; rfl) (by subst hrbOut; rfl) (by subst hrbOut; rfl)
      (by subst hrbOut hrbEq; rfl) (by subst hrbOut; rfl) (by subst hrbOut hrbEq; rfl) (by subst hrbOut; rfl)
      (by subst hrbOut; rfl) (by subst hrbOut hrbEq; rfl) (by subst hrbOut hrbEq; rfl))

end OuterIrred

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUDot
