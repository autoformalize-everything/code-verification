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
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttB -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttW -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DotBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep

/-!
# 3-Way NTT Dot Product for P2_CpaDec `[0x1940 .. 0x1e54]` (`Decaps768CpaDecDot`)

Proves `step_cpaDec_dot` (`0x1aa4` outer 3-iteration + 16-iteration `ntt_multiply` loop) on a
compact `944`-byte relocation-free `subAtom` via `Decaps768DotBase` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecDot

open Arm64 (leBytes16 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails MachineRegs Reaches emp subPState regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (CodeAtom LinkPlacement RelocSite CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16 neonPolyNttMul16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdAdd8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (polyAdd16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom zetasAtom Decaps768Placement Decaps768LoadedCtx Decaps768RodataCtx
  reaches_with_subCtx reaches_forget_ptsTo vec32ToBytes poly16ToBytes vec16PairsFrom
  ptsTo_vec32ToBytes_eq_pairs32 uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc (
  decapsNeon_len subRelId subAtomRel shiftPlSub codeAtomLoaded_subslice
  shiftPlSub_atomAddr_ne shiftPlSub_resolve_atom with_decaps_subAtom with_decaps_subAtomRel
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttB (poly5160Slots ptsTo_of_poly5160Slots)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttW (invNttScratch7)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure (
  hwNttMulOut0 hwNttMulOut1 zeroPoly16 polyVec128_zeroPoly16 simdAdd8h_comm_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DotBase (
  accStack13 bind_regs_after_ctx bind_regs_after_code2 drop_discarded4
  zetaTableAt_zext32_ne_0x8000 trunc16_zext64_16 neg32_zext64_trunc16' hwNttZetaVec_fold
  mono_first hwNttMulOut0_eq_mod hwNttMulOut1_eq_mod
  vec16PairsFrom_succ vec16PairsFrom_append1 vec16PairsFrom_split_at
  vec16Pairs_to_vec32Slots vec32Slots_to_poly16 bne_0x200_true_of_lt
  tempZero32_to_pairs reclaim_accStack13_raw step_dot_inner16 step_dot_outer3
)

@[expose] def outerRegs (rb0 rbS : MachineRegs) (pl : LinkPlacement) (sp : BitVec 64)
    (jVal lhsPtr rhsPtr : BitVec 64) (accVecs : Fin 32 → BitVec 128) : MachineRegs :=
  { rb0 with
    sp := sp, x8 := jVal, x9 := lhsPtr, x11 := rhsPtr,
    x10 := pl.atomAddr zetasAtom.id + 134#64, x12 := 62209#64, x13 := 3329#64,
    x14 := sp + 0x2ed0#64, x15 := rbS.x15, x16 := rbS.x16,
    x0 := rbS.x0, x1 := rbS.x1, x2 := rbS.x2, x3 := rbS.x3, x17 := rbS.x17, x18 := rbS.x18,
    pstate := rbS.pstate, fpsr := rbS.fpsr,
    simd := { rb0.simd with
      v0 := 0#128,
      v22 := accVecs ⟨13, by decide⟩, v23 := accVecs ⟨14, by decide⟩, v24 := accVecs ⟨15, by decide⟩,
      v25 := accVecs ⟨16, by decide⟩, v26 := accVecs ⟨17, by decide⟩, v27 := accVecs ⟨18, by decide⟩,
      v28 := accVecs ⟨19, by decide⟩, v29 := accVecs ⟨20, by decide⟩, v30 := accVecs ⟨21, by decide⟩,
      v31 := accVecs ⟨22, by decide⟩, v8 := accVecs ⟨23, by decide⟩, v9 := accVecs ⟨24, by decide⟩,
      v10 := accVecs ⟨25, by decide⟩, v11 := accVecs ⟨26, by decide⟩, v12 := accVecs ⟨27, by decide⟩,
      v13 := accVecs ⟨28, by decide⟩, v14 := accVecs ⟨29, by decide⟩, v15 := accVecs ⟨30, by decide⟩,
      v1 := accVecs ⟨31, by decide⟩,
      v2 := rbS.simd.v2, v3 := rbS.simd.v3, v4 := rbS.simd.v4, v5 := rbS.simd.v5,
      v6 := rbS.simd.v6, v7 := rbS.simd.v7, v16 := rbS.simd.v16, v17 := rbS.simd.v17,
      v18 := rbS.simd.v18, v19 := rbS.simd.v19, v20 := rbS.simd.v20, v21 := rbS.simd.v21 } }

@[expose] def innerRegs (rb0 rbS : MachineRegs) (pl : LinkPlacement) (sp : BitVec 64)
    (jVal lhsPtr rhsPtr innerOff zCur : BitVec 64) (accVecs : Fin 32 → BitVec 128) : MachineRegs :=
  { outerRegs rb0 rbS pl sp jVal lhsPtr rhsPtr accVecs with x15 := innerOff, x16 := zCur }

@[expose] def cpaDecDotExitRegs (rb0 rbS : MachineRegs) (pl : LinkPlacement) (sp : BitVec 64)
    (accVecs : Fin 32 → BitVec 128) : MachineRegs :=
  innerRegs rb0 { rbS with pstate := subPState 3#64 3#64 } pl sp
    3#64 (sp + 0x5e00#64) (sp + 0x1cb0#64)
    0x200#64 ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64) accVecs

/-! ## 1. Initialization Sub-Atoms `[0x1940 .. 0x1aa4]` -/

private def initRelBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1940 0x20
private def initRelRelocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1940 0x20
private def initZeroAtom : CodeAtom := subAtom 401
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1960 0x144)
private def loopAtom : CodeAtom := subAtom 402
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1aa4 0x3b0)
#derive_code_word_tree loopAtom

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_init_cpaDec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (rb0 : MachineRegs) {sp : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hrbSp : rb0.sp = sp) (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x1aa4#64)
        (Decaps768LoadedCtx pl ∗
          regsOwn (outerRegs rb0 rbS' pl sp 0#64 (sp + 0x5800#64) (sp + 0x16b0#64) (PolyVec128 zeroPoly16)) ∗
          accStack13 sp (PolyVec128 zeroPoly16) ∗ poly5160Slots sp .full (PolyVec128 zeroPoly16) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x1940#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb0 ∗
        ptsToUninit (sp + 0x880#64) 208 ∗ ptsToUninit (sp + 0x5160#64) 512 ∗ R) post := by
  subst hrbSp
  have hsubRel : CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded (subAtomRel 400 initRelBytes initRelRelocs)
        (shiftPlSub pl (subRelId 400) decapsulateNeonAtom.id 0x1940) :=
    codeAtomLoaded_subslice (len := 0x20) rfl rfl (by decide) (by decide) (by decide) (by rw [decapsNeon_len]; omega)
  have hsubZ : CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded initZeroAtom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0x1960)) :=
    codeAtomLoaded_subslice_noRelocs (len := 0x144) rfl (by decide) (by decide) (by decide)
      (by rw [decapsNeon_len]; omega) (by decide)
  have hemp : Decaps768LoadedCtx pl ⊢ emp := by
    rw [← AtomSep.emp_sepConj (Decaps768LoadedCtx pl)]; exact AtomSep.sepConj_elim_left _ _
  refine with_decaps_subAtomRel (subCtx := emp) (len := 0x20) (endOff := 0x1960) hsubRel hemp rfl fun exitRel => ?_
  have hzBnd : ((shiftPlSub pl (subRelId 400) decapsulateNeonAtom.id 0x1940).atomAddr zetasAtom.id).toNat + 256 ≤ 2 ^ 64 := by
    rw [shiftPlSub_atomAddr_ne pl (subRelId 400) decapsulateNeonAtom.id zetasAtom.id 0x1940 (by decide)]; exact hpl.zetas_bound
  ntt768_chunk_steps (chunk := 8, latch := false) to 0x20
  have hres' := shiftPlSub_resolve_atom pl (subRelId 400) decapsulateNeonAtom.id zetasAtom.id 0x1940 134 (by decide)
  dsimp only [zetasAtom, LibsignalBinary.Generated.Crypto.lanon_20fd3809e27370e8d94213001821c248_0Atom] at hres'
  rw [hres']
  refine exitRel _ _ (by sep_cancel; exact Entails.refl _) ?_
  rw [ptsToUninit_eq_uninitSlots rb0.sp 0x880 16 13 (by decide),
      ptsToUninit_eq_uninitSlots rb0.sp 0x5160 16 32 (by decide)]
  dsimp only [uninitSlots]; simp only [Nat.reduceAdd, AtomSep.sepConj_emp]
  refine with_decaps_subAtom (len := 0x144) (endOff := 0x1aa4) hsubZ rfl fun plSub exitSub => ?_
  decaps_fast_steps to 0x144
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  apply bind_regs_after_code2; intro rbS' hrb
  have hz0 := polyVec128_zeroPoly16
  have hrg : rbS' = outerRegs rb0 rbS' pl rb0.sp 0#64
      (rb0.sp + 0x5800#64) (rb0.sp + 0x16b0#64) (PolyVec128 zeroPoly16) := by
    subst hrb; unfold outerRegs; simp only [hz0]
    have ha : ∀ a b c : BitVec 64, Add.add (a + b) c = a + (b + c) := fun _ _ _ => BitVec.add_assoc ..
    simp only [ha, BitVec.reduceAdd]; rfl
  have hnx := hNext rbS'; rw [← hrg] at hnx
  refine Reaches.mono_pre ?_ hnx
  dsimp only [accStack13, poly5160Slots]; simp only [hz0]; sep_perm

/-! ## 2. Inner Iteration (`0x08c .. 0x1b4`) & Outer Iteration (`0x000 .. 0x3ac`) -/

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_inner_iter_zptr {onExit : ProcessOutcome → Prop} {plSub pl : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp jVal lhsPtr rhsPtr zPtr : BitVec 64}
    {dqL dqR : Dfrac} (lhs rhs : Poly16) (accVecs : Fin 32 → BitVec 128)
    {c : Nat} (hc : c < 16) {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr loopAtom.id + 0x1b4#64)
        (CodeAtomLoaded loopAtom plSub ∗
          regsOwn { innerRegs rb0 rbS' pl sp jVal lhsPtr rhsPtr
              (BitVec.ofNat 64 (32 * c) + 32#64) ((zPtr + 8#64) + 6#64) accVecs with
            pstate := subPState (BitVec.ofNat 64 (32 * c) + 32#64) 0x200#64 } ∗
          vec16PairsFrom lhsPtr dqL (PolyVec128 lhs) 0 16 ∗
          vec16PairsFrom rhsPtr dqR (PolyVec128 rhs) 0 16 ∗
          vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 (c + 1) ∗
          vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 zeroPoly16) (c + 1) (16 - (c + 1)) ∗ R) post) :
    Reaches onExit (plSub.atomAddr loopAtom.id + 0x08c#64)
      (CodeAtomLoaded loopAtom plSub ∗
        regsOwn (innerRegs rb0 rbS pl sp jVal lhsPtr rhsPtr
          (BitVec.ofNat 64 (32 * c)) (zPtr + 6#64) accVecs) ∗
        ptsTo zPtr .discarded (leBytes16 (zetaTableAt (64 + 4 * c))) ∗
        ptsTo (zPtr + 2#64) .discarded (leBytes16 (zetaTableAt (64 + 4 * c + 1))) ∗
        ptsTo (zPtr + 4#64) .discarded (leBytes16 (zetaTableAt (64 + 4 * c + 2))) ∗
        ptsTo (zPtr + 6#64) .discarded (leBytes16 (zetaTableAt (64 + 4 * c + 3))) ∗
        vec16PairsFrom lhsPtr dqL (PolyVec128 lhs) 0 16 ∗
        vec16PairsFrom rhsPtr dqR (PolyVec128 rhs) 0 16 ∗
        vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 c ∗
        vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 zeroPoly16) c (16 - c) ∗ R) post := by
  rw [show 16 - c = (16 - (c + 1)) + 1 by omega,
      vec16PairsFrom_succ (sp + 0x2ed0#64) .full (PolyVec128 zeroPoly16) c (16 - (c + 1)),
      vec16PairsFrom_split_at lhsPtr dqL (PolyVec128 lhs) hc,
      vec16PairsFrom_split_at rhsPtr dqR (PolyVec128 rhs) hc]
  unfold innerRegs outerRegs
  ntt768_chunk_steps (chunk := 4, latch := false) to 0x094; sym_branch hbr1
  · change (_ == 0x8000#32) = true at hbr1; rw [zetaTableAt_zext32_ne_0x8000 (by omega)] at hbr1; cases hbr1
  · ntt768_chunk_steps (chunk := 4, latch := false) to 0x0a0; sym_branch hbr2
    · change (_ == 0x8000#32) = true at hbr2; rw [zetaTableAt_zext32_ne_0x8000 (by omega)] at hbr2; cases hbr2
    · ntt768_chunk_steps (chunk := 4, latch := false) to 0x0ac; sym_branch hbr3
      · change (_ == 0x8000#32) = true at hbr3; rw [zetaTableAt_zext32_ne_0x8000 (by omega)] at hbr3; cases hbr3
      · ntt768_chunk_steps (chunk := 4, latch := false) to 0x0b8; sym_branch hbr4
        · change (_ == 0x8000#32) = true at hbr4; rw [zetaTableAt_zext32_ne_0x8000 (by omega)] at hbr4; cases hbr4
        · decaps_fast_steps to 0x1b4
          refine drop_discarded4 (zPtr := zPtr) (by sep_cancel; exact Entails.refl _) ?_
          apply bind_regs_after_ctx; intro rbS' hrb
          have hrg : rbS' = { innerRegs rb0 rbS' pl sp jVal lhsPtr rhsPtr
              (BitVec.ofNat 64 (32 * c) + 32#64) ((zPtr + 8#64) + 6#64) accVecs with
            pstate := subPState (BitVec.ofNat 64 (32 * c) + 32#64) 0x200#64 } := by
            subst hrb; unfold innerRegs outerRegs
            rw [show zPtr + BitVec.ofNat 64 (6 + 8) = (zPtr + 8#64) + 6#64 by rw [BitVec.add_assoc]; rfl]; rfl
          have hnx := hNext rbS'; rw [← hrg] at hnx
          refine Reaches.mono_pre ?_ hnx
          rw [vec16PairsFrom_split_at lhsPtr dqL (PolyVec128 lhs) hc,
              vec16PairsFrom_split_at rhsPtr dqR (PolyVec128 rhs) hc]
          change (CodeAtomLoaded loopAtom plSub ∗ regsOwn rbS' ∗
            ptsTo ((sp + 0x2ed0#64) + BitVec.ofNat 64 (32 * c)) .full
              (leBytes128 (hwNttMulOut0 _ _ _ _ _ _) ++ leBytes128 (hwNttMulOut1 _ _ _ _ _ _)) ∗ _) ⊢ _
          simp only [trunc16_zext64_16, neg32_zext64_trunc16', hwNttZetaVec_fold]
          rw [hwNttMulOut0_eq_mod lhs rhs hc, hwNttMulOut1_eq_mod lhs rhs hc,
              ← vec16PairsFrom_append1 (sp + 0x2ed0#64) .full (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 c]
          simp only [Nat.zero_add]; sep_perm

attribute [local irreducible] PolyVec128 neonPolyNttMul16 polyAdd16 zeroPoly16 vec16PairsFrom

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_outer_iter {onExit : ProcessOutcome → Prop} {plSub pl : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp jVal lhsPtr rhsPtr : BitVec 64}
    {dqL dqR : Dfrac} (lhs rhs acc : Poly16) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      let nextAcc := polyAdd16 acc (neonPolyNttMul16 lhs rhs)
      Reaches onExit (plSub.atomAddr loopAtom.id + 0x3ac#64)
        (CodeAtomLoaded loopAtom plSub ∗ RODataAtomLoaded zetasAtom pl ∗
          regsOwn { innerRegs rb0 rbS' pl sp (jVal + 1#64) (lhsPtr + 0x200#64) (rhsPtr + 0x200#64)
              0x200#64 ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64) (PolyVec128 nextAcc) with
            pstate := subPState (jVal + 1#64) 3#64 } ∗
          ptsTo lhsPtr dqL (poly16ToBytes lhs) ∗ ptsTo rhsPtr dqR (poly16ToBytes rhs) ∗
          accStack13 sp (PolyVec128 nextAcc) ∗ ptsToUninit (sp + 0x2ed0#64) 512 ∗
          poly5160Slots sp .full (PolyVec128 nextAcc) ∗ R) post) :
    Reaches onExit (plSub.atomAddr loopAtom.id + 0x000#64)
      (CodeAtomLoaded loopAtom plSub ∗ RODataAtomLoaded zetasAtom pl ∗
        regsOwn (outerRegs rb0 rbS pl sp jVal lhsPtr rhsPtr (PolyVec128 acc)) ∗
        ptsTo lhsPtr dqL (poly16ToBytes lhs) ∗ ptsTo rhsPtr dqR (poly16ToBytes rhs) ∗
        accStack13 sp (PolyVec128 acc) ∗ ptsToUninit (sp + 0x2ed0#64) 512 ∗
        poly5160Slots sp .full (PolyVec128 acc) ∗ R) post := by
  rw [ptsToUninit_eq_uninitSlots sp 0x2ed0 16 32 (by decide)]
  dsimp only [uninitSlots]; simp only [Nat.reduceAdd, AtomSep.sepConj_emp]
  unfold outerRegs; decaps_fast_steps to 0x08c
  have hpL : poly16ToBytes lhs = vec32ToBytes (PolyVec128 lhs) := rfl
  have hpR : poly16ToBytes rhs = vec32ToBytes (PolyVec128 rhs) := rfl
  rw [hpL, hpR, ptsTo_vec32ToBytes_eq_pairs32 lhsPtr dqL (PolyVec128 lhs),
      ptsTo_vec32ToBytes_eq_pairs32 rhsPtr dqR (PolyVec128 rhs)]
  apply bind_regs_after_ctx; intro rbS0 hrb0
  have hrg0 : rbS0 = innerRegs rb0 rbS0 pl sp (jVal + 1#64) lhsPtr rhsPtr 0#64
      ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 128) + 6#64) (PolyVec128 acc) := by
    subst hrb0; unfold innerRegs outerRegs
    rw [show pl.atomAddr zetasAtom.id + 134#64 = (pl.atomAddr zetasAtom.id + BitVec.ofNat 64 128) + 6#64 by rw [BitVec.add_assoc]; rfl]; rfl
  have ht0 := tempZero32_to_pairs (sp + 0x2ed0#64) (neonPolyNttMul16 lhs rhs)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at ht0
  rw [hrg0]
  refine Reaches.mono_pre (mono_first (by sep_cancel; exact Entails.refl _) ht0 (by sep_perm))
    (step_dot_inner16 (loopAtom := loopAtom) (plSub := plSub) (pl := pl)
      (lhsPtr := lhsPtr) (rhsPtr := rhsPtr) (tmpPtr := sp + 0x2ed0#64)
      (innerOff := 0x08c#64) (brOff := 0x1b4#64) (exitOff := 0x1b8#64)
      (dqL := dqL) (dqR := dqR)
      lhs rhs (fun r off z => innerRegs rb0 r pl sp (jVal + 1#64) lhsPtr rhsPtr off z (PolyVec128 acc))
      (R := accStack13 sp (PolyVec128 acc) ∗ poly5160Slots sp .full (PolyVec128 acc) ∗ R) rbS0
      (fun c hc zPtr r R' h => step_inner_iter_zptr rb0 r lhs rhs (PolyVec128 acc) hc h)
      (fun c hc r zCur R' h => by
        unfold innerRegs outerRegs at h ⊢; sym_branch hbr
        · exact h
        · rw [bne_0x200_true_of_lt hc] at hbr; cases hbr)
      (fun r zCur R' h => by
        unfold innerRegs outerRegs at h ⊢; sym_branch hbr
        rw [show BitVec.ofNat 64 (32 * 15) + 32#64 = 0x200#64 by decide]; exact h)
      fun rbS1 => ?_)
  rw [← ptsTo_vec32ToBytes_eq_pairs32 lhsPtr dqL (PolyVec128 lhs), ← hpL,
      ← ptsTo_vec32ToBytes_eq_pairs32 rhsPtr dqR (PolyVec128 rhs), ← hpR]
  refine Reaches.mono_pre
    (mono_first (by sep_cancel; exact Entails.refl _) (vec16Pairs_to_vec32Slots (sp + 0x2ed0#64) _) (Entails.refl _)) ?_
  dsimp only [Decaps768Defs.vec32SlotsFrom, accStack13, poly5160Slots]
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp]
  unfold innerRegs outerRegs; decaps_fast_steps to 0x3ac
  have hFoldTemp := vec32Slots_to_poly16 (sp + 0x2ed0#64) (neonPolyNttMul16 lhs rhs)
  dsimp only [Decaps768Defs.vec32SlotsFrom] at hFoldTemp
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp] at hFoldTemp
  refine Reaches.mono_pre (mono_first (by sep_cancel; exact Entails.refl _) hFoldTemp (Entails.refl _)) ?_
  refine reaches_forget_ptsTo (addr := sp + 0x2ed0#64) (bs := poly16ToBytes (neonPolyNttMul16 lhs rhs))
    (by sep_cancel; exact Entails.refl _) ?_
  rw [Decaps768Defs.poly16ToBytes_length]
  apply bind_regs_after_code2; intro rbS2 hrb2
  have hadd := simdAdd8h_comm_polyVec128 acc (neonPolyNttMul16 lhs rhs)
  have hrg2 : rbS2 = { innerRegs rb0 rbS2 pl sp (jVal + 1#64) (lhsPtr + 0x200#64) (rhsPtr + 0x200#64)
      0x200#64 ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64)
      (PolyVec128 (polyAdd16 acc (neonPolyNttMul16 lhs rhs))) with pstate := subPState (jVal + 1#64) 3#64 } := by
    subst hrb2; unfold innerRegs outerRegs; simp only [hadd]
    rw [show (pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64 = pl.atomAddr zetasAtom.id + 262#64 by rw [BitVec.add_assoc]; rfl]; rfl
  have hnx := hNext rbS2; dsimp only at hnx; rw [← hrg2] at hnx
  refine Reaches.mono_pre ?_ hnx
  dsimp only [accStack13, poly5160Slots]; simp only [← hadd]; sep_perm

/-! ## 3. Full `CpaDec` 3-Way NTT Dot-Product Contract (`+0x1940` -> `+0x1e54`) -/

set_option maxRecDepth 20000 in
theorem step_cpaDec_dot {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (rb0 : MachineRegs) {sp : BitVec 64}
    {dqS0 dqS1 dqS2 dqU0 dqU1 dqU2 : Dfrac} (s0 s1 s2 u0 u1 u2 : Poly16)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hrbSp : rb0.sp = sp) (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      let dot16 := polyAdd16 (polyAdd16 (neonPolyNttMul16 s0 u0) (neonPolyNttMul16 s1 u1)) (neonPolyNttMul16 s2 u2)
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x1e54#64)
        (Decaps768LoadedCtx pl ∗
          regsOwn (cpaDecDotExitRegs rb0 rbS' pl sp (PolyVec128 dot16)) ∗
          ptsTo (sp + 0x5800#64) dqS0 (poly16ToBytes s0) ∗ ptsTo (sp + 0x5a00#64) dqS1 (poly16ToBytes s1) ∗
          ptsTo (sp + 0x5c00#64) dqS2 (poly16ToBytes s2) ∗
          ptsTo (sp + 0x16b0#64) dqU0 (poly16ToBytes u0) ∗ ptsTo (sp + 0x18b0#64) dqU1 (poly16ToBytes u1) ∗
          ptsTo (sp + 0x1ab0#64) dqU2 (poly16ToBytes u2) ∗
          ptsToUninit (sp + 0x880#64) 96 ∗ invNttScratch7 sp ∗ ptsToUninit (sp + 0x2ed0#64) 512 ∗
          ptsTo (sp + 0x5160#64) .full (poly16ToBytes dot16) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x1940#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb0 ∗
        ptsTo (sp + 0x5800#64) dqS0 (poly16ToBytes s0) ∗ ptsTo (sp + 0x5a00#64) dqS1 (poly16ToBytes s1) ∗
        ptsTo (sp + 0x5c00#64) dqS2 (poly16ToBytes s2) ∗
        ptsTo (sp + 0x16b0#64) dqU0 (poly16ToBytes u0) ∗ ptsTo (sp + 0x18b0#64) dqU1 (poly16ToBytes u1) ∗
        ptsTo (sp + 0x1ab0#64) dqU2 (poly16ToBytes u2) ∗
        ptsToUninit (sp + 0x880#64) 208 ∗ ptsToUninit (sp + 0x2ed0#64) 512 ∗
        ptsToUninit (sp + 0x5160#64) 512 ∗ R) post := by
  have hsubL : CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded loopAtom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0x1aa4)) :=
    codeAtomLoaded_subslice_noRelocs (len := 0x3b0) (by decide +kernel) (by decide) (by decide) (by decide)
      (by rw [decapsNeon_len]; omega) (by decide +kernel)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_init_cpaDec hpl rb0 hrbSp hsp fun rbS0 => ?_)
  refine reaches_with_subCtx (subCtx := RODataAtomLoaded zetasAtom pl)
    (by unfold Decaps768LoadedCtx Decaps768RodataCtx; sep_cancel) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (with_decaps_subAtom (len := 0x3b0) (endOff := 0x1e54) hsubL rfl fun plSub exitSub => ?_)
  have h5a : (sp + 0x5800#64) + 0x200#64 = sp + 0x5a00#64 := by rw [BitVec.add_assoc]; rfl
  have h5c : (sp + 0x5800#64) + 0x400#64 = sp + 0x5c00#64 := by rw [BitVec.add_assoc]; rfl
  have h18 : (sp + 0x16b0#64) + 0x200#64 = sp + 0x18b0#64 := by rw [BitVec.add_assoc]; rfl
  have h1a : (sp + 0x16b0#64) + 0x400#64 = sp + 0x1ab0#64 := by rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (by
      rw [ite_eq_left (by decide : 0 < 3), h5a, h5c, h18, h1a]
      change _ ⊢ _ ∗ _ ∗ regsOwn (outerRegs rb0 rbS0 pl sp 0#64 ((sp + 0x5800#64) + 0#64) ((sp + 0x16b0#64) + 0#64) _) ∗ _
      rw [BitVec.add_zero, BitVec.add_zero]; sep_cancel; exact Entails.refl _)
    (step_dot_outer3 (loopAtom := loopAtom) (plSub := plSub) (pl := pl)
      (lhsBase := sp + 0x5800#64) (rhsBase := sp + 0x16b0#64) (tmpPtr := sp + 0x2ed0#64) (exitOff := 0x3b0#64)
      s0 s1 s2 u0 u1 u2
      (fun acc => accStack13 sp (PolyVec128 acc) ∗ poly5160Slots sp .full (PolyVec128 acc))
      (fun j acc r => regsOwn (if j < 3 then
          outerRegs rb0 r pl sp (BitVec.ofNat 64 j)
            ((sp + 0x5800#64) + BitVec.ofNat 64 (0x200 * j))
            ((sp + 0x16b0#64) + BitVec.ofNat 64 (0x200 * j)) (PolyVec128 acc)
        else cpaDecDotExitRegs rb0 r pl sp (PolyVec128 acc)))
      (rbS0 := rbS0)
      (fun j lhs rhs acc dqL dqR rbS R' h => by
        simp only [j.isLt, ↓reduceIte]
        refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_outer_iter (plSub := plSub) (pl := pl) rb0 rbS lhs rhs acc hsp fun rbS' => ?_)
        dsimp only; unfold innerRegs outerRegs
        rcases j with ⟨jv, hjv⟩
        rcases (by omega : jv = 0 ∨ jv = 1 ∨ jv = 2) with rfl | rfl | rfl
        · sym_branch hbr
          refine Reaches.mono_pre ?_ (h { rbS' with x15 := 0x200#64, x16 := (pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64, pstate := subPState 1#64 3#64 })
          simp only [Nat.reduceAdd, Nat.reduceLT, Nat.mul_zero, Nat.mul_one, ↓reduceIte,
            BitVec.add_zero, BitVec.zero_add]
          dsimp only [outerRegs]; sep_cancel
        · sym_branch hbr
          refine Reaches.mono_pre ?_ (h { rbS' with x15 := 0x200#64, x16 := (pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64, pstate := subPState 2#64 3#64 })
          simp only [Nat.reduceAdd, Nat.reduceLT, Nat.mul_one, Nat.reduceMul, ↓reduceIte,
            show (1#64 + 1#64 : BitVec 64) = 2#64 from rfl]
          dsimp only [outerRegs]
          rw [show ((sp + 0x5800#64) + 0x200#64) + 0x200#64 = (sp + 0x5800#64) + 0x400#64 by rw [BitVec.add_assoc]; rfl,
              show ((sp + 0x16b0#64) + 0x200#64) + 0x200#64 = (sp + 0x16b0#64) + 0x400#64 by rw [BitVec.add_assoc]; rfl]; sep_cancel
        · sym_branch hbr
          refine Reaches.mono_pre ?_ (h rbS')
          simp only [Nat.reduceAdd, Nat.reduceLT, Nat.reduceMul, ↓reduceIte,
            show (2#64 + 1#64 : BitVec 64) = 3#64 from rfl]
          dsimp only [cpaDecDotExitRegs, innerRegs, outerRegs]
          rw [show ((sp + 0x5800#64) + 0x400#64) + 0x200#64 = sp + 0x5e00#64 by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
              show ((sp + 0x16b0#64) + 0x400#64) + 0x200#64 = sp + 0x1cb0#64 by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]; sep_cancel)
      fun rbS3 => ?_)
  simp only [Nat.reduceLT, ↓reduceIte]
  refine exitSub _ _ (by try dsimp only [loopAtom]; sep_cancel; exact Entails.refl _) ?_
  let dot16 := polyAdd16 (polyAdd16 (neonPolyNttMul16 s0 u0) (neonPolyNttMul16 s1 u1)) (neonPolyNttMul16 s2 u2)
  refine Reaches.mono_pre
    (mono_first (by sep_cancel; exact Entails.refl _) (ptsTo_of_poly5160Slots sp .full (PolyVec128 dot16)) (Entails.refl _)) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (reclaim_accStack13_raw (sp := sp) (PolyVec128 dot16) ?_)
  refine Reaches.mono_pre ?_ (hNext rbS3)
  dsimp only [poly16ToBytes]; unfold invNttScratch7
  rw [h5a, h5c, h18, h1a]
  refine Entails.trans (by sep_perm : _ ⊢ (Decaps768LoadedCtx pl ∗ RODataAtomLoaded zetasAtom pl) ∗ _) ?_
  exact Entails.trans (AtomSep.sepConj_mono (AtomSep.sepConj_elim_left _ _) (Entails.refl _)) (by sep_perm)

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecDot
