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
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttA -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper

/-!
# NEON Forward Binomial `NTT` Stages 6–8 & 3-Iter `rHat` Loop (`Decaps768ReencNoiseNtt`)

Proves Stages 6, 7, and 8 (Barrett + loop latch) at `+0x86cc .. +0x8a30`, and combines with
`step_rhat_cbd2` and `step_reenc_nttA` across `i = 0, 1, 2` to prove `step_rhat_cbd2_ntt_loop`
(`+0x746c .. +0x8a30`) (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNtt

open Arm64 (PState leBytes128 word32OfBytesLE word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac Entails MachineRegs Reaches SepProp SimdRegs ptsTo ptsToUninit ptsTo_append regsOwn subPState)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement RODataAtomLoaded roDataAtomLoaded_noRelocs)
open LibsignalBinary.Generated.Crypto (
  libcrux_ml_kem_cst16_off3d0Atom libcrux_ml_kem_cst16_off3e0Atom
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16 polyNtt samplePolyCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 lane64 PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdSshr8h simdTbl16b simdTrn1_4s simdTrn2_4s
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (neonPolyNttBinomial16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs simdZip1_2d simdZip2_2d simdIns64
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom zetasAtom reaches_with_subCtx poly16ToBytes vec32ToBytes
  ptsTo_vec32ToBytes_eq_slots16 vec16PairsFrom vec16PairsFrom_eq_slots16 sliceSlots sliceSlots_eq_ptsTo
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure (Vec32 hwStage8Barrett)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase (decaps_bytes_len cbd2CstSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd (step_subAtom_lift_regs step_rhat_cbd2)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure (
  hwZetaTblFwd4 hwFwdLayer4Pair hwZetaTblFwd2 hwFwdLayer2Pair
  hwFwdStages1To5Vecs hwFwdNttBinomialFull_polyVec128 neonPolyNttBinomial16_cbd2_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttA (
  outPolySlots outPolySlots_eq_ptsTo nttABaseRegs nttAEntryRegs nttAExitRegs step_reenc_nttA
)

/-! ## 1. Sub-Atom Slices, `.rodata` Zeta Table Extraction, & Pure Stage 6/7 Pairs -/

private def stage6Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x86cc 0x0060
private def stage6SubAtom : CodeAtom := subAtom 334 stage6Bytes
private theorem stage6_sub (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded stage6SubAtom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x86cc#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0060) rfl (by decide) (by decide) (by decide) (by rw [decaps_bytes_len]; omega) (by decide)
private def stage7SetupBytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x872c 0x000c
private def stage7SetupSubAtom : CodeAtom := subAtom 335 stage7SetupBytes
private theorem stage7Setup_sub (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded stage7SetupSubAtom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x872c#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x000c) rfl (by decide) (by decide) (by decide) (by rw [decaps_bytes_len]; omega) (by decide)
private def stage7Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x8738 0x0058
private def stage7SubAtom : CodeAtom := subAtom 336 stage7Bytes
private theorem stage7_sub (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded stage7SubAtom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x8738#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0058) rfl (by decide) (by decide) (by decide) (by rw [decaps_bytes_len]; omega) (by decide)
private def barrettBytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x8790 0x029c
private def barrettSubAtom : CodeAtom := subAtom 337 barrettBytes
private theorem barrett_sub (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded barrettSubAtom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x8790#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x029c) rfl (by decide) (by decide) (by decide) (by rw [decaps_bytes_len]; omega) (by decide)
private def rhatLoopBytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x746c 0x15c4
private def rhatLoopSubAtom : CodeAtom := subAtom 338 rhatLoopBytes
#derive_code_word_tree rhatLoopSubAtom
private theorem rhatLoop_sub (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded rhatLoopSubAtom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x746c#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x15c4) rfl (by decide) (by decide) (by decide) (by rw [decaps_bytes_len]; omega) (by decide)

private theorem zetas_slices_extract (zBase : BitVec 64) :
    ptsTo zBase .discarded zetasAtom.bytes ⊢
      sliceSlots (zBase + 64#64) .discarded (zetasAtom.bytes.drop 64) 0 4 16 ∗
      sliceSlots (zBase + 128#64) .discarded (zetasAtom.bytes.drop 128) 0 8 16 := by
  have hlen : zetasAtom.bytes.length = 256 := by decide
  have hsplit1 : zetasAtom.bytes = zetasAtom.bytes.take 64 ++ zetasAtom.bytes.drop 64 := (List.take_append_drop 64 _).symm
  have hsplit2 : zetasAtom.bytes.drop 64 = (zetasAtom.bytes.drop 64).take 64 ++ zetasAtom.bytes.drop 128 := by
    rw [show zetasAtom.bytes.drop 128 = (zetasAtom.bytes.drop 64).drop 64 by rw [List.drop_drop]]; exact (List.take_append_drop 64 _).symm
  have ht1_len : (zetasAtom.bytes.take 64).length = 64 := by simp [hlen]
  have ht2_len : ((zetasAtom.bytes.drop 64).take 64).length = 64 := by simp [hlen]
  have hd128_len : (zetasAtom.bytes.drop 128).length = 128 := by simp [hlen]
  have hs6 : sliceSlots (zBase + 64#64) .discarded (zetasAtom.bytes.drop 64) 0 4 16 = ptsTo (zBase + 64#64) .discarded ((zetasAtom.bytes.drop 64).take 64) := by
    rw [sliceSlots_eq_ptsTo _ .discarded _ 0 4 16 (by simp [hlen]) (by simp [hlen])]; simp [AtomSep.Pure.readSlice]
  have hs7 : sliceSlots (zBase + 128#64) .discarded (zetasAtom.bytes.drop 128) 0 8 16 = ptsTo (zBase + 128#64) .discarded (zetasAtom.bytes.drop 128) := by
    rw [sliceSlots_eq_ptsTo _ .discarded _ 0 8 16 (by simp [hlen]) (by simp [hlen])]
    simp only [AtomSep.Pure.readSlice, BitVec.add_zero, List.drop_zero, List.take_of_length_le (Nat.le_of_eq hd128_len)]
  have haddr128 : (zBase + 64#64) + 64#64 = zBase + 128#64 := by rw [BitVec.add_assoc]; rfl
  rw [hs6, hs7]; conv => lhs; rw [hsplit1, ptsTo_append (by rw [ht1_len, List.length_drop, hlen]; omega), ht1_len,
    hsplit2, ptsTo_append (by rw [ht2_len, hd128_len]; omega), ht2_len, haddr128]
  exact Entails.trans (AtomSep.sepConj_elim_right _ _) (by sep_perm)

private def hwStage6Vecs (v5 : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 := fun ⟨k, _⟩ =>
  let p := hwFwdLayer4Pair (v5 ⟨2 * (k / 2), by omega⟩) (v5 ⟨2 * (k / 2) + 1, by omega⟩) (hwZetaTblFwd4 (k / 2))
  if k % 2 = 0 then p.1 else p.2
private def hwStage7Vecs (v6 : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 := fun ⟨k, _⟩ =>
  let p := hwFwdLayer2Pair (v6 ⟨2 * (k / 2), by omega⟩) (v6 ⟨2 * (k / 2) + 1, by omega⟩) (hwZetaTblFwd2 (k / 2))
  if k % 2 = 0 then p.1 else p.2

private theorem hwStage6Vecs_pair (v5 : Fin 32 → BitVec 128) {c : Nat} (hc : c < 16) :
    (hwStage6Vecs v5 ⟨2 * c, by omega⟩, hwStage6Vecs v5 ⟨2 * c + 1, by omega⟩) =
      hwFwdLayer4Pair (v5 ⟨2 * c, by omega⟩) (v5 ⟨2 * c + 1, by omega⟩) (hwZetaTblFwd4 c) := by
  dsimp only [hwStage6Vecs]; simp only [show (2 * c) / 2 = c by omega, show (2 * c) % 2 = 0 by omega,
    show (2 * c + 1) / 2 = c by omega, show ¬((2 * c + 1) % 2 = 0) by omega, ↓reduceIte]
private theorem hwStage7Vecs_pair (v6 : Fin 32 → BitVec 128) {c : Nat} (hc : c < 16) :
    (hwStage7Vecs v6 ⟨2 * c, by omega⟩, hwStage7Vecs v6 ⟨2 * c + 1, by omega⟩) =
      hwFwdLayer2Pair (v6 ⟨2 * c, by omega⟩) (v6 ⟨2 * c + 1, by omega⟩) (hwZetaTblFwd2 c) := by
  dsimp only [hwStage7Vecs]; simp only [show (2 * c) / 2 = c by omega, show (2 * c) % 2 = 0 by omega,
    show (2 * c + 1) / 2 = c by omega, show ¬((2 * c + 1) % 2 = 0) by omega, ↓reduceIte]

private theorem simdZip1_2d_eq_ins64 (x y : BitVec 128) :
    simdZip1_2d x y = simdIns64 x 1 (lane64 y 0) := by
  unfold simdZip1_2d simdIns64; congr 1; funext ⟨c, hc⟩
  rcases c with _ | _ | _ <;> first | rfl | omega

private theorem hwStage6_step_eq (v5 : Fin 32 → BitVec 128) (b : Nat) (hb : b < 16)
    (v6 v17 : BitVec 128) (hv6 : v6 = word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)
    (hv17 : v17 = dup8x16 3329#16) :
    let vLo := v5 ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩; let vHi := v5 ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩
    let zVec := simdTbl16b ((word32OfBytesLE (AtomSep.Pure.readSlice (zetasAtom.bytes.drop 64) (4 * b) 4) 0).zeroExtend 128) v6
    let a := simdZip1_2d vLo vHi; let bZip := simdZip2_2d vLo vHi
    let t := simdSub8h (simdSshr8h (simdSqdmulh8h bZip zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h bZip (dup8x16 62209#16)) zVec) v17) 1)
    simdZip1_2d (simdAdd8h t a) (simdSub8h a t) = hwStage6Vecs v5 ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩ ∧
    simdZip2_2d (simdAdd8h t a) (simdSub8h a t) = hwStage6Vecs v5 ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩ := by
  subst hv6 hv17
  have hfin0 : (⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * b, by omega⟩ := by ext; dsimp only; omega
  have hfin1 : (⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * b + 1, by omega⟩ := by ext; dsimp only; omega
  have hzSlice : AtomSep.Pure.readSlice (zetasAtom.bytes.drop 64) (4 * b) 4 =
      AtomSep.Pure.readSlice zetasAtom.bytes (64 + 4 * b) 4 := by simp [AtomSep.Pure.readSlice, List.drop_drop, Nat.add_comm]
  have hp := hwStage6Vecs_pair v5 hb
  dsimp only; rw [hfin0, hfin1, hzSlice, simdZip1_2d_eq_ins64]
  exact ⟨(congrArg Prod.fst hp).symm, (congrArg Prod.snd hp).symm⟩

private theorem hwStage7_step_eq (v6_in : Fin 32 → BitVec 128) (b : Nat) (hb : b < 16)
    (v0 v6 v17 : BitVec 128) (hv0 : v0 = dup8x16 62209#16)
    (hv6 : v6 = word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0) (hv17 : v17 = dup8x16 3329#16) :
    let vLo := v6_in ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩; let vHi := v6_in ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩
    let zVec := simdTbl16b ((word64OfBytesLE (AtomSep.Pure.readSlice (zetasAtom.bytes.drop 128) (8 * b) 8) 0).zeroExtend 128) v6
    let a := simdTrn1_4s vLo vHi; let bTrn := simdTrn2_4s vLo vHi
    let t := simdSub8h (simdSshr8h (simdSqdmulh8h bTrn zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h bTrn v0) zVec) v17) 1)
    simdTrn1_4s (simdAdd8h t a) (simdSub8h a t) = hwStage7Vecs v6_in ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩ ∧
    simdTrn2_4s (simdAdd8h t a) (simdSub8h a t) = hwStage7Vecs v6_in ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩ := by
  subst hv0 hv6 hv17
  have hfin0 : (⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * b, by omega⟩ := by ext; dsimp only; omega
  have hfin1 : (⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * b + 1, by omega⟩ := by ext; dsimp only; omega
  have hzSlice : AtomSep.Pure.readSlice (zetasAtom.bytes.drop 128) (8 * b) 8 =
      AtomSep.Pure.readSlice zetasAtom.bytes (128 + 8 * b) 8 := by simp [AtomSep.Pure.readSlice, List.drop_drop, Nat.add_comm]
  have hp := hwStage7Vecs_pair v6_in hb
  dsimp only; rw [hfin0, hfin1, hzSlice]
  exact ⟨(congrArg Prod.fst hp).symm, (congrArg Prod.snd hp).symm⟩

/-! ## 2. Stage 6 (`+0x86cc..+0x872c`), Stage 7 (`+0x872c..+0x8790`), & Barrett (`+0x8790..+0x8a2c`) -/

private theorem readReg64_fromZRBits_15 (rb : MachineRegs) : rb.readReg64 (Arm64.Reg.fromZRBits 15#5) = rb.x15 := rfl
private theorem readReg64_gpr_0 (rb : MachineRegs) : rb.readReg64 (Arm64.Reg.gpr 0#5) = rb.x0 := rfl
private theorem readReg64_gpr_9 (rb : MachineRegs) : rb.readReg64 (Arm64.Reg.gpr 9#5) = rb.x9 := rfl

private theorem bne_0x40_true_of_lt {b : Nat} (hb : b + 1 < 16) :
    ((BitVec.ofNat 64 (4 * b) + 4#64) != 0x40#64) = true := by
  rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | omega | decide

private theorem bne_0x80_true_of_lt {b : Nat} (hb : b + 1 < 16) :
    ((BitVec.ofNat 64 (8 * b) + 8#64) != 0x80#64) = true := by
  rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | omega | decide

private theorem pair_align_bnd {outBase : BitVec 64} {b : Nat} (hb : b < 16)
    (ha : outBase.toNat % 16 = 0) (hbnd : outBase.toNat + 512 ≤ 2 ^ 64) :
    (outBase + BitVec.ofNat 64 (32 * b)).toNat % 16 = 0 ∧ (outBase + BitVec.ofNat 64 (32 * b)).toNat + 32 ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]; omega

private theorem step_stage6_body {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr outBase x8Val zBase nextIdx x2v : BitVec 64}
    {pst0 : PState} {fpsr0 : BitVec 32} {sr0 : SimdRegs}
    (v5 : Fin 32 → BitVec 128) {b : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hb : b < 16) (_hsp_align : sp.toNat % 16 = 0) (hout_align : outBase.toNat % 16 = 0)
    (hz_bnd : zBase.toNat + 256 ≤ 2 ^ 64) (hout_bnd : outBase.toNat + 512 ≤ 2 ^ 64)
    (hv6 : sr0.v6 = word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0) (hv17 : sr0.v17 = dup8x16 3329#16)
    (hNext : ∀ (x2' : BitVec 64) (fpsr' : BitVec 32) (sr1 : SimdRegs),
      sr1.v0 = dup8x16 62209#16 → sr1.v6 = sr0.v6 → sr1.v17 = sr0.v17 →
      Reaches onExit (pl.atomAddr stage6SubAtom.id + 0x005c#64)
        (CodeAtomLoaded stage6SubAtom pl ∗
          regsOwn { nttABaseRegs rb0 sp inPtr x8Val zBase with
            x0 := BitVec.ofNat 64 (4 * (b + 1)), x2 := x2'
            x9 := (outBase + BitVec.ofNat 64 (32 * (b + 1))) + 16#64, x17 := outBase, x18 := nextIdx
            pstate := subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64, fpsr := fpsr', simd := sr1 } ∗
          ptsTo ((zBase + 64#64) + BitVec.ofNat 64 (4 * b)) .discarded (AtomSep.Pure.readSlice (zetasAtom.bytes.drop 64) (4 * b) 4) ∗
          ptsTo (outBase + BitVec.ofNat 64 (32 * b)) .full
            (leBytes128 (hwStage6Vecs v5 ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩) ++
             leBytes128 (hwStage6Vecs v5 ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post) :
    Reaches onExit (pl.atomAddr stage6SubAtom.id)
      (CodeAtomLoaded stage6SubAtom pl ∗
        regsOwn { nttABaseRegs rb0 sp inPtr x8Val zBase with
          x0 := BitVec.ofNat 64 (4 * b), x2 := x2v, x9 := (outBase + BitVec.ofNat 64 (32 * b)) + 16#64
          x17 := outBase, x18 := nextIdx, pstate := pst0, fpsr := fpsr0, simd := sr0 } ∗
        ptsTo ((zBase + 64#64) + BitVec.ofNat 64 (4 * b)) .discarded (AtomSep.Pure.readSlice (zetasAtom.bytes.drop 64) (4 * b) 4) ∗
        ptsTo (outBase + BitVec.ofNat 64 (32 * b)) .full
          (leBytes128 (v5 ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩) ++
           leBytes128 (v5 ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post := by
  have hzAddr : (zBase + 64#64) + BitVec.ofNat 64 (4 * b) = (zBase + BitVec.ofNat 64 (4 * b)) + 64#64 := by
    simp only [BitVec.add_assoc, BitVec.add_comm 64#64 (BitVec.ofNat 64 (4 * b))]
  have hx0_next : BitVec.ofNat 64 (4 * b) + 4#64 = BitVec.ofNat 64 (4 * (b + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx9_step : ((outBase + BitVec.ofNat 64 (32 * b)) + 16#64) + 32#64 =
      (outBase + BitVec.ofNat 64 (32 * (b + 1))) + 16#64 := by
    simp only [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hzLen : (AtomSep.Pure.readSlice (zetasAtom.bytes.drop 64) (4 * b) 4).length = 4 := by
    have : zetasAtom.bytes.length = 256 := by decide
    simp [AtomSep.Pure.readSlice, this]; omega
  rw [hzAddr]
  have ⟨hpa_align, hpa_bnd⟩ := pair_align_bnd hb hout_align hout_bnd
  have hza_bnd : ((zBase + BitVec.ofNat 64 (4 * b)) + 64#64).toNat + 4 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]; omega)]
    rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]; omega
  generalize hpa_def : outBase + BitVec.ofNat 64 (32 * b) = pairAddr at hpa_align hpa_bnd ⊢
  generalize hzOff_def : BitVec.ofNat 64 (4 * b) = zOff at hza_bnd ⊢
  rcases sr0 with ⟨v0, v1, v2, v3, v4, v5r, rv6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, rv17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only [nttABaseRegs] at hv6 hv17 ⊢
  rw [show ∀ a d : BitVec 64, (a + d) + 64#64 = Add.add a d + 64#64 from fun _ _ => rfl]
  ntt768_chunk_steps (chunk := 32, maxChunks := 2, latch := false) to 0x005c
  rw [show ∀ a d : BitVec 64, Add.add a d + 64#64 = (a + d) + 64#64 from fun _ _ => rfl]
  subst hpa_def hzOff_def
  simp only [readReg64_fromZRBits_15, readReg64_gpr_0, show BitVec.truncate 16 62209#64 = 62209#16 from rfl]
  have ⟨hLo, hHi⟩ := hwStage6_step_eq v5 b hb rv6 rv17 hv6 hv17
  refine (show ∀ {ctx rest : SepProp} {r : MachineRegs},
      (let rbCur := r; Reaches onExit _ (ctx ∗ regsOwn rbCur ∗ rest) post) →
      Reaches onExit _ (ctx ∗ regsOwn r ∗ rest) post from fun k => k) ?_
  intro rbCur
  have hrb : rbCur = { nttABaseRegs rb0 sp inPtr x8Val zBase with
      x0 := BitVec.ofNat 64 (4 * (b + 1)), x2 := rbCur.x2
      x9 := (outBase + BitVec.ofNat 64 (32 * (b + 1))) + 16#64, x17 := outBase, x18 := nextIdx
      pstate := subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64, fpsr := rbCur.fpsr, simd := rbCur.simd } := by
    dsimp only [rbCur, nttABaseRegs]
    simp only [Decaps768ReencNoiseCbd.bv64_add_def, hx0_next, hx9_step]
  refine Reaches.mono_pre ?_ (hNext rbCur.x2 rbCur.fpsr rbCur.simd rfl rfl rfl)
  rw [← hrb, ← hzAddr, hLo, hHi]; sep_perm

private theorem step_stage6_sub_from {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr outBase x8Val zBase nextIdx : BitVec 64} (v5 : Fin 32 → BitVec 128)
    (hsp_align : sp.toNat % 16 = 0) (hout_align : outBase.toNat % 16 = 0)
    (hz_bnd : zBase.toNat + 256 ≤ 2 ^ 64) (hout_bnd : outBase.toNat + 512 ≤ 2 ^ 64) :
    ∀ (rem b : Nat) {x2v : BitVec 64} {pst0 : PState} {fpsr0 : BitVec 32} {sr0 : SimdRegs}
      {R : SepProp} {post : BitVec 64 → SepProp},
      b + rem = 16 → rem > 0 →
      sr0.v6 = word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0 → sr0.v17 = dup8x16 3329#16 →
      (∀ (x2' : BitVec 64) (pst' : PState) (fpsr' : BitVec 32) (sr1 : SimdRegs),
        sr1.v0 = dup8x16 62209#16 → sr1.v17 = dup8x16 3329#16 →
        Reaches onExit (pl.atomAddr stage6SubAtom.id + 0x0060#64)
          (CodeAtomLoaded stage6SubAtom pl ∗
            regsOwn { nttABaseRegs rb0 sp inPtr x8Val zBase with
              x0 := 0x40#64, x2 := x2', x9 := (outBase + 512#64) + 16#64
              x17 := outBase, x18 := nextIdx, pstate := pst', fpsr := fpsr', simd := sr1 } ∗
            sliceSlots (zBase + 64#64) .discarded (zetasAtom.bytes.drop 64) (4 * b) 4 rem ∗
            vec16PairsFrom outBase .full (hwStage6Vecs v5) b rem ∗ R) post) →
      Reaches onExit (pl.atomAddr stage6SubAtom.id)
        (CodeAtomLoaded stage6SubAtom pl ∗
          regsOwn { nttABaseRegs rb0 sp inPtr x8Val zBase with
            x0 := BitVec.ofNat 64 (4 * b), x2 := x2v, x9 := (outBase + BitVec.ofNat 64 (32 * b)) + 16#64
            x17 := outBase, x18 := nextIdx, pstate := pst0, fpsr := fpsr0, simd := sr0 } ∗
          sliceSlots (zBase + 64#64) .discarded (zetasAtom.bytes.drop 64) (4 * b) 4 rem ∗
          vec16PairsFrom outBase .full v5 b rem ∗ R) post := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ _ _ hgt; omega
  | succ rem ih =>
    intro b x2v pst0 fpsr0 sr0 R post hsum _ hv6 hv17 hDone
    cases rem with
    | zero =>
      have hb15 : b = 15 := by omega
      subst hb15; dsimp only [sliceSlots, vec16PairsFrom]; simp only [AtomSep.sepConj_emp]
      refine Reaches.mono_pre (by sep_perm)
        (step_stage6_body (inPtr := inPtr) (x8Val := x8Val) (nextIdx := nextIdx) (b := 15) (x2v := x2v) (pst0 := pst0) (fpsr0 := fpsr0) (sr0 := sr0)
          (R := R) rb0 v5 (by decide) hsp_align hout_align hz_bnd hout_bnd hv6 hv17 fun x2' fpsr' sr1 hv0 _ hv17' => ?_)
      dsimp only [nttABaseRegs]; sym_branch _hbr
      refine Reaches.mono_pre ?_ (hDone x2' (subPState 0x40#64 0x40#64) fpsr' sr1 hv0 (hv17'.trans hv17))
      dsimp only [nttABaseRegs, sliceSlots, vec16PairsFrom]; simp only [AtomSep.sepConj_emp]; sep_perm
    | succ rem' =>
      have hb : b < 16 := by omega
      have hlt16 : b + 1 < 16 := by omega
      dsimp only [sliceSlots, vec16PairsFrom]
      refine Reaches.mono_pre ?_
        (step_stage6_body (inPtr := inPtr) (x8Val := x8Val) (nextIdx := nextIdx) (b := b) (x2v := x2v) (pst0 := pst0) (fpsr0 := fpsr0) (sr0 := sr0)
          (R := sliceSlots (zBase + 64#64) .discarded (zetasAtom.bytes.drop 64) (4 * b + 4) 4 (rem' + 1) ∗
            vec16PairsFrom outBase .full v5 (b + 1) (rem' + 1) ∗ R)
          rb0 v5 hb hsp_align hout_align hz_bnd hout_bnd hv6 hv17 fun x2' fpsr' sr1 _ hv6' hv17' => ?_)
      · dsimp only [sliceSlots, vec16PairsFrom]; sep_perm
      cases sr1; dsimp only [nttABaseRegs]; sym_branch hbr
      · rw [BitVec.add_zero]
        have hmul : 4 * b + 4 = 4 * (b + 1) := by omega
        rw [hmul]
        refine Reaches.mono_pre ?_
          (ih (b + 1) (x2v := x2') (pst0 := subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64) (fpsr0 := fpsr')
            (R := ptsTo ((zBase + 64#64) + BitVec.ofNat 64 (4 * b)) .discarded (AtomSep.Pure.readSlice (zetasAtom.bytes.drop 64) (4 * b) 4) ∗
              ptsTo (outBase + BitVec.ofNat 64 (32 * b)) .full
                (leBytes128 (hwStage6Vecs v5 ⟨(2 * b) % 32, Nat.mod_lt _ (Nat.zero_lt_succ 31)⟩) ++
                 leBytes128 (hwStage6Vecs v5 ⟨(2 * b + 1) % 32, Nat.mod_lt _ (Nat.zero_lt_succ 31)⟩)) ∗ R)
            (by omega) (by omega) (hv6'.trans hv6) (hv17'.trans hv17) fun x2'' pst'' fpsr'' sr2 hv0_2 hv17_2 => ?_)
        · dsimp only [nttABaseRegs, sliceSlots, vec16PairsFrom]; sep_perm
        refine Reaches.mono_pre ?_ (hDone x2'' pst'' fpsr'' sr2 hv0_2 hv17_2)
        dsimp only [sliceSlots, vec16PairsFrom]; rw [hmul]; sep_perm
      · rw [bne_0x40_true_of_lt hlt16] at hbr; cases hbr

private theorem step_stage7_setup_sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr outBase x8Val zBase nextIdx x0v x2v x9v : BitVec 64}
    {pst0 : PState} {fpsr0 : BitVec 32} {sr0 : SimdRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsp_align : sp.toNat % 16 = 0)
    (hNext : Reaches onExit (pl.atomAddr stage7SetupSubAtom.id + 0x000c#64)
      (CodeAtomLoaded stage7SetupSubAtom pl ∗
        regsOwn { nttABaseRegs rb0 sp inPtr x8Val zBase with
          x0 := x8Val, x2 := x2v, x9 := 0#64, x17 := outBase, x18 := nextIdx, pstate := pst0, fpsr := fpsr0
          simd := { sr0 with v6 := word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0 } } ∗
        ptsTo (sp + 0x240#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0)) ∗ R) post) :
    Reaches onExit (pl.atomAddr stage7SetupSubAtom.id)
      (CodeAtomLoaded stage7SetupSubAtom pl ∗
        regsOwn { nttABaseRegs rb0 sp inPtr x8Val zBase with
          x0 := x0v, x2 := x2v, x9 := x9v, x17 := outBase, x18 := nextIdx, pstate := pst0, fpsr := fpsr0, simd := sr0 } ∗
        ptsTo (sp + 0x240#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0)) ∗ R) post := by
  dsimp only [stage7SetupSubAtom, nttABaseRegs]; fast_raw_steps to 0x000c
  refine Reaches.mono_pre ?_ hNext; dsimp only [nttABaseRegs]; sep_perm

private theorem step_stage7_body {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr outBase x8Val zBase nextIdx x2v : BitVec 64}
    {pst0 : PState} {fpsr0 : BitVec 32} {sr0 : SimdRegs}
    (v6_in : Fin 32 → BitVec 128) {b : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hb : b < 16) (_hsp_align : sp.toNat % 16 = 0) (hout_align : outBase.toNat % 16 = 0)
    (hz_bnd : zBase.toNat + 256 ≤ 2 ^ 64) (hout_bnd : outBase.toNat + 512 ≤ 2 ^ 64)
    (hv0 : sr0.v0 = dup8x16 62209#16)
    (hv6 : sr0.v6 = word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0) (hv17 : sr0.v17 = dup8x16 3329#16)
    (hNext : ∀ (x2' : BitVec 64) (fpsr' : BitVec 32) (sr1 : SimdRegs),
      sr1.v0 = sr0.v0 → sr1.v6 = sr0.v6 → sr1.v17 = sr0.v17 →
      Reaches onExit (pl.atomAddr stage7SubAtom.id + 0x0054#64)
        (CodeAtomLoaded stage7SubAtom pl ∗
          regsOwn { nttABaseRegs rb0 sp inPtr x8Val zBase with
            x0 := (outBase + BitVec.ofNat 64 (32 * (b + 1))) + 16#64, x2 := x2'
            x9 := BitVec.ofNat 64 (8 * (b + 1)), x17 := outBase, x18 := nextIdx
            pstate := subPState (BitVec.ofNat 64 (8 * b) + 8#64) 0x80#64, fpsr := fpsr', simd := sr1 } ∗
          ptsTo ((zBase + 128#64) + BitVec.ofNat 64 (8 * b)) .discarded (AtomSep.Pure.readSlice (zetasAtom.bytes.drop 128) (8 * b) 8) ∗
          ptsTo (outBase + BitVec.ofNat 64 (32 * b)) .full
            (leBytes128 (hwStage7Vecs v6_in ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩) ++
             leBytes128 (hwStage7Vecs v6_in ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post) :
    Reaches onExit (pl.atomAddr stage7SubAtom.id)
      (CodeAtomLoaded stage7SubAtom pl ∗
        regsOwn { nttABaseRegs rb0 sp inPtr x8Val zBase with
          x0 := (outBase + BitVec.ofNat 64 (32 * b)) + 16#64, x2 := x2v, x9 := BitVec.ofNat 64 (8 * b)
          x17 := outBase, x18 := nextIdx, pstate := pst0, fpsr := fpsr0, simd := sr0 } ∗
        ptsTo ((zBase + 128#64) + BitVec.ofNat 64 (8 * b)) .discarded (AtomSep.Pure.readSlice (zetasAtom.bytes.drop 128) (8 * b) 8) ∗
        ptsTo (outBase + BitVec.ofNat 64 (32 * b)) .full
          (leBytes128 (v6_in ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩) ++
           leBytes128 (v6_in ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post := by
  have hzAddr : (zBase + 128#64) + BitVec.ofNat 64 (8 * b) = (zBase + BitVec.ofNat 64 (8 * b)) + 128#64 := by
    simp only [BitVec.add_assoc, BitVec.add_comm 128#64 (BitVec.ofNat 64 (8 * b))]
  have hx9_next : BitVec.ofNat 64 (8 * b) + 8#64 = BitVec.ofNat 64 (8 * (b + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx0_step : ((outBase + BitVec.ofNat 64 (32 * b)) + 16#64) + 32#64 =
      (outBase + BitVec.ofNat 64 (32 * (b + 1))) + 16#64 := by
    simp only [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hzLen : (AtomSep.Pure.readSlice (zetasAtom.bytes.drop 128) (8 * b) 8).length = 8 := by
    have : zetasAtom.bytes.length = 256 := by decide
    simp [AtomSep.Pure.readSlice, this]; omega
  rw [hzAddr]
  have ⟨hpa_align, hpa_bnd⟩ := pair_align_bnd hb hout_align hout_bnd
  have hza_bnd : ((zBase + BitVec.ofNat 64 (8 * b)) + 128#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]; omega)]
    rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]; omega
  generalize hpa_def : outBase + BitVec.ofNat 64 (32 * b) = pairAddr at hpa_align hpa_bnd ⊢
  generalize hzOff_def : BitVec.ofNat 64 (8 * b) = zOff at hza_bnd ⊢
  rcases sr0 with ⟨rv0, v1, v2, v3, v4, v5r, rv6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, rv17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only [nttABaseRegs] at hv0 hv6 hv17 ⊢
  rw [show ∀ a d : BitVec 64, (a + d) + 128#64 = Add.add a d + 128#64 from fun _ _ => rfl]
  ntt768_chunk_steps (chunk := 32, maxChunks := 2, latch := false) to 0x0054
  rw [show ∀ a d : BitVec 64, Add.add a d + 128#64 = (a + d) + 128#64 from fun _ _ => rfl]
  subst hpa_def hzOff_def
  simp only [readReg64_gpr_9]
  have ⟨hLo, hHi⟩ := hwStage7_step_eq v6_in b hb rv0 rv6 rv17 hv0 hv6 hv17
  refine (show ∀ {ctx rest : SepProp} {r : MachineRegs},
      (let rbCur := r; Reaches onExit _ (ctx ∗ regsOwn rbCur ∗ rest) post) →
      Reaches onExit _ (ctx ∗ regsOwn r ∗ rest) post from fun k => k) ?_
  intro rbCur
  have hrb : rbCur = { nttABaseRegs rb0 sp inPtr x8Val zBase with
      x0 := (outBase + BitVec.ofNat 64 (32 * (b + 1))) + 16#64, x2 := rbCur.x2
      x9 := BitVec.ofNat 64 (8 * (b + 1)), x17 := outBase, x18 := nextIdx
      pstate := subPState (BitVec.ofNat 64 (8 * b) + 8#64) 0x80#64, fpsr := rbCur.fpsr, simd := rbCur.simd } := by
    dsimp only [rbCur, nttABaseRegs]
    simp only [Decaps768ReencNoiseCbd.bv64_add_def, hx9_next, hx0_step]
  refine Reaches.mono_pre ?_ (hNext rbCur.x2 rbCur.fpsr rbCur.simd rfl rfl rfl)
  rw [← hrb, ← hzAddr, hLo, hHi]; sep_perm

private theorem step_stage7_sub_from {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr outBase x8Val zBase nextIdx : BitVec 64} (v6_in : Fin 32 → BitVec 128)
    (hsp_align : sp.toNat % 16 = 0) (hout_align : outBase.toNat % 16 = 0)
    (hz_bnd : zBase.toNat + 256 ≤ 2 ^ 64) (hout_bnd : outBase.toNat + 512 ≤ 2 ^ 64) :
    ∀ (rem b : Nat) {x2v : BitVec 64} {pst0 : PState} {fpsr0 : BitVec 32} {sr0 : SimdRegs}
      {R : SepProp} {post : BitVec 64 → SepProp},
      b + rem = 16 → rem > 0 → sr0.v0 = dup8x16 62209#16 →
      sr0.v6 = word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0 → sr0.v17 = dup8x16 3329#16 →
      (∀ (x2' : BitVec 64) (pst' : PState) (fpsr' : BitVec 32) (sr1 : SimdRegs),
        Reaches onExit (pl.atomAddr stage7SubAtom.id + 0x0058#64)
          (CodeAtomLoaded stage7SubAtom pl ∗
            regsOwn { nttABaseRegs rb0 sp inPtr x8Val zBase with
              x0 := (outBase + 512#64) + 16#64, x2 := x2', x9 := 0x80#64
              x17 := outBase, x18 := nextIdx, pstate := pst', fpsr := fpsr', simd := sr1 } ∗
            sliceSlots (zBase + 128#64) .discarded (zetasAtom.bytes.drop 128) (8 * b) 8 rem ∗
            vec16PairsFrom outBase .full (hwStage7Vecs v6_in) b rem ∗ R) post) →
      Reaches onExit (pl.atomAddr stage7SubAtom.id)
        (CodeAtomLoaded stage7SubAtom pl ∗
          regsOwn { nttABaseRegs rb0 sp inPtr x8Val zBase with
            x0 := (outBase + BitVec.ofNat 64 (32 * b)) + 16#64, x2 := x2v, x9 := BitVec.ofNat 64 (8 * b)
            x17 := outBase, x18 := nextIdx, pstate := pst0, fpsr := fpsr0, simd := sr0 } ∗
          sliceSlots (zBase + 128#64) .discarded (zetasAtom.bytes.drop 128) (8 * b) 8 rem ∗
          vec16PairsFrom outBase .full v6_in b rem ∗ R) post := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ _ _ hgt; omega
  | succ rem ih =>
    intro b x2v pst0 fpsr0 sr0 R post hsum _ hv0 hv6 hv17 hDone
    cases rem with
    | zero =>
      have hb15 : b = 15 := by omega
      subst hb15; dsimp only [sliceSlots, vec16PairsFrom]; simp only [AtomSep.sepConj_emp]
      refine Reaches.mono_pre (by sep_perm)
        (step_stage7_body (inPtr := inPtr) (x8Val := x8Val) (nextIdx := nextIdx) (b := 15) (x2v := x2v) (pst0 := pst0) (fpsr0 := fpsr0) (sr0 := sr0)
          (R := R) rb0 v6_in (by decide) hsp_align hout_align hz_bnd hout_bnd hv0 hv6 hv17 fun x2' fpsr' sr1 _ _ _ => ?_)
      dsimp only [nttABaseRegs]; sym_branch _hbr
      refine Reaches.mono_pre ?_ (hDone x2' (subPState 0x80#64 0x80#64) fpsr' sr1)
      dsimp only [nttABaseRegs, sliceSlots, vec16PairsFrom]; simp only [AtomSep.sepConj_emp]; sep_perm
    | succ rem' =>
      have hb : b < 16 := by omega
      have hlt16 : b + 1 < 16 := by omega
      dsimp only [sliceSlots, vec16PairsFrom]
      refine Reaches.mono_pre ?_
        (step_stage7_body (inPtr := inPtr) (x8Val := x8Val) (nextIdx := nextIdx) (b := b) (x2v := x2v) (pst0 := pst0) (fpsr0 := fpsr0) (sr0 := sr0)
          (R := sliceSlots (zBase + 128#64) .discarded (zetasAtom.bytes.drop 128) (8 * b + 8) 8 (rem' + 1) ∗
            vec16PairsFrom outBase .full v6_in (b + 1) (rem' + 1) ∗ R)
          rb0 v6_in hb hsp_align hout_align hz_bnd hout_bnd hv0 hv6 hv17 fun x2' fpsr' sr1 hv0' hv6' hv17' => ?_)
      · dsimp only [sliceSlots, vec16PairsFrom]; sep_perm
      cases sr1; dsimp only [nttABaseRegs]; sym_branch hbr
      · rw [BitVec.add_zero]
        have hmul : 8 * b + 8 = 8 * (b + 1) := by omega
        rw [hmul]
        refine Reaches.mono_pre ?_
          (ih (b + 1) (x2v := x2') (pst0 := subPState (BitVec.ofNat 64 (8 * b) + 8#64) 0x80#64) (fpsr0 := fpsr')
            (R := ptsTo ((zBase + 128#64) + BitVec.ofNat 64 (8 * b)) .discarded (AtomSep.Pure.readSlice (zetasAtom.bytes.drop 128) (8 * b) 8) ∗
              ptsTo (outBase + BitVec.ofNat 64 (32 * b)) .full
                (leBytes128 (hwStage7Vecs v6_in ⟨(2 * b) % 32, Nat.mod_lt _ (Nat.zero_lt_succ 31)⟩) ++
                 leBytes128 (hwStage7Vecs v6_in ⟨(2 * b + 1) % 32, Nat.mod_lt _ (Nat.zero_lt_succ 31)⟩)) ∗ R)
            (by omega) (by omega) (hv0'.trans hv0) (hv6'.trans hv6) (hv17'.trans hv17) fun x2'' pst'' fpsr'' sr2 => ?_)
        · dsimp only [nttABaseRegs, sliceSlots, vec16PairsFrom]; sep_perm
        refine Reaches.mono_pre ?_ (hDone x2'' pst'' fpsr'' sr2)
        dsimp only [sliceSlots, vec16PairsFrom]; rw [hmul]; sep_perm
      · rw [bne_0x80_true_of_lt hlt16] at hbr; cases hbr

private theorem step_barrett_sub {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr outBase x8Val zBase nextIdx x0v x2v x9v : BitVec 64}
    {pst0 : PState} {fpsr0 : BitVec 32} {sr0 : SimdRegs}
    (s7 : Vec32) {R : SepProp} {post : BitVec 64 → SepProp} (_hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr barrettSubAtom.id + 0x029c#64)
        (CodeAtomLoaded barrettSubAtom plSub ∗
          regsOwn { nttABaseRegs rb0 sp (inPtr + 0x80#64) (x8Val + 0x200#64) zBase with
            x0 := x0v, x2 := x2v, x9 := x9v, x17 := nextIdx, x18 := nextIdx
            pstate := subPState nextIdx 3#64, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          outPolySlots outBase (hwStage8Barrett s7).get ∗ R) post) :
    Reaches onExit (plSub.atomAddr barrettSubAtom.id)
      (CodeAtomLoaded barrettSubAtom plSub ∗
        regsOwn { nttABaseRegs rb0 sp inPtr x8Val zBase with
          x0 := x0v, x2 := x2v, x9 := x9v, x17 := outBase, x18 := nextIdx, pstate := pst0, fpsr := fpsr0, simd := sr0 } ∗
        outPolySlots outBase s7.get ∗ R) post := by
  dsimp only [barrettSubAtom, nttABaseRegs, outPolySlots, Vec32.get]
  fast_raw_steps to 0x0020
  ntt768_chunk_steps (chunk := 1, maxChunks := 1, latch := false) to 0x0024
  fast_raw_steps to 0x029c
  bupd_match_state [outPolySlots] (fun rbS' =>
    CodeAtomLoaded (subAtom 337 barrettBytes) plSub ∗
      regsOwn { nttABaseRegs rb0 sp (inPtr + 0x80#64) (x8Val + 0x200#64) zBase with
        x0 := x0v, x2 := x2v, x9 := x9v, x17 := nextIdx, x18 := nextIdx
        pstate := subPState nextIdx 3#64, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
      outPolySlots outBase (hwStage8Barrett s7).get ∗ R)
  rotate_right 1; · exact hNext _
  close_bupd_eqs

/-! ## 3. Single `rHat` Iteration (`+0x746c -> +0x8a2c`) & 3-Iteration Loop (`+0x746c -> +0x8a30`) -/

private theorem ptsTo_vec32_eq_pairs (base : BitVec 64) (vecs : Fin 32 → BitVec 128) :
    ptsTo base .full (vec32ToBytes vecs) = vec16PairsFrom base .full vecs 0 16 := by
  rw [ptsTo_vec32ToBytes_eq_slots16, vec16PairsFrom_eq_slots16 base .full vecs 0 16 (by decide)]

private abbrev cst3e0 (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x240#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0))
private abbrev cst3d0 (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x250#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0))

section NttBIrreducible
attribute [local irreducible] hwStage6Vecs hwStage7Vecs hwStage8Barrett cbd2CstSlots

private theorem step_reenc_nttB {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbSA : MachineRegs) {sp inPtr outBase x8Val zBase idx : BitVec 64} (v5 : Fin 32 → BitVec 128)
    {R : SepProp} {post : BitVec 64 → SepProp} (hsp : sp.toNat % 16 = 0) (hout_align : outBase.toNat % 16 = 0)
    (hz_bnd : zBase.toNat + 256 ≤ 2 ^ 64) (hout_bnd : outBase.toNat + 512 ≤ 2 ^ 64)
    (hz_eq : zBase = pl0.atomAddr zetasAtom.id) (hx8_eq : x8Val = outBase + 16#64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x8a2c#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ RODataAtomLoaded zetasAtom pl0 ∗
          regsOwn { nttABaseRegs rb0 sp (inPtr + 0x80#64) (x8Val + 0x200#64) zBase with
            x0 := (outBase + 512#64) + 16#64, x2 := rbSB.x2, x9 := 0x80#64, x17 := idx + 1#64, x18 := idx + 1#64
            pstate := subPState (idx + 1#64) 3#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cst3e0 sp ∗ ptsTo outBase .full (vec32ToBytes (hwStage8Barrett (Vec32.ofFn (hwStage7Vecs (hwStage6Vecs v5)))).get) ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x86cc#64)
      (RODataAtomLoaded zetasAtom pl0 ∗ CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        regsOwn (nttAExitRegs rb0 rbSA sp inPtr outBase x8Val zBase idx) ∗ cst3e0 sp ∗ ptsTo outBase .full (vec32ToBytes v5) ∗ R) post := by
  let c3e0 := cst3e0 sp; set v6 := hwStage6Vecs v5; set v7 := hwStage7Vecs v6; let s7 := Vec32.ofFn v7
  let z6 := sliceSlots (zBase + 64#64) .discarded (zetasAtom.bytes.drop 64) 0 4 16
  let z7 := sliceSlots (zBase + 128#64) .discarded (zetasAtom.bytes.drop 128) 0 8 16
  have hs7_get : s7.get = v7 := by funext k; exact Vec32.get_ofFn v7 k
  have hZetaPts : RODataAtomLoaded zetasAtom pl0 ⊢ z6 ∗ z7 := by
    dsimp only [z6, z7]; rw [hz_eq]; exact (roDataAtomLoaded_noRelocs rfl (by decide)).trans (zetas_slices_extract _)
  refine reaches_with_subCtx hZetaPts ?_
  rw [ptsTo_vec32_eq_pairs outBase v5]
  have hExitEq : nttAExitRegs rb0 rbSA sp inPtr outBase x8Val zBase idx =
      { nttABaseRegs rb0 sp inPtr x8Val zBase with
        x0 := BitVec.ofNat 64 (4 * 0), x2 := sp + 0x2fd0#64, x9 := (outBase + BitVec.ofNat 64 (32 * 0)) + 16#64
        x17 := outBase, x18 := idx + 1#64, pstate := rbSA.pstate, fpsr := rbSA.fpsr
        simd := { rbSA.simd with v6 := word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0, v17 := dup8x16 3329#16 } } := by
    simp only [Nat.mul_zero, BitVec.add_zero]; dsimp only [nttAExitRegs]; rw [← hx8_eq]
  rw [hExitEq]
  refine Reaches.mono_pre (by sep_perm)
    (step_subAtom_lift_regs (len := 0x0060)
      (Pre := regsOwn { nttABaseRegs rb0 sp inPtr x8Val zBase with
          x0 := BitVec.ofNat 64 (4 * 0), x2 := sp + 0x2fd0#64, x9 := (outBase + BitVec.ofNat 64 (32 * 0)) + 16#64
          x17 := outBase, x18 := idx + 1#64, pstate := rbSA.pstate, fpsr := rbSA.fpsr
          simd := { rbSA.simd with v6 := word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0, v17 := dup8x16 3329#16 } } ∗ z6 ∗ vec16PairsFrom outBase .full v5 0 16)
      (R := z7 ∗ RODataAtomLoaded zetasAtom pl0 ∗ c3e0 ∗ R)
      (ExitPre := fun rbS6 => ⌜rbS6.simd.v0 = dup8x16 62209#16 ∧ rbS6.simd.v17 = dup8x16 3329#16⌝ ∗
        regsOwn { nttABaseRegs rb0 sp inPtr x8Val zBase with
          x0 := 0x40#64, x2 := rbS6.x2, x9 := (outBase + 512#64) + 16#64, x17 := outBase, x18 := idx + 1#64, pstate := rbS6.pstate, fpsr := rbS6.fpsr, simd := rbS6.simd } ∗
        z6 ∗ vec16PairsFrom outBase .full v6 0 16)
      (stage6_sub pl0) (by rw [BitVec.add_assoc]; rfl)
      (fun R' hDone => by
        simp only [AtomSep.sepConj_assoc]
        exact step_stage6_sub_from (inPtr := inPtr) (outBase := outBase) (x8Val := x8Val) (zBase := zBase) (nextIdx := idx + 1#64)
          rb0 v5 hsp hout_align hz_bnd hout_bnd 16 0 (by decide) (by decide) rfl rfl fun x2_6 pst_6 fpsr_6 sr_6 hv0_6 hv17_6 =>
            Reaches.mono_pre (by sep_frame) (hDone { nttABaseRegs rb0 sp inPtr x8Val zBase with x2 := x2_6, pstate := pst_6, fpsr := fpsr_6, simd := sr_6 }))
      fun rbS6 => ?_)
  rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm (CodeAtomLoaded decapsulateNeonAtom pl0), AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
  refine AtomSep.Reaches.pure_left fun hPure6 => ?_; obtain ⟨hv0_6, hv17_6⟩ := hPure6
  refine Reaches.mono_pre (by sep_perm)
    (step_subAtom_lift_regs (len := 0x000c)
      (Pre := regsOwn { nttABaseRegs rb0 sp inPtr x8Val zBase with
          x0 := 0x40#64, x2 := rbS6.x2, x9 := (outBase + 512#64) + 16#64, x17 := outBase, x18 := idx + 1#64, pstate := rbS6.pstate, fpsr := rbS6.fpsr, simd := rbS6.simd } ∗ c3e0)
      (R := z6 ∗ vec16PairsFrom outBase .full v6 0 16 ∗ z7 ∗ RODataAtomLoaded zetasAtom pl0 ∗ R)
      (ExitPre := fun _ => regsOwn { nttABaseRegs rb0 sp inPtr x8Val zBase with
          x0 := x8Val, x2 := rbS6.x2, x9 := 0#64, x17 := outBase, x18 := idx + 1#64, pstate := rbS6.pstate, fpsr := rbS6.fpsr
          simd := { rbS6.simd with v6 := word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0 } } ∗ c3e0)
      (stage7Setup_sub pl0) (by rw [BitVec.add_assoc]; rfl)
      (fun R' hDone => by dsimp only [c3e0, cst3e0]; simp only [AtomSep.sepConj_assoc]; exact step_stage7_setup_sub rb0 hsp (Reaches.mono_pre (by sep_perm) (hDone rbS6)))
      fun _ => ?_)
  have hx8_0 : x8Val = (outBase + BitVec.ofNat 64 (32 * 0)) + 16#64 := by simp only [Nat.mul_zero, BitVec.add_zero]; exact hx8_eq
  refine Reaches.mono_pre (by dsimp only [nttABaseRegs]; rw [← hx8_0]; sep_perm)
    (step_subAtom_lift_regs (len := 0x0058)
      (Pre := regsOwn { nttABaseRegs rb0 sp inPtr x8Val zBase with
          x0 := (outBase + BitVec.ofNat 64 (32 * 0)) + 16#64, x2 := rbS6.x2, x9 := BitVec.ofNat 64 (8 * 0), x17 := outBase, x18 := idx + 1#64, pstate := rbS6.pstate, fpsr := rbS6.fpsr
          simd := { rbS6.simd with v6 := word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0 } } ∗ z7 ∗ vec16PairsFrom outBase .full v6 0 16)
      (R := z6 ∗ RODataAtomLoaded zetasAtom pl0 ∗ c3e0 ∗ R)
      (ExitPre := fun rbS7 => regsOwn { nttABaseRegs rb0 sp inPtr x8Val zBase with
          x0 := (outBase + 512#64) + 16#64, x2 := rbS7.x2, x9 := 0x80#64, x17 := outBase, x18 := idx + 1#64, pstate := rbS7.pstate, fpsr := rbS7.fpsr, simd := rbS7.simd } ∗
        z7 ∗ vec16PairsFrom outBase .full v7 0 16)
      (stage7_sub pl0) (by rw [BitVec.add_assoc]; rfl)
      (fun R' hDone => by
        simp only [AtomSep.sepConj_assoc]
        exact step_stage7_sub_from (inPtr := inPtr) (outBase := outBase) (x8Val := x8Val) (zBase := zBase) (nextIdx := idx + 1#64)
          rb0 v6 hsp hout_align hz_bnd hout_bnd 16 0 (by decide) (by decide) hv0_6 rfl hv17_6 fun x2_7 pst_7 fpsr_7 sr_7 =>
            Reaches.mono_pre (by sep_perm) (hDone { nttABaseRegs rb0 sp inPtr x8Val zBase with x2 := x2_7, pstate := pst_7, fpsr := fpsr_7, simd := sr_7 }))
      fun rbS7 => ?_)
  rw [← ptsTo_vec32_eq_pairs outBase v7, ← outPolySlots_eq_ptsTo outBase v7, ← hs7_get]
  let rb7 := { nttABaseRegs rb0 sp inPtr x8Val zBase with
    x0 := (outBase + 512#64) + 16#64, x2 := rbS7.x2, x9 := 0x80#64, x17 := outBase, x18 := idx + 1#64, pstate := rbS7.pstate, fpsr := rbS7.fpsr, simd := rbS7.simd }
  refine Reaches.mono_pre
    (Entails.trans (by sep_perm : _ ⊢ (z6 ∗ z7) ∗ (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ (regsOwn rb7 ∗ outPolySlots outBase s7.get) ∗ (RODataAtomLoaded zetasAtom pl0 ∗ c3e0 ∗ R)))
      (AtomSep.sepConj_elim_right _ _))
    (step_subAtom_lift_regs (len := 0x029c) (Pre := regsOwn rb7 ∗ outPolySlots outBase s7.get) (R := RODataAtomLoaded zetasAtom pl0 ∗ c3e0 ∗ R)
      (ExitPre := fun rbSB => regsOwn { nttABaseRegs rb0 sp (inPtr + 0x80#64) (x8Val + 0x200#64) zBase with
          x0 := (outBase + 512#64) + 16#64, x2 := rbS7.x2, x9 := 0x80#64, x17 := idx + 1#64, x18 := idx + 1#64
          pstate := subPState (idx + 1#64) 3#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗ outPolySlots outBase (hwStage8Barrett s7).get)
      (barrett_sub pl0) (by rw [BitVec.add_assoc]; rfl)
      (fun R' hDone => by simp only [AtomSep.sepConj_assoc]; exact step_barrett_sub rb0 s7 hsp fun rbSB => Reaches.mono_pre (by sep_perm) (hDone rbSB))
      fun rbSB => ?_)
  rw [outPolySlots_eq_ptsTo]
  exact Reaches.mono_pre (by dsimp only [c3e0, cst3e0]; sep_perm) (hNext { rbSB with x2 := rbS7.x2 })

private theorem step_rhat_one_iter {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr outBase x8Val zBase idx x0v x2v x9v x18v : BitVec 64}
    {pst0 : PState} {fpsr0 : BitVec 32} {sr0 : SimdRegs} {bs : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hout_align : outBase.toNat % 16 = 0)
    (hz_bnd : zBase.toNat + 256 ≤ 2 ^ 64) (hout_bnd : outBase.toNat + 512 ≤ 2 ^ 64)
    (hbs : bs.length = 128) (hout : (sp + 0x4b60#64) + (idx <<< 9) = outBase) (hx8_eq : x8Val = outBase + 16#64)
    (hNext : ∀ (x0' x2' x9' : BitVec 64) (fpsr' : BitVec 32) (sr' : SimdRegs),
      let rHat := neonPolyNttBinomial16 (neonCbd2Poly16 bs)
      PolyBounded16 1664 rHat → PolyRepresents rHat (polyNtt (samplePolyCbd2 bs)) →
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x8a2c#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ RODataAtomLoaded zetasAtom pl0 ∗
          regsOwn { nttABaseRegs rb0 sp (inPtr + 0x80#64) (x8Val + 0x200#64) zBase with
            x0 := x0', x2 := x2', x9 := x9', x17 := idx + 1#64, x18 := idx + 1#64
            pstate := subPState (idx + 1#64) 3#64, fpsr := fpsr', simd := sr' } ∗
          cbd2CstSlots sp ∗ cst3e0 sp ∗ cst3d0 sp ∗ ptsToUninit (sp + 0x650#64) 0x1a0 ∗ ptsToUninit (sp + 0x2ed0#64) 0x200 ∗
          ptsTo outBase .full (poly16ToBytes rHat) ∗ ptsTo inPtr .full bs ∗ ptsToUninit (sp + 0x64b8#64) 8 ∗ R) post) :
    zBase = pl0.atomAddr zetasAtom.id →
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x746c#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ RODataAtomLoaded zetasAtom pl0 ∗
        regsOwn { nttABaseRegs rb0 sp inPtr x8Val zBase with
          x0 := x0v, x2 := x2v, x9 := x9v, x17 := idx, x18 := x18v, pstate := pst0, fpsr := fpsr0, simd := sr0 } ∗
        cbd2CstSlots sp ∗ cst3e0 sp ∗ cst3d0 sp ∗ ptsToUninit (sp + 0x650#64) 0x1a0 ∗ ptsToUninit (sp + 0x2ed0#64) 0x200 ∗
        ptsToUninit outBase 0x200 ∗ ptsTo inPtr .full bs ∗ ptsToUninit (sp + 0x64b8#64) 8 ∗ R) post := by
  intro hz_eq; let c3e0 := cst3e0 sp; let c3d0 := cst3d0 sp
  refine Reaches.mono_pre (by sep_perm)
    (step_rhat_cbd2 (R := RODataAtomLoaded zetasAtom pl0 ∗ c3e0 ∗ c3d0 ∗ ptsToUninit outBase 0x200 ∗ R)
      ({ nttABaseRegs rb0 sp inPtr x8Val zBase with
          x0 := x0v, x2 := x2v, x9 := x9v, x17 := idx, x18 := x18v, pstate := pst0, fpsr := fpsr0, simd := sr0 })
      hsp rfl rfl rfl rfl hbs fun rbSC hbnd2 hrep2 => ?_)
  have hf_sz : (samplePolyCbd2 bs).size = 256 := by simp [samplePolyCbd2]
  have ⟨_, hb1664, hrepNtt⟩ := neonPolyNttBinomial16_cbd2_spec hbnd2 hrep2 hf_sz
  have hp0_sz : (neonCbd2Poly16 bs).size = 256 := hbnd2.1
  refine Reaches.mono_pre (by dsimp only [nttAEntryRegs, nttABaseRegs, c3d0, cst3d0]; sep_perm)
    (step_reenc_nttA (inPtr := inPtr) (x8Val := x8Val) (zBase := zBase)
      (R := RODataAtomLoaded zetasAtom pl0 ∗ cbd2CstSlots sp ∗ c3e0 ∗ ptsTo inPtr .full bs ∗ ptsToUninit (sp + 0x64b8#64) 8 ∗ R)
      rb0 rbSC (PolyVec128 (neonCbd2Poly16 bs)) hsp hout fun rbSA => ?_)
  set v5 := hwFwdStages1To5Vecs (PolyVec128 (neonCbd2Poly16 bs))
  refine Reaches.mono_pre (by dsimp only [c3e0, cst3e0, c3d0, cst3d0]; sep_perm)
    (step_reenc_nttB (inPtr := inPtr) (idx := idx)
      (R := cbd2CstSlots sp ∗ c3d0 ∗ ptsToUninit (sp + 0x650#64) 0x1a0 ∗ ptsToUninit (sp + 0x2ed0#64) 0x200 ∗
        ptsTo inPtr .full bs ∗ ptsToUninit (sp + 0x64b8#64) 8 ∗ R)
      rb0 rbSA v5 hsp hout_align hz_bnd hout_bnd hz_eq hx8_eq fun rbSB => ?_)
  have hFull : (hwStage8Barrett (Vec32.ofFn (hwStage7Vecs (hwStage6Vecs v5)))).get =
      PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 bs)) :=
    hwFwdNttBinomialFull_polyVec128 hp0_sz (fun c hc => hwStage6Vecs_pair v5 hc) (fun c hc => hwStage7Vecs_pair (hwStage6Vecs v5) hc)
  rw [hFull]
  refine Reaches.mono_pre ?_ (hNext ((outBase + 512#64) + 16#64) rbSB.x2 0x80#64 rbSB.fpsr rbSB.simd hb1664 hrepNtt)
  dsimp only [poly16ToBytes, c3d0, cst3d0, cst3e0]; sep_perm

end NttBIrreducible

private theorem rhatLoop_enter {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hBody : Reaches onExit ((shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x746c#64)).atomAddr rhatLoopSubAtom.id + 0x15c0#64)
      (CodeAtomLoaded rhatLoopSubAtom (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x746c#64)) ∗
        regsOwn rb ∗ (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ RODataAtomLoaded zetasAtom pl0 ∗ R)) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x8a2c#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ RODataAtomLoaded zetasAtom pl0 ∗ regsOwn rb ∗ R) post := by
  have hSub := rhatLoop_sub pl0
  have hDup : (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ RODataAtomLoaded zetasAtom pl0 ∗ regsOwn rb ∗ R) ⊢
      CodeAtomLoaded rhatLoopSubAtom (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x746c#64)) ∗
      regsOwn rb ∗ (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ RODataAtomLoaded zetasAtom pl0 ∗ R) := by
    conv => lhs; lhs; rw [AtomSep.pers_dup (CodeAtomLoaded decapsulateNeonAtom pl0)]
    exact Entails.trans (AtomSep.sepConj_mono (AtomSep.sepConj_mono hSub (Entails.refl _)) (Entails.refl _)) (by sep_perm)
  rw [show pl0.atomAddr decapsulateNeonAtom.id + 0x8a2c#64 =
      (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x746c#64)).atomAddr rhatLoopSubAtom.id + 0x15c0#64 by
    dsimp only [shiftPl]; rw [BitVec.add_assoc]; rfl]
  exact Reaches.mono_pre hDup hBody

private theorem drop_loop_sub (subP mainP zP rP restP : SepProp) :
    (subP ∗ rP ∗ (mainP ∗ zP ∗ restP)) ⊢ mainP ∗ zP ∗ rP ∗ restP :=
  Entails.trans (AtomSep.sepConj_elim_right _ _) (by sep_perm)

private theorem step_rhat_branch_taken {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    {rb : MachineRegs} {idx1 : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpst : rb.pstate = subPState idx1 3#64) (_hne : (idx1 != 3#64) = true)
    (hNext : Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x746c#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ RODataAtomLoaded zetasAtom pl0 ∗ regsOwn rb ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x8a2c#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ RODataAtomLoaded zetasAtom pl0 ∗ regsOwn rb ∗ R) post := by
  refine rhatLoop_enter ?_
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pst, fpsr, sr⟩
  dsimp only at hpst; subst hpst; sym_branch _hbr
  dsimp only [shiftPl]; rw [BitVec.add_zero]; exact Reaches.mono_pre (drop_loop_sub _ _ _ _ _) hNext

private theorem step_rhat_branch_exit {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp} (hpst : rb.pstate = subPState 3#64 3#64)
    (hNext : Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x8a30#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ RODataAtomLoaded zetasAtom pl0 ∗ regsOwn rb ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x8a2c#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ RODataAtomLoaded zetasAtom pl0 ∗ regsOwn rb ∗ R) post := by
  refine rhatLoop_enter ?_
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pst, fpsr, sr⟩
  dsimp only at hpst; subst hpst; sym_branch _hbr; dsimp only [shiftPl]
  rw [show (pl0.atomAddr decapsulateNeonAtom.id + 0x746c#64) + 0x15c4#64 =
      pl0.atomAddr decapsulateNeonAtom.id + 0x8a30#64 by rw [BitVec.add_assoc]; rfl]
  exact Reaches.mono_pre (drop_loop_sub _ _ _ _ _) hNext

private theorem sp_poly_align_bnd {sp : BitVec 64} {off : Nat} (hsp : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hoff16 : off % 16 = 0) (hoff_hi : off + 512 ≤ 0x6560) :
    (sp + BitVec.ofNat 64 off).toNat % 16 = 0 ∧ (sp + BitVec.ofNat 64 off).toNat + 512 ≤ 2 ^ 64 := by
  have hoff_v : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add_of_lt (by omega), hoff_v]; omega

section LoopIrreducible
attribute [local irreducible] neonPolyNttBinomial16 neonCbd2Poly16 poly16ToBytes polyNtt samplePolyCbd2 cbd2CstSlots CodeAtomLoaded RODataAtomLoaded

/-- Full 3-iteration `rHat[0..2]` `cbd2` + forward binomial `NTT` loop (`+0x746c` -> `+0x8a30`). -/
theorem step_rhat_cbd2_ntt_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 : MachineRegs) {sp zBase : BitVec 64} {prf0 prf1 prf2 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x6560 ≤ 2 ^ 64) (hz_bnd : zBase.toNat + 256 ≤ 2 ^ 64)
    (hz_eq : zBase = pl0.atomAddr zetasAtom.id) (hp0 : prf0.length = 128) (hp1 : prf1.length = 128) (hp2 : prf2.length = 128)
    (hNext : ∀ rb' : MachineRegs,
      let rHat0 := neonPolyNttBinomial16 (neonCbd2Poly16 prf0)
      let rHat1 := neonPolyNttBinomial16 (neonCbd2Poly16 prf1)
      let rHat2 := neonPolyNttBinomial16 (neonCbd2Poly16 prf2)
      rb'.sp = sp → rb'.x22 = zBase → rb'.x29 = sp + 0x6500#64 →
      PolyBounded16 1664 rHat0 → PolyRepresents rHat0 (polyNtt (samplePolyCbd2 prf0)) →
      PolyBounded16 1664 rHat1 → PolyRepresents rHat1 (polyNtt (samplePolyCbd2 prf1)) →
      PolyBounded16 1664 rHat2 → PolyRepresents rHat2 (polyNtt (samplePolyCbd2 prf2)) →
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x8a30#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ RODataAtomLoaded zetasAtom pl0 ∗ regsOwn rb' ∗ cbd2CstSlots sp ∗
          ptsTo (sp + 0x240#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0)) ∗
          ptsTo (sp + 0x250#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)) ∗
          ptsToUninit (sp + 0x650#64) 0x1a0 ∗ ptsToUninit (sp + 0x2ed0#64) 0x200 ∗
          ptsTo (sp + 0x4b60#64) .full (poly16ToBytes rHat0) ∗ ptsTo (sp + 0x4d60#64) .full (poly16ToBytes rHat1) ∗
          ptsTo (sp + 0x4f60#64) .full (poly16ToBytes rHat2) ∗ ptsTo (sp + 0x5800#64) .full prf0 ∗
          ptsTo (sp + 0x5880#64) .full prf1 ∗ ptsTo (sp + 0x5900#64) .full prf2 ∗ ptsToUninit (sp + 0x64b8#64) 8 ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x746c#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ RODataAtomLoaded zetasAtom pl0 ∗
        regsOwn { nttABaseRegs rb0 sp (sp + 0x5800#64) (sp + 0x4b70#64) zBase with x17 := 0#64 } ∗ cbd2CstSlots sp ∗
        ptsTo (sp + 0x240#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0)) ∗
        ptsTo (sp + 0x250#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)) ∗
        ptsToUninit (sp + 0x650#64) 0x1a0 ∗ ptsToUninit (sp + 0x2ed0#64) 0x200 ∗
        ptsToUninit (sp + 0x4b60#64) 0x200 ∗ ptsToUninit (sp + 0x4d60#64) 0x200 ∗ ptsToUninit (sp + 0x4f60#64) 0x200 ∗
        ptsTo (sp + 0x5800#64) .full prf0 ∗ ptsTo (sp + 0x5880#64) .full prf1 ∗
        ptsTo (sp + 0x5900#64) .full prf2 ∗ ptsToUninit (sp + 0x64b8#64) 8 ∗ R) post := by
  have ⟨ha0, hb0⟩ := sp_poly_align_bnd (off := 0x4b60) hsp hsp_hi (by decide) (by decide)
  have ⟨ha1, hb1⟩ := sp_poly_align_bnd (off := 0x4d60) hsp hsp_hi (by decide) (by decide)
  have ⟨ha2, hb2⟩ := sp_poly_align_bnd (off := 0x4f60) hsp hsp_hi (by decide) (by decide)
  refine Reaches.mono_pre (by dsimp only [cst3e0, cst3d0]; sep_perm)
    (step_rhat_one_iter (inPtr := sp + 0x5800#64) (outBase := sp + 0x4b60#64) (x8Val := sp + 0x4b70#64) (idx := 0#64)
      (x0v := rb0.x0) (x2v := rb0.x2) (x9v := rb0.x9) (x18v := rb0.x18) (pst0 := rb0.pstate) (fpsr0 := rb0.fpsr) (sr0 := rb0.simd)
      (R := ptsToUninit (sp + 0x4d60#64) 0x200 ∗ ptsToUninit (sp + 0x4f60#64) 0x200 ∗
        ptsTo (sp + 0x5880#64) .full prf1 ∗ ptsTo (sp + 0x5900#64) .full prf2 ∗ R)
      rb0 hsp ha0 hz_bnd hb0 hp0 (by change (sp + 0x4b60#64) + 0#64 = _; exact BitVec.add_zero _)
      (by rw [BitVec.add_assoc]; rfl) (fun x0_0 x2_0 x9_0 fpsr_0 sr_0 hB0 hR0 => ?_) hz_eq)
  refine step_rhat_branch_taken rfl (by decide) ?_
  rw [show (sp + 0x5800#64) + 0x80#64 = sp + 0x5880#64 by rw [BitVec.add_assoc]; rfl,
      show (sp + 0x4b70#64) + 0x200#64 = sp + 0x4d70#64 by rw [BitVec.add_assoc]; rfl,
      show (0#64 : BitVec 64) + 1#64 = 1#64 from rfl]
  refine Reaches.mono_pre (by sep_perm)
    (step_rhat_one_iter (inPtr := sp + 0x5880#64) (outBase := sp + 0x4d60#64) (x8Val := sp + 0x4d70#64) (idx := 1#64)
      (x0v := x0_0) (x2v := x2_0) (x9v := x9_0) (x18v := 1#64) (pst0 := subPState 1#64 3#64) (fpsr0 := fpsr_0) (sr0 := sr_0)
      (R := ptsTo (sp + 0x4b60#64) .full (poly16ToBytes (neonPolyNttBinomial16 (neonCbd2Poly16 prf0))) ∗
        ptsToUninit (sp + 0x4f60#64) 0x200 ∗ ptsTo (sp + 0x5800#64) .full prf0 ∗ ptsTo (sp + 0x5900#64) .full prf2 ∗ R)
      rb0 hsp ha1 hz_bnd hb1 hp1 (by change (sp + 0x4b60#64) + 0x200#64 = sp + 0x4d60#64; rw [BitVec.add_assoc]; rfl)
      (by rw [BitVec.add_assoc]; rfl) (fun x0_1 x2_1 x9_1 fpsr_1 sr_1 hB1 hR1 => ?_) hz_eq)
  refine step_rhat_branch_taken rfl (by decide) ?_
  rw [show (sp + 0x5880#64) + 0x80#64 = sp + 0x5900#64 by rw [BitVec.add_assoc]; rfl,
      show (sp + 0x4d70#64) + 0x200#64 = sp + 0x4f70#64 by rw [BitVec.add_assoc]; rfl,
      show (1#64 : BitVec 64) + 1#64 = 2#64 from rfl]
  refine Reaches.mono_pre (by sep_perm)
    (step_rhat_one_iter (inPtr := sp + 0x5900#64) (outBase := sp + 0x4f60#64) (x8Val := sp + 0x4f70#64) (idx := 2#64)
      (x0v := x0_1) (x2v := x2_1) (x9v := x9_1) (x18v := 2#64) (pst0 := subPState 2#64 3#64) (fpsr0 := fpsr_1) (sr0 := sr_1)
      (R := ptsTo (sp + 0x4b60#64) .full (poly16ToBytes (neonPolyNttBinomial16 (neonCbd2Poly16 prf0))) ∗
        ptsTo (sp + 0x4d60#64) .full (poly16ToBytes (neonPolyNttBinomial16 (neonCbd2Poly16 prf1))) ∗
        ptsTo (sp + 0x5800#64) .full prf0 ∗ ptsTo (sp + 0x5880#64) .full prf1 ∗ R)
      rb0 hsp ha2 hz_bnd hb2 hp2 (by change (sp + 0x4b60#64) + 0x400#64 = sp + 0x4f60#64; rw [BitVec.add_assoc]; rfl)
      (by rw [BitVec.add_assoc]; rfl) (fun x0_2 x2_2 x9_2 fpsr_2 sr_2 hB2 hR2 => ?_) hz_eq)
  rw [show (2#64 : BitVec 64) + 1#64 = 3#64 from rfl]; refine step_rhat_branch_exit rfl ?_
  exact Reaches.mono_pre (by dsimp only [cst3e0, cst3d0]; sep_perm)
    (hNext { nttABaseRegs rb0 sp ((sp + 0x5900#64) + 0x80#64) ((sp + 0x4f70#64) + 0x200#64) zBase with
        x0 := x0_2, x2 := x2_2, x9 := x9_2, x17 := 3#64, x18 := 3#64, pstate := subPState 3#64 3#64, fpsr := fpsr_2, simd := sr_2 }
      rfl rfl rfl hB0 hR0 hB1 hR1 hB2 hR2)
end LoopIrreducible
end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNtt
