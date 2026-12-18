/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import

/-!
# Phase 2 `rHat` Binomial NEON `NTT` Vector & Instruction Bridges (`Encaps1NoiseR1Base`)

Pure 32-vector butterfly stage equivalences (`vecBinomLayer7` .. `vecPolyNttBinom`), AdvSIMD
Montgomery/table-lookup bridges (`simdMontMulPre_eq`, `nttLayer4_neon_eq`, `nttLayer2_neon_eq`),
and `.rodata` `zetaAtom` slice extraction for `+0x3c2c .. +0x4bfc` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR1Base

open Arm64 (leBytes128 word32OfBytesLE word64OfBytesLE)
open AtomSep (Dfrac Entails ptsTo ptsTo_append)
open AtomSep.ObjLink (LinkPlacement roDataAtomLoaded_noRelocs)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  libcrux_ml_kem_cst16_off190Atom libcrux_ml_kem_cst16_off1a0Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  zetaAtom Encaps1LoadedCtx ctx_invRo
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  simdZip1_2d simdZip2_2d simdIns64
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (
  simdMontMulQinv_eq simdAdd8h_comm
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly16 zetasTimesMontgomeryR neonMontgomeryReduce16 neonMontgomeryMul16 neonBarrettReduce16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (
  montZetaAt zetaTableAt zetasTimesMontgomeryR_getD
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  simdBarrett8h lane16_simdBarrett8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane16 lane64 pack8x16 dup8x16 ext_lane16 lane16_dup8x16
  PolyVec128 vec128ToPoly16 vec128ToPoly16_size getD_vec128ToPoly16
  polyVec128_vec128ToPoly16 vec128ToPoly16_polyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  foldl_range_stepK butterflyStage butterflyStage_size butterflyStage_getD
  neonNttStage16 neonNttBinomialLayer7_16 neonPolyNttBinomial16
  simdMontMul8h lane16_simdMontMul8h
  nttBinomialLayer7VecPair lane16_nttBinomialLayer7VecPair
  nttLayer8hVecPair lane16_nttLayer8hVecPair
  nttLayer4VecPair lane16_nttLayer4VecPair
  nttLayer2VecPair lane16_nttLayer2VecPair
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdSshr8h simdTbl16b simdTrn1_4s simdTrn2_4s
  lane16_simdAdd8h lane16_simdSub8h lane16_simdMul8h lane16_simdSqdmulh8h lane16_simdSshr8h
)

/-! ## 1. Relocation-Free Sub-Atom Slice & `.rodata` Constant Helpers -/

@[expose] def p2NttBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x3c2c 0xfd0

theorem cst190_bytes_eq :
    libcrux_ml_kem_cst16_off190Atom.bytes =
      leBytes128 0x03020302030203020100010001000100#128 := by decide

theorem cst1a0_bytes_eq :
    libcrux_ml_kem_cst16_off1a0Atom.bytes =
      leBytes128 0x07060706030203020504050401000100#128 := by decide

private theorem ptsTo_slice_of_len {addr : BitVec 64} {dq : Dfrac} {zbs : List (BitVec 8)}
    (off len : Nat) (hbnd : off + len ≤ zbs.length) (hsz : zbs.length < 2 ^ 64) :
    ptsTo addr dq zbs ⊢ ptsTo (addr + BitVec.ofNat 64 off) dq ((zbs.drop off).take len) := by
  have h1 : zbs = zbs.take off ++ zbs.drop off := (List.take_append_drop off zbs).symm
  have h2 : zbs.drop off = (zbs.drop off).take len ++ (zbs.drop off).drop len :=
    (List.take_append_drop len (zbs.drop off)).symm
  have hl1 : (zbs.take off).length = off := by simp; omega
  have hl2 : (zbs.drop off).length = zbs.length - off := List.length_drop
  have hl3 : ((zbs.drop off).take len).length = len := by simp [hl2]; omega
  have heq : ptsTo addr dq zbs =
      (ptsTo addr dq (zbs.take off) ∗
       (ptsTo (addr + BitVec.ofNat 64 off) dq ((zbs.drop off).take len) ∗
        ptsTo ((addr + BitVec.ofNat 64 off) + BitVec.ofNat 64 ((zbs.drop off).take len).length) dq
          ((zbs.drop off).drop len))) := by
    conv => lhs; rw [h1, ptsTo_append (by simp [hl1, hl2]; omega), hl1, h2,
      ptsTo_append (by simp [hl3]; omega)]
  rw [heq]
  exact (AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_left _ _)

set_option maxRecDepth 262144 in
theorem ctx_zeta_slice (pl : LinkPlacement) (off len : Nat)
    (hbnd : off + len ≤ 256) :
    Encaps1LoadedCtx pl ⊢
      ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 off) .discarded
        ((zetaAtom.bytes.drop off).take len) := by
  have hro : Encaps1LoadedCtx pl ⊢ ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaAtom.bytes :=
    (ctx_invRo pl).trans ((AtomSep.sepConj_elim_left _ _).trans
      (roDataAtomLoaded_noRelocs rfl (by decide)))
  have hlen : zetaAtom.bytes.length = 256 := rfl
  exact hro.trans (ptsTo_slice_of_len off len (by omega) (by omega))

/-! ## 2. Pure 32-Vector Binomial `NTT` Stage Equivalences (re-exported from `FromSeedPolyBase`) -/

open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (
  vecPolyNttBinom simdAdd8h_comm
)

theorem vecPolyNttBinom_polyVec128 {p : Poly16} (hp : p.size = 256) :
    PolyVec128 (neonPolyNttBinomial16 p) = vecPolyNttBinom (PolyVec128 p) := by
  rw [← FromSeedPolyBase.vecPolyNttBinom_eq hp, polyVec128_vec128ToPoly16]

/-! ## 3. Exact Instruction-Level AdvSIMD Bridges (`tbl_zeta4/2_slice_eq`, `nttLayer4/2_neon_eq`) -/

theorem simdAdd8h_mul_left (b c a : BitVec 128) :
    simdAdd8h (simdMul8h b c) a = simdAdd8h a (simdMul8h b c) := simdAdd8h_comm _ _

theorem simdAdd8h_mont_left (b z a : BitVec 128) :
    simdAdd8h (simdMontMul8h b z) a = simdAdd8h a (simdMontMul8h b z) := simdAdd8h_comm _ _

theorem tbl_zeta4_slice_eq {b : Nat} (hb : b < 16) :
    simdTbl16b ((word32OfBytesLE ((zetaAtom.bytes.drop (64 + 4 * b)).take 4) 0).zeroExtend 128)
      0x03020302030203020100010001000100#128 =
    pack8x16 (fun i =>
      if i.val < 4 then zetaTableAt (32 + 2 * b) else zetaTableAt (32 + 2 * b + 1)) := by
  have hall : ∀ m : Fin 16,
      simdTbl16b ((word32OfBytesLE ((zetaAtom.bytes.drop (64 + 4 * m.val)).take 4) 0).zeroExtend 128)
        0x03020302030203020100010001000100#128 =
      pack8x16 (fun i =>
        if i.val < 4 then montZetaAt (32 + 2 * m.val) else montZetaAt (32 + 2 * m.val + 1)) := by
    decide
  rw [hall ⟨b, hb⟩]
  apply congrArg pack8x16; funext i
  rw [← zetasTimesMontgomeryR_getD (by omega), ← zetasTimesMontgomeryR_getD (by omega)]
  rfl

theorem tbl_zeta2_slice_eq {b : Nat} (hb : b < 16) :
    simdTbl16b ((word64OfBytesLE ((zetaAtom.bytes.drop (128 + 8 * b)).take 8) 0).zeroExtend 128)
      0x07060706030203020504050401000100#128 =
    pack8x16 (fun i =>
      if i.val / 2 = 0 then zetaTableAt (64 + 4 * b)
      else if i.val / 2 = 1 then zetaTableAt (64 + 4 * b + 2)
      else if i.val / 2 = 2 then zetaTableAt (64 + 4 * b + 1)
      else zetaTableAt (64 + 4 * b + 3)) := by
  have hall : ∀ m : Fin 16,
      simdTbl16b ((word64OfBytesLE ((zetaAtom.bytes.drop (128 + 8 * m.val)).take 8) 0).zeroExtend 128)
        0x07060706030203020504050401000100#128 =
      pack8x16 (fun i =>
        if i.val / 2 = 0 then montZetaAt (64 + 4 * m.val)
        else if i.val / 2 = 1 then montZetaAt (64 + 4 * m.val + 2)
        else if i.val / 2 = 2 then montZetaAt (64 + 4 * m.val + 1)
        else montZetaAt (64 + 4 * m.val + 3)) := by
    decide
  rw [hall ⟨b, hb⟩]
  apply congrArg pack8x16; funext i
  rw [← zetasTimesMontgomeryR_getD (by omega), ← zetasTimesMontgomeryR_getD (by omega),
      ← zetasTimesMontgomeryR_getD (by omega), ← zetasTimesMontgomeryR_getD (by omega)]
  rfl

private theorem simdIns64_1_lane64_0_eq_simdZip1_2d (x y : BitVec 128) :
    simdIns64 x 1 (lane64 y 0) = simdZip1_2d x y := by
  dsimp only [simdIns64, simdZip1_2d]
  apply congrArg LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl

theorem nttLayer4_neon_eq {b : Nat} (hb : b < 16) (vLo vHi : BitVec 128) :
    let a := simdZip1_2d vLo vHi
    let bVec := simdZip2_2d vLo vHi
    let zVec := simdTbl16b
      ((word32OfBytesLE ((zetaAtom.bytes.drop (64 + 4 * b)).take 4) 0).zeroExtend 128)
      0x03020302030203020100010001000100#128
    let t := simdSub8h (simdSshr8h (simdSqdmulh8h bVec zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h bVec (dup8x16 0xf301#16)) zVec)
        (dup8x16 0x0d01#16)) 1)
    let a' := simdAdd8h t a
    let b' := simdSub8h a t
    (simdIns64 a' 1 (lane64 b' 0), simdZip2_2d a' b') =
      nttLayer4VecPair vLo vHi (32 + 2 * b) := by
  dsimp only [nttLayer4VecPair]
  rw [tbl_zeta4_slice_eq hb, simdMontMulQinv_eq, simdAdd8h_comm,
      simdIns64_1_lane64_0_eq_simdZip1_2d]
  dsimp only [simdZip1_2d, simdZip2_2d]

theorem nttLayer2_neon_eq {b : Nat} (hb : b < 16) (vLo vHi : BitVec 128) :
    let a := simdTrn1_4s vLo vHi
    let bVec := simdTrn2_4s vLo vHi
    let zVec := simdTbl16b
      ((word64OfBytesLE ((zetaAtom.bytes.drop (128 + 8 * b)).take 8) 0).zeroExtend 128)
      0x07060706030203020504050401000100#128
    let t := simdSub8h (simdSshr8h (simdSqdmulh8h bVec zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h bVec (dup8x16 0xf301#16)) zVec)
        (dup8x16 0x0d01#16)) 1)
    let b' := simdSub8h a t
    let a' := simdAdd8h t a
    (simdTrn1_4s a' b', simdTrn2_4s a' b') =
      nttLayer2VecPair vLo vHi (64 + 4 * b) := by
  dsimp only [nttLayer2VecPair]
  rw [tbl_zeta2_slice_eq hb, simdMontMulQinv_eq, simdAdd8h_comm]

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR1Base
