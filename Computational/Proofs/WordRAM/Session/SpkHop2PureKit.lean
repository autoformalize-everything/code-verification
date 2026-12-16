/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge  -- proof-setup: allow-public-import liftExpr, liftPureOpExpr, liftCryptoOpExpr, and atomic op smart constructors appear in exported SessOK theorems
public import Computational.Proofs.WordRAM.Session.SpkHop2LiftKit  -- proof-setup: allow-public-import SpkLiftCtx, GhostSnapWFW, Sat, and aEnc appear in exported SessOK theorems
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.BlobLenLe
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Mathlib.Tactic.Linarith

/-!
# Fast Pure-Expression & `liftExpr` `SessOK` Kit (`Session/SpkHop2PureKit`)

**Not trusted.** Zero-`whnf` static discharge of fixed-I/O pure expressions (`isNoGrowFixedPureE`,
`fpcPowLe`, `ok_noGrowPow`, `ok_eval20`, `ok_trivial20`), 1-step `liftExpr` lemmas, and
`ok_spqrAssembleMsg` / `sat_ghostJoinPartsShpW_of_invs`.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicPureOp AtomicSort B BV256 Comp Env Expr IdKey PK Ty U32 U64 Var
  atomicPureOps atomicSessionOps atomicSig bits drRecvChainT drSenderChainT ghostPartsT)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCryptoOpExpr liftCtx
  liftExpr liftPureOpExpr liftTy sessPureOp zeroPqxdhPrims)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps exprWork exprWork_le_cost_on)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (e2eOps e2eSig)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessPureOpSz_le_ioW)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (withAtomicSmp)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.SpkLiftCtxExt (ok_bind ok_iteE ok_pureOpE)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (oPtEq)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW SpkLiftCtx ghostJoinPartsShpW
  noPtEqE spkPureOnlyE)

namespace Computational.Proofs.WordRAM.Session.SpkHop2PureKit

section PureKit

theorem ghostSnapWFW_mono {epMax epMax' : ℕ} (h : epMax ≤ epMax') {g : GhostState Bytes}
    (hg : GhostSnapWFW epMax g) : GhostSnapWFW epMax' g :=
  ⟨hg.1, hg.2.1.trans h, (fun ep hep => (hg.2.2.1 ep hep).trans h), hg.2.2.2.1, hg.2.2.2.2⟩

/-- O(1) GMP kernel-`rfl` natural strict inequality (`n < m` when `0 < m`). -/
@[expose] def fastNatLt (n m : ℕ) : Bool := Nat.beq (n / m) 0

private theorem fastNatLt_iff {n m : ℕ} (hm : 0 < m) : fastNatLt n m = true ↔ n < m := by
  simp only [fastNatLt, Nat.beq_eq, Nat.div_eq_zero_iff]; omega

/-- Pure `AtomicPureOp`s with bounded I/O width (`≤ 12`), positive cost, and unconditional
output `ValFitsW w` (`64 ≤ w`). -/
@[expose] def isFixedIoPureOp : AtomicPureOp → Bool
  | .u8Lit _ | .u8ToNat | .u8Eq | .u8Lt
  | .u32Lit _ | .u32ToNat | .u32Eq | .u32Lt | .u32Add | .u32Sub | .u32BeBytes
  | .pu32Lit _ | .pu32ToNat | .pu32Eq | .pu32ToU32 | .u32ToPu32
  | .u64Lit _ | .u64ToNat | .u64Eq | .u64Lt | .u64Add | .u64Sub | .u64Trunc8 | .u64LeBytes
  | .bv128Lit _ | .bv128Eq | .bv128Xor | .bv128ToBytes16
  | .bv256Lit _ | .bv256Eq | .bv256ToBytes32 | .bv256ToPbytes32
  | .bv512Lit _ | .bv512ToBytes64 | .bv512ToPbytes64
  | .idKeyEq | .pkEq => true
  | .finEq n | .finVal n => fastNatLt n 0x8000000000000001
  | .bytesLit w0 v | .pbytesLit w0 v => fastNatLt (w0 : ℕ) 0x100000000000 && fastNatLt v.length 129
  | _ => false

/-- Session-level operator predicate lifting `isFixedIoPureOp`. -/
@[expose] def isFixedPureOpSession {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Bool
  | .inl (.inl (.inl (.inl p))) => isFixedIoPureOp p
  | _ => false

private theorem fixedIoPureOp_bounds {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (p : AtomicPureOp) (hp : isFixedIoPureOp p = true)
    (x : (p.dom ℓ Pt).denote) :
    (atomicPureOps ℓ Pt).ioW p x ≤ 12 ∧ 1 ≤ p.cost ℓ ∧
      ValFitsW w (aEnc ℓ Pt) (p.cod ℓ Pt) (p.eval ℓ Pt x) ∧
      Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW p x + 1)) := by
  have hf : ∀ k, k < 2 ^ 64 → Fits w k :=
    fun k hk => lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hw64)
  have hToNat : ∀ (k : ℕ), k < 2 ^ 64 →
      1 + (bits k / 256 + 1) ≤ 12 ∧ Fits w k := fun k hk => by
    have hb : bits k ≤ 65 := (bits_mono (le_of_lt hk)).trans (by decide)
    exact ⟨by omega, hf k hk⟩
  have hBytes : ∀ (k : ℕ) (w0 : ℕ+) {bs : Bytes} {c : ℕ}, k ≤ 2 → bs.length ≤ 128 → 1 ≤ c →
      k + ((bs.length + 31) / 32 + 1) ≤ 12 ∧ 1 ≤ c ∧
        Fits w (aEnc ℓ Pt (.bytes w0) bs).length :=
    fun k w0 _ _ hk hl hc => ⟨by omega, hc, by rw [aEnc_bytes_length]; exact hf _ (by omega)⟩
  have hPbytes : ∀ (k : ℕ) (w0 : ℕ+) {bs : List UInt8} {c : ℕ}, k ≤ 2 → bs.length ≤ 128 → 1 ≤ c →
      k + ((bs.length + 31) / 32 + 1) ≤ 12 ∧ 1 ≤ c ∧
        Fits w (aEnc ℓ Pt (.pbytes w0) bs).length :=
    fun k w0 _ _ hk hl hc => ⟨by omega, hc, by rw [aEnc_pbytes_length]; exact hf _ (by omega)⟩
  have hio_and_val : (atomicPureOps ℓ Pt).ioW p x ≤ 12 ∧ 1 ≤ p.cost ℓ ∧
      ValFitsW w (aEnc ℓ Pt) (p.cod ℓ Pt) (p.eval ℓ Pt x) := by
    cases p <;> try exact Bool.noConfusion hp
    case pbytesLit w0 v =>
      have hv : v.length ≤ 128 := by
        have := (fastNatLt_iff (by decide)).mp (Bool.and_eq_true_iff.mp hp).2; omega
      have hw0 := w0.pos
      exact hPbytes 1 w0 (by decide) hv (by dsimp [AtomicPureOp.cost]; omega)
    case bytesLit w0 v =>
      have hv : v.length ≤ 128 := by
        have := (fastNatLt_iff (by decide)).mp (Bool.and_eq_true_iff.mp hp).2; omega
      have hw0 := w0.pos
      exact hBytes 1 w0 (by decide) hv (by dsimp [AtomicPureOp.cost]; omega)
    case pu32ToNat =>
      have ⟨h1, h2⟩ := hToNat x.toNat (lt_trans x.toBitVec.isLt (by decide))
      exact ⟨h1, by show 1 ≤ 32; decide, h2⟩
    case u8ToNat =>
      have ⟨h1, h2⟩ := hToNat x.toNat (lt_trans x.isLt (by decide))
      exact ⟨h1, by show 1 ≤ 8; decide, h2⟩
    case u32ToNat =>
      have ⟨h1, h2⟩ := hToNat x.toNat (lt_trans x.isLt (by decide))
      exact ⟨h1, by show 1 ≤ 32; decide, h2⟩
    case u64ToNat =>
      have ⟨h1, h2⟩ := hToNat x.toNat x.isLt
      exact ⟨h1, by show 1 ≤ 64; decide, h2⟩
    case finVal n =>
      have hn : n ≤ 2 ^ 63 := by
        have := (fastNatLt_iff (by decide)).mp hp
        have : (0x8000000000000001 : ℕ) = 2 ^ 63 + 1 := by decide
        omega
      have hb : bits x.val ≤ 64 := (bits_mono ((le_of_lt x.isLt).trans hn)).trans (by decide)
      exact ⟨by show (bits x.val / 256 + 1) + (bits x.val / 256 + 1) ≤ 12; omega,
        by show 1 ≤ 1; decide, hf x.val (by omega)⟩
    case finEq n =>
      have hn : n ≤ 2 ^ 63 := by
        have := (fastNatLt_iff (by decide)).mp hp
        have : (0x8000000000000001 : ℕ) = 2 ^ 63 + 1 := by decide
        omega
      have h1 : bits x.1.val ≤ 64 := (bits_mono ((le_of_lt x.1.isLt).trans hn)).trans (by decide)
      have h2 : bits x.2.val ≤ 64 := (bits_mono ((le_of_lt x.2.isLt).trans hn)).trans (by decide)
      exact ⟨by show (1 + (bits x.1.val / 256 + 1) + (bits x.2.val / 256 + 1)) + 1 ≤ 12; omega,
        by show 1 ≤ 2; decide, trivial⟩
    case u32BeBytes =>
      exact hBytes 1 4 (by decide)
        (by dsimp [atomicPureOps, AtomicPureOp.eval]
            rw [show (CryptoGames.HMAC.toBEBytes 4 x).length = 4 from rfl]; decide)
        (by dsimp [AtomicPureOp.cost]; decide)
    case u64LeBytes =>
      exact hBytes 1 8 (by decide) (by simp [AtomicPureOp.eval, ReductionDsl.toLEBytes])
        (by dsimp [AtomicPureOp.cost]; decide)
    case bv128ToBytes16 =>
      exact hBytes 1 16 (by decide) (by simp [AtomicPureOp.eval, ReductionDsl.toLEBytes])
        (by dsimp [AtomicPureOp.cost]; decide)
    case bv256ToPbytes32 =>
      exact hPbytes 1 32 (by decide)
        (by simp [AtomicPureOp.eval, SignalPqxdh.word256ToBytes])
        (by dsimp [AtomicPureOp.cost]; decide)
    case bv256ToBytes32 =>
      exact hBytes 1 32 (by decide)
        (by simp [AtomicPureOp.eval, CryptoGames.HMAC.keyToBytes32])
        (by dsimp [AtomicPureOp.cost]; decide)
    case bv512ToBytes64 =>
      exact hBytes 2 64 (by decide)
        (by dsimp [atomicPureOps, AtomicPureOp.eval]
            rw [CryptoVerification.LibsignalSpqrV1.coinBytes_length]; decide)
        (by dsimp [AtomicPureOp.cost]; decide)
    case bv512ToPbytes64 =>
      exact hPbytes 2 64 (by decide)
        (by simp [AtomicPureOp.eval, CryptoVerification.E2E.toU8,
              CryptoVerification.LibsignalSpqrV1.coinBytes_length])
        (by dsimp [AtomicPureOp.cost]; decide)
    all_goals
      refine ⟨by dsimp [ReductionDsl.Ops.ioW, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod,
          Ty.io, atomicSig, AtomicSort.io, ReductionDsl.U8, U32, ReductionDsl.PU32, U64,
          ReductionDsl.BV128, BV256, ReductionDsl.BV512, IdKey, PK]; decide,
        by dsimp [AtomicPureOp.cost]; decide, ?_⟩
      first
      | exact trivial
      | (show Fits w (BitCodec.encode (_ : BitVec _)).length
         rw [encode_bv_length]; exact hf _ (by decide))
  obtain ⟨hio, hcost, hval⟩ := hio_and_val
  refine ⟨hio, hcost, hval, hf _ ?_⟩
  dsimp only [opFitsK]
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) (Nat.add_le_add_right hio 1)
  omega

/-- Little-endian binary natural value so cost bounds reduce in `O(log cost)` steps by `rfl`. -/
@[expose] def bVal : List Bool → ℕ
  | [] => 0
  | false :: bs => 2 * bVal bs
  | true :: bs => 2 * bVal bs + 1

@[expose] def bSucc : List Bool → List Bool
  | [] => [true] | false :: bs => true :: bs | true :: bs => false :: bSucc bs

private theorem bVal_bSucc : ∀ bs : List Bool, bVal (bSucc bs) = bVal bs + 1
  | [] | false :: _ => rfl
  | true :: bs => by dsimp only [bSucc, bVal]; rw [bVal_bSucc bs]; omega

@[expose] def bAdd : List Bool → List Bool → List Bool
  | [], ys => ys | xs, [] => xs
  | false :: xs, false :: ys => false :: bAdd xs ys
  | false :: xs, true :: ys | true :: xs, false :: ys => true :: bAdd xs ys
  | true :: xs, true :: ys => false :: bSucc (bAdd xs ys)

private theorem bVal_bAdd : ∀ xs ys : List Bool, bVal (bAdd xs ys) = bVal xs + bVal ys
  | [], _ | false :: _, [] | true :: _, [] => by simp [bAdd, bVal]
  | false :: xs, false :: ys | false :: xs, true :: ys | true :: xs, false :: ys => by
    dsimp only [bAdd, bVal]; rw [bVal_bAdd xs ys]; omega
  | true :: xs, true :: ys => by dsimp only [bAdd, bVal]; rw [bVal_bSucc, bVal_bAdd xs ys]; omega

@[expose] def bMul : List Bool → List Bool → List Bool
  | [], _ => []
  | false :: xs, ys => false :: bMul xs ys
  | true :: xs, ys => bAdd ys (false :: bMul xs ys)

private theorem bVal_bMul : ∀ xs ys : List Bool, bVal (bMul xs ys) = bVal xs * bVal ys
  | [], _ => by simp [bMul, bVal]
  | false :: xs, ys => by dsimp only [bMul, bVal]; rw [bVal_bMul xs ys]; ring
  | true :: xs, ys => by dsimp only [bMul, bVal]; rw [bVal_bAdd, bVal, bVal_bMul xs ys]; ring

@[expose] def bAllFalse : List Bool → Bool
  | [] => true | false :: xs => bAllFalse xs | true :: _ => false

private theorem bAllFalse_iff : ∀ xs : List Bool, bAllFalse xs = true ↔ bVal xs = 0
  | [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | false :: xs => by dsimp only [bAllFalse, bVal]; rw [bAllFalse_iff xs]; omega
  | true :: _ => ⟨fun h => Bool.noConfusion h, fun h => by dsimp only [bVal] at h; omega⟩

@[expose] def bLtPow2 : ℕ → List Bool → Bool
  | 0, xs => bAllFalse xs | _ + 1, [] => true | m + 1, _ :: xs => bLtPow2 m xs

private theorem bLtPow2_imp : ∀ (m : ℕ) (xs : List Bool), bLtPow2 m xs = true → bVal xs < 2 ^ m
  | 0, xs, h => by have := (bAllFalse_iff xs).mp h; omega
  | m + 1, [], _ => Nat.two_pow_pos (m + 1)
  | m + 1, false :: xs, h | m + 1, true :: xs, h => by
    have := bLtPow2_imp m xs h; dsimp only [bVal]; rw [Nat.pow_succ]; omega

@[expose] def bLePow2 : ℕ → List Bool → Bool
  | 0, [] => true | 0, _ :: xs => bAllFalse xs
  | _ + 1, [] => true | m + 1, false :: xs => bLePow2 m xs | m + 1, true :: xs => bLtPow2 m xs

private theorem bLePow2_imp : ∀ (m : ℕ) (xs : List Bool), bLePow2 m xs = true → bVal xs ≤ 2 ^ m
  | 0, [], _ => by decide
  | 0, false :: xs, h | 0, true :: xs, h => by have := (bAllFalse_iff xs).mp h; dsimp only [bVal]; omega
  | m + 1, [], _ => Nat.zero_le _
  | m + 1, false :: xs, h => by have := bLePow2_imp m xs h; dsimp only [bVal]; rw [Nat.pow_succ]; omega
  | m + 1, true :: xs, h => by have := bLtPow2_imp m xs h; dsimp only [bVal]; rw [Nat.pow_succ]; omega

@[expose] def bOfNatFuel : ℕ → ℕ → List Bool
  | 0, _ => []
  | fuel + 1, n => if Nat.beq n 0 then [] else Nat.beq (n % 2) 1 :: bOfNatFuel fuel (n / 2)

private theorem bVal_bOfNatFuel : ∀ (fuel n : ℕ), n < 2 ^ fuel → bVal (bOfNatFuel fuel n) = n
  | 0, n, hn => by have h0 : n = 0 := Nat.lt_one_iff.mp hn; subst h0; rfl
  | fuel + 1, n, hn => by
    dsimp only [bOfNatFuel]; cases hb : Nat.beq n 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ih := bVal_bOfNatFuel fuel (n / 2) (by rw [Nat.pow_succ] at hn; omega)
      cases hm : Nat.beq (n % 2) 1
      · have : n % 2 ≠ 1 := fun he => Bool.noConfusion (hm.symm.trans (Nat.beq_eq.mpr he))
        dsimp only [bVal]; rw [ih]; omega
      · have := Nat.beq_eq.mp hm; dsimp only [bVal]; rw [ih]; omega
    · have := Nat.beq_eq.mp hb; subst this; rfl

@[expose] def bBitsFuel : ℕ → ℕ → List Bool
  | 0, _ => [true]
  | fuel + 1, n => if Nat.beq (n / 2) 0 then [true] else bSucc (bBitsFuel fuel (n / 2))

private theorem bits_le_bBitsFuel : ∀ (fuel n : ℕ), n < 2 ^ (fuel + 1) → bits n ≤ bVal (bBitsFuel fuel n)
  | 0, n, hn => by
    have : 2 ^ 1 = 2 := rfl
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp [bits, bBitsFuel, bVal]
  | fuel + 1, n, hn => by
    dsimp only [bBitsFuel]; cases hb : Nat.beq (n / 2) 0
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [bVal_bSucc]
      have hne : n / 2 ≠ 0 := fun he => Bool.noConfusion (hb.symm.trans (Nat.beq_eq.mpr he))
      have ih := bits_le_bBitsFuel fuel (n / 2) (by rw [Nat.pow_succ] at hn; omega)
      have hlog : bits n = bits (n / 2) + 1 := by
        simp only [bits]; rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by omega)]
      omega
    · simp only [↓reduceIte, bVal]
      have : n / 2 = 0 := Nat.beq_eq.mp hb
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp [bits]

private theorem fixedIoPureOp_cost0_lt (p : AtomicPureOp) (hp : isFixedIoPureOp p = true) :
    p.cost 0 < 2 ^ 64 := by
  cases p <;> try exact Bool.noConfusion hp
  case pbytesLit w0 v | bytesLit w0 v =>
    obtain ⟨hw0, hv0⟩ := Bool.and_eq_true_iff.mp hp
    have hw := (fastNatLt_iff (by decide)).mp hw0; have hv := (fastNatLt_iff (by decide)).mp hv0
    have : (0x100000000000 : ℕ) = 2 ^ 44 := by decide
    show (w0 : ℕ) + v.length < 2 ^ 64; omega
  all_goals (dsimp only [AtomicPureOp.cost]; decide)

section AtomicExprKit

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

private theorem exprWork_le_cost_fixedPure {w : ℕ} [BitCodec Pt] [SampleableType Pt]
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {t : Ty ASig} (e : Expr AOps Γ t)
    (he : ExprOps (fun o => isFixedPureOpSession o = true) e) :
    noPtEqE e = true ∧ spkPureOnlyE e = true ∧
      ∀ ρ : Env Γ, exprWork ctx.W.f e ρ ≤ 32768 * e.cost := by
  have hflags : ∀ {Γ' : List (Ty ASig)} {t' : Ty ASig} (a : Expr AOps Γ' t'),
      ExprOps (fun o => isFixedPureOpSession o = true) a →
      noPtEqE a = true ∧ spkPureOnlyE a = true := by
    intro Γ' t' a ha; induction a with
    | var _ | unit | bool _ | nat _ | none | nil => exact ⟨rfl, rfl⟩
    | op o _ ih =>
      rcases o with (((p | (_ | _)) | _) | (_ | _)) | _ <;> try exact Bool.noConfusion ha.1
      exact ih ha.2
    | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
    | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih ha
    | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
    | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
    | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb
    | letE _ _ iha ihb =>
      obtain ⟨na, pa⟩ := iha ha.1; obtain ⟨nb, pb⟩ := ihb ha.2
      simp only [noPtEqE, spkPureOnlyE, na, nb, pa, pb]; exact ⟨rfl, rfl⟩
    | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
    | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      obtain ⟨na, pa⟩ := iha ha.1; obtain ⟨nb, pb⟩ := ihb ha.2.1; obtain ⟨nc, pc⟩ := ihc ha.2.2
      simp only [noPtEqE, spkPureOnlyE, na, nb, nc, pa, pb, pc]; exact ⟨rfl, rfl⟩
  obtain ⟨hno, hpure⟩ := hflags e he
  refine ⟨hno, hpure, fun ρ => exprWork_le_cost_on (cOp := 32768) (fun o ho x => ?_) e he ρ⟩
  rcases o with (((p | (_ | _)) | _) | (_ | _)) | _ <;> try exact Bool.noConfusion ho
  have hne : (Sum.inl (Sum.inl (Sum.inl (Sum.inl p))) : (AOps).Op) ≠ oPtEq := by rintro ⟨⟩
  have h1 := ctx.wf_le_nonPtEq (.inl (.inl (.inl (.inl p)))) hne x
  have h2 := sessPureOpSz_le_ioW (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) ctx.hw64 (.inl (.inl (.inl (.inl p)))) x
  obtain ⟨hio, hcost, -, -⟩ := fixedIoPureOp_bounds (ℓ := ℓ) (Pt := Pt) ctx.hw64 ctx.hw192 p ho x
  change ctx.W.f (.inl (.inl (.inl (.inl p)))) x ≤ _ at h1
  have hc_eq : (AOps).cost (.inl (.inl (.inl (.inl p)))) = p.cost ℓ := rfl
  have hio_eq : (AOps).ioW (.inl (.inl (.inl (.inl p)))) x = (atomicPureOps ℓ Pt).ioW p x := rfl
  rw [hc_eq] at h1 ⊢; rw [hio_eq] at h2; nlinarith

/-- Syntactic check for pure expressions with only `isFixedPureOpSession` ops, all constants
`< 2 ^ 64`, and no `.add`/`.mulK`/`.cons` nodes (`@Expr.rec` for `O(size)` `whnf`). -/
@[expose] noncomputable def isNoGrowFixedPureE {Γ : List (Ty ASig)} {t : Ty ASig}
    (e : Expr AOps Γ t) : Bool :=
  @Expr.rec ASig AOps (fun _ _ _ => Bool)
    (fun _ => true) true (fun _ => true) (fun n => fastNatLt n 0x10000000000000000)
    (fun _ _ _ _ => false) (fun _ _ ha hb => ha && hb) (fun _ _ _ => false)
    (fun k _ ha => fastNatLt k 0x10000000000000000 && ha)
    (fun k _ ha => fastNatLt k 0x10000000000000000 && ha)
    (fun _ _ ha hb => ha && hb) (fun _ _ ha hb => ha && hb) (fun _ ha => ha)
    (fun _ _ ha hb => ha && hb) (fun _ _ _ hc ha hb => hc && ha && hb)
    (fun _ _ ha hb => ha && hb) (fun _ ha => ha) (fun _ ha => ha) (fun _ ha => ha)
    (fun _ ha => ha) true (fun _ ha => ha) (fun _ _ _ hc ha hb => hc && ha && hb)
    (fun _ _ _ hc ha hb => hc && ha && hb) (fun _ _ ha hb => ha && hb)
    (fun o _ ha => isFixedPureOpSession o && ha) true (fun _ _ _ _ => false)
    (fun _ ha => ha) (fun _ _ ha hb => ha && hb)
    (fun K _ _ ha hb => fastNatLt K 0x10000000000000000 && ha && hb)
    (fun K _ _ hl hp => fastNatLt K 0x10000000000000000 && hl && hp)
    (fun K _ _ hl hp => fastNatLt K 0x10000000000000000 && hl && hp)
    (fun K _ _ hl hp => fastNatLt K 0x10000000000000000 && hl && hp)
    (fun K _ _ _ hl hz hf => fastNatLt K 0x10000000000000000 && hl && hz && hf)
    (fun _ ha => ha) (fun _ _ hm hi => hm && hi) (fun _ _ _ hm hi ha => hm && hi && ha) Γ t e

private theorem isNoGrowFixedPureE_imp {w : ℕ} [BitCodec Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    ∀ {Γ : List (Ty ASig)} {t : Ty ASig} (e : Expr AOps Γ t), isNoGrowFixedPureE e = true →
      ExprOps (fun o => isFixedPureOpSession o = true) e ∧
        ∀ ρ : Env Γ, exprFitsW w (aEnc ℓ Pt) e ρ := by
  have hf64 : ∀ k, fastNatLt k 0x10000000000000000 = true → Fits w k := fun k hk => by
    have hlt := (fastNatLt_iff (by decide)).mp hk
    have hpow : (0x10000000000000000 : ℕ) = 2 ^ 64 := by decide
    exact lt_of_lt_of_le (hpow ▸ hlt) (Nat.pow_le_pow_right (by decide) hw64)
  intro Γ t e he; induction e with
  | var _ | unit | bool _ | none | nil => exact ⟨trivial, fun _ => trivial⟩
  | nat n => exact ⟨trivial, fun _ => hf64 n he⟩
  | add _ _ | mulK _ _ | cons _ _ => exact Bool.noConfusion he
  | divK k _ iha | modK k _ iha =>
    obtain ⟨hk, ha⟩ := Bool.and_eq_true_iff.mp he; obtain ⟨hoa, hfa⟩ := iha ha
    exact ⟨hoa, fun ρ => ⟨hf64 k hk, hfa ρ⟩⟩
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    exact ih he
  | op o a iha =>
    obtain ⟨ho, ha⟩ := Bool.and_eq_true_iff.mp he; obtain ⟨hoa, hfa⟩ := iha ha
    refine ⟨⟨ho, hoa⟩, fun ρ => ⟨hfa ρ, ?_⟩⟩
    rcases o with (((p | (_ | _)) | _) | (_ | _)) | _ <;> try exact Bool.noConfusion ho
    obtain ⟨_, _, hval, hio⟩ := fixedIoPureOp_bounds (ℓ := ℓ) (Pt := Pt) hw64 hw192 p ho (a.eval ρ)
    exact ⟨hval, hio⟩
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb | pair _ _ iha ihb
  | take _ _ iha ihb | tget _ _ iha ihb =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp he
    exact ⟨⟨(iha ha).1, (ihb hb).1⟩, fun ρ => ⟨(iha ha).2 ρ, (ihb hb).2 ρ⟩⟩
  | letE a _ iha ihb =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp he
    exact ⟨⟨(iha ha).1, (ihb hb).1⟩, fun ρ => ⟨(iha ha).2 ρ, (ihb hb).2 (.cons (a.eval ρ) ρ)⟩⟩
  | appendL K _ _ iha ihb =>
    simp only [isNoGrowFixedPureE, Bool.and_eq_true] at he
    exact ⟨⟨(iha he.1.2).1, (ihb he.2).1⟩, fun ρ => ⟨hf64 K he.1.1, (iha he.1.2).2 ρ, (ihb he.2).2 ρ⟩⟩
  | findB K _ _ ihl ihp | anyB K _ _ ihl ihp | mapB K _ _ ihl ihp =>
    simp only [isNoGrowFixedPureE, Bool.and_eq_true] at he
    exact ⟨⟨(ihl he.1.2).1, (ihp he.2).1⟩,
      fun ρ => ⟨hf64 K he.1.1, (ihl he.1.2).2 ρ, fun x _ => (ihp he.2).2 (.cons x ρ)⟩⟩
  | ite c _ _ ihc iha ihb =>
    simp only [isNoGrowFixedPureE, Bool.and_eq_true] at he
    exact ⟨⟨(ihc he.1.1).1, (iha he.1.2).1, (ihb he.2).1⟩,
      fun ρ => ⟨(ihc he.1.1).2 ρ, by cases c.eval ρ; exact (ihb he.2).2 ρ; exact (iha he.1.2).2 ρ⟩⟩
  | caseOpt a _ _ iha ihb ihc =>
    simp only [isNoGrowFixedPureE, Bool.and_eq_true] at he
    refine ⟨⟨(iha he.1.1).1, (ihb he.1.2).1, (ihc he.2).1⟩, fun ρ => ⟨(iha he.1.1).2 ρ, ?_⟩⟩
    cases a.eval ρ with | none => exact (ihb he.1.2).2 ρ | some x => exact (ihc he.2).2 (.cons x ρ)
  | caseSum a _ _ iha ihb ihc =>
    simp only [isNoGrowFixedPureE, Bool.and_eq_true] at he
    refine ⟨⟨(iha he.1.1).1, (ihb he.1.2).1, (ihc he.2).1⟩, fun ρ => ⟨(iha he.1.1).2 ρ, ?_⟩⟩
    cases a.eval ρ with
    | inl x => exact (ihb he.1.2).2 (.cons x ρ) | inr y => exact (ihc he.2).2 (.cons y ρ)
  | tset _ _ _ iha ihb ihc =>
    simp only [isNoGrowFixedPureE, Bool.and_eq_true] at he
    exact ⟨⟨(iha he.1.1).1, (ihb he.1.2).1, (ihc he.2).1⟩,
      fun ρ => ⟨(iha he.1.1).2 ρ, (ihb he.1.2).2 ρ, (ihc he.2).2 ρ⟩⟩
  | foldrB K _ _ _ ihl ihz ihf =>
    simp only [isNoGrowFixedPureE, Bool.and_eq_true] at he
    exact ⟨⟨(ihl he.1.1.2).1, (ihz he.1.2).1, (ihf he.2).1⟩,
      fun ρ => ⟨hf64 K he.1.1.1, (ihl he.1.1.2).2 ρ, (ihz he.1.2).2 ρ, fun _ _ _ => (ihf he.2).2 _⟩⟩

@[expose] def fpcOpBin : (AOps).Op → List Bool
  | .inl (.inl (.inl (.inl p))) => bOfNatFuel 64 (p.cost 0)
  | _ => []

@[expose] noncomputable def fpcConstsOk {Γ : List (Ty ASig)} {t : Ty ASig}
    (e : Expr AOps Γ t) : Bool :=
  @Expr.rec ASig AOps (fun _ _ _ => Bool)
    (fun _ => true) true (fun _ => true) (fun n => fastNatLt n 0x10000000000000000)
    (fun _ _ ha hb => ha && hb) (fun _ _ ha hb => ha && hb)
    (fun k _ ha => fastNatLt k 0x10000000000000000 && ha)
    (fun k _ ha => fastNatLt k 0x10000000000000000 && ha)
    (fun k _ ha => fastNatLt k 0x10000000000000000 && ha)
    (fun _ _ ha hb => ha && hb) (fun _ _ ha hb => ha && hb) (fun _ ha => ha)
    (fun _ _ ha hb => ha && hb) (fun _ _ _ hc ha hb => hc && ha && hb)
    (fun _ _ ha hb => ha && hb) (fun _ ha => ha) (fun _ ha => ha) (fun _ ha => ha)
    (fun _ ha => ha) true (fun _ ha => ha) (fun _ _ _ hc ha hb => hc && ha && hb)
    (fun _ _ _ hc ha hb => hc && ha && hb) (fun _ _ ha hb => ha && hb)
    (fun _ _ ha => ha) true (fun _ _ ha hb => ha && hb) (fun _ ha => ha)
    (fun _ _ ha hb => ha && hb)
    (fun K _ _ ha hb => fastNatLt K 0x10000000000000000 && ha && hb)
    (fun K _ _ hl hp => fastNatLt K 0x10000000000000000 && hl && hp)
    (fun K _ _ hl hp => fastNatLt K 0x10000000000000000 && hl && hp)
    (fun K _ _ hl hp => fastNatLt K 0x10000000000000000 && hl && hp)
    (fun K _ _ _ hl hz hf => fastNatLt K 0x10000000000000000 && hl && hz && hf)
    (fun _ ha => ha) (fun _ _ hm hi => hm && hi) (fun _ _ _ hm hi ha => hm && hi && ha) Γ t e

/-- Little-endian binary step-cost upper bound via `@Expr.rec`. -/
@[expose] noncomputable def fpcBin {Γ : List (Ty ASig)} {t : Ty ASig}
    (e : Expr AOps Γ t) : List Bool :=
  @Expr.rec ASig AOps (fun _ _ _ => List Bool)
    (fun _ => [true]) [true] (fun _ => [true]) (fun n => bBitsFuel 63 n)
    (fun _ _ ha hb => bSucc (bAdd ha hb)) (fun _ _ ha hb => bSucc (bAdd ha hb))
    (fun k _ ha => bAdd ha (bBitsFuel 63 k)) (fun k _ ha => bAdd ha (bBitsFuel 63 k))
    (fun k _ ha => bAdd ha (bBitsFuel 63 k))
    (fun _ _ ha hb => bSucc (bAdd ha hb)) (fun _ _ ha hb => bSucc (bAdd ha hb))
    (fun _ ha => bSucc ha) (fun _ _ ha hb => bSucc (bAdd ha hb))
    (fun _ _ _ hc ha hb => bSucc (bAdd hc (bAdd ha hb))) (fun _ _ ha hb => bSucc (bAdd ha hb))
    (fun _ ha => bSucc ha) (fun _ ha => bSucc ha) (fun _ ha => bSucc ha) (fun _ ha => bSucc ha)
    [true] (fun _ ha => bSucc ha)
    (fun _ _ _ hc ha hb => bSucc (bAdd hc (bAdd ha hb)))
    (fun _ _ _ hc ha hb => bSucc (bAdd hc (bAdd ha hb)))
    (fun _ _ ha hb => bSucc (bAdd ha hb)) (fun o _ ha => bAdd ha (fpcOpBin o))
    [true] (fun _ _ ha hb => bSucc (bAdd ha hb)) (fun _ ha => bSucc ha)
    (fun _ _ ha hb => bSucc (bAdd ha hb))
    (fun K _ _ ha hb => bSucc (bAdd (bAdd ha hb) (bOfNatFuel 64 K)))
    (fun K _ _ hl hp => bSucc (bAdd hl (bMul (bOfNatFuel 64 K) (bSucc hp))))
    (fun K _ _ hl hp => bSucc (bAdd hl (bMul (bOfNatFuel 64 K) (bSucc hp))))
    (fun K _ _ hl hp => bSucc (bAdd hl (bMul (bOfNatFuel 64 K) (bSucc hp))))
    (fun K _ _ _ hl hz hf => bSucc (bAdd (bAdd hl hz) (bMul (bOfNatFuel 64 K) (bSucc hf))))
    (fun _ ha => bSucc ha)
    (fun _ _ hm hi => bAdd (bAdd hm hi) [false, false, false, false, false, false, true])
    (fun _ _ _ hm hi ha =>
      bAdd (bAdd (bAdd hm hi) ha) [false, false, false, false, false, false, false, true]) Γ t e

private theorem exprCost_le_fpcBin :
    ∀ {Γ : List (Ty ASig)} {t : Ty ASig} (e : Expr AOps Γ t),
      ExprOps (fun o => isFixedPureOpSession o = true) e → fpcConstsOk e = true →
      e.cost ≤ bVal (fpcBin e) := by
  have hlt64 : ∀ k, fastNatLt k 0x10000000000000000 = true → k < 2 ^ 64 := fun k hk => by
    have hlt := (fastNatLt_iff (by decide)).mp hk
    have hpow : (0x10000000000000000 : ℕ) = 2 ^ 64 := by decide
    exact hpow ▸ hlt
  intro Γ t e he hc; induction e with
  | var _ | unit | bool _ | none | nil => exact le_rfl
  | nat n => exact bits_le_bBitsFuel 63 n (hlt64 n hc)
  | op o a iha =>
    rcases o with (((p | (_ | _)) | _) | (_ | _)) | _ <;> try exact Bool.noConfusion he.1
    have hp0 : p.cost ℓ = p.cost 0 := by
      have hp : isFixedIoPureOp p = true := he.1; cases p <;> first | exact Bool.noConfusion hp | rfl
    have hcost : (AOps).cost (.inl (.inl (.inl (.inl p)))) = p.cost ℓ := rfl
    dsimp only [Expr.cost]; change _ ≤ bVal (bAdd (fpcBin a) (bOfNatFuel 64 (p.cost 0)))
    rw [bVal_bAdd, bVal_bOfNatFuel 64 (p.cost 0) (fixedIoPureOp_cost0_lt p he.1), hcost, hp0]
    exact Nat.add_le_add_right (iha he.2 hc) _
  | mulK k a iha | divK k a iha | modK k a iha =>
    obtain ⟨hk, ha⟩ := Bool.and_eq_true_iff.mp hc
    dsimp only [Expr.cost]; change _ ≤ bVal (bAdd (fpcBin a) (bBitsFuel 63 k))
    rw [bVal_bAdd]; exact Nat.add_le_add (iha he ha) (bits_le_bBitsFuel 63 k (hlt64 k hk))
  | not a ih | fst a ih | snd a ih | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
    dsimp only [Expr.cost]; change _ ≤ bVal (bSucc (fpcBin a)); rw [bVal_bSucc]
    exact Nat.add_le_add_right (ih he hc) 1
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | letE a b iha ihb | cons a b iha ihb | take a b iha ihb =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hc
    dsimp only [Expr.cost]; change _ ≤ bVal (bSucc (bAdd (fpcBin a) (fpcBin b)))
    rw [bVal_bSucc, bVal_bAdd]; have := iha he.1 ha; have := ihb he.2 hb; omega
  | tget a b iha ihb =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hc
    dsimp only [Expr.cost]
    change _ ≤ bVal (bAdd (bAdd (fpcBin a) (fpcBin b)) [false, false, false, false, false, false, true])
    rw [bVal_bAdd, bVal_bAdd, show bVal [false, false, false, false, false, false, true] = 64 from rfl]
    have := iha he.1 ha; have := ihb he.2 hb; omega
  | appendL K a b iha ihb =>
    simp only [fpcConstsOk, Bool.and_eq_true] at hc
    dsimp only [Expr.cost]; change _ ≤ bVal (bSucc (bAdd (bAdd (fpcBin a) (fpcBin b)) (bOfNatFuel 64 K)))
    rw [bVal_bSucc, bVal_bAdd, bVal_bAdd, bVal_bOfNatFuel 64 K (hlt64 K hc.1.1)]
    have := iha he.1 hc.1.2; have := ihb he.2 hc.2; omega
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
    simp only [fpcConstsOk, Bool.and_eq_true] at hc
    dsimp only [Expr.cost]
    change _ ≤ bVal (bSucc (bAdd (fpcBin l) (bMul (bOfNatFuel 64 K) (bSucc (fpcBin p)))))
    rw [bVal_bSucc, bVal_bAdd, bVal_bMul, bVal_bOfNatFuel 64 K (hlt64 K hc.1.1), bVal_bSucc]
    have := ihl he.1 hc.1.2
    have := Nat.mul_le_mul_left K (Nat.add_le_add_right (ihp he.2 hc.2) 1); omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb =>
    simp only [fpcConstsOk, Bool.and_eq_true] at hc
    dsimp only [Expr.cost]; change _ ≤ bVal (bSucc (bAdd (fpcBin c) (bAdd (fpcBin a) (fpcBin b))))
    rw [bVal_bSucc, bVal_bAdd, bVal_bAdd]
    have := ihc he.1 hc.1.1; have := iha he.2.1 hc.1.2; have := ihb he.2.2 hc.2; omega
  | tset m i a ihm ihi iha =>
    simp only [fpcConstsOk, Bool.and_eq_true] at hc
    dsimp only [Expr.cost]
    change _ ≤ bVal (bAdd (bAdd (bAdd (fpcBin m) (fpcBin i)) (fpcBin a))
      [false, false, false, false, false, false, false, true])
    rw [bVal_bAdd, bVal_bAdd, bVal_bAdd,
      show bVal [false, false, false, false, false, false, false, true] = 128 from rfl]
    have := ihm he.1 hc.1.1; have := ihi he.2.1 hc.1.2; have := iha he.2.2 hc.2; omega
  | foldrB K l z f ihl ihz ihf =>
    simp only [fpcConstsOk, Bool.and_eq_true] at hc
    dsimp only [Expr.cost]
    change _ ≤ bVal (bSucc (bAdd (bAdd (fpcBin l) (fpcBin z)) (bMul (bOfNatFuel 64 K) (bSucc (fpcBin f)))))
    rw [bVal_bSucc, bVal_bAdd, bVal_bAdd, bVal_bMul, bVal_bOfNatFuel 64 K (hlt64 K hc.1.1.1), bVal_bSucc]
    have := ihl he.1 hc.1.1.2; have := ihz he.2.1 hc.1.2
    have := Nat.mul_le_mul_left K (Nat.add_le_add_right (ihf he.2.2 hc.2) 1); omega

/-- O(log cost) kernel-`rfl` check certifying `32768 * e.cost ≤ 2 ^ k` (`15 ≤ k`). -/
@[expose] noncomputable def fpcPowLe {Γ : List (Ty ASig)} {t : Ty ASig}
    (k : ℕ) (e : Expr AOps Γ t) : Bool :=
  decide (15 ≤ k) && fpcConstsOk e && bLePow2 (k - 15) (fpcBin e)

private theorem fpcPowLe_imp {Γ : List (Ty ASig)} {t : Ty ASig} {k : ℕ} (e : Expr AOps Γ t)
    (he : ExprOps (fun o => isFixedPureOpSession o = true) e) (hB : fpcPowLe k e = true) :
    32768 * e.cost ≤ 2 ^ k := by
  simp only [fpcPowLe, Bool.and_eq_true, decide_eq_true_eq] at hB
  have h1 := (exprCost_le_fpcBin e he hB.1.2).trans (bLePow2_imp (k - 15) (fpcBin e) hB.2)
  calc 32768 * e.cost ≤ 2 ^ 15 * 2 ^ (k - 15) := Nat.mul_le_mul_left _ h1
    _ = 2 ^ k := by rw [← Nat.pow_add, show 15 + (k - 15) = k by omega]

theorem ok_fixedPureE {w : ℕ} [BitCodec Pt] [SampleableType Pt]
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {t : Ty ASig} {P : Env Γ → Prop} (e : Expr AOps Γ t)
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (he : ExprOps (fun o => isFixedPureOpSession o = true) e)
    (hfit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e ρ)
    (hQ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) (hB : 32768 * e.cost ≤ B) :
    ctx.OK P (.ret e) Q B := by
  obtain ⟨hno, hpure, hwork⟩ := exprWork_le_cost_fixedPure ctx e he
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReE e) Q B
  rw [ctx.liftReE_of_qFree e (ctx.qFree_of_pure e hno hpure)]
  exact SessOK.ret ctx.A ctx.W hfit hQ (fun ρ _ _ => (hwork ρ).trans hB)

theorem ok_noGrowFixedPureE {w : ℕ} [BitCodec Pt] [SampleableType Pt]
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {t : Ty ASig} {P : Env Γ → Prop} (e : Expr AOps Γ t)
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (he : isNoGrowFixedPureE e = true)
    (hQ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) (hB : 32768 * e.cost ≤ B) :
    ctx.OK P (.ret e) Q B := by
  obtain ⟨hop, hfit⟩ := isNoGrowFixedPureE_imp ctx.hw64 ctx.hw192 e he
  exact ok_fixedPureE ctx e hop (fun ρ _ _ => hfit ρ) hQ hB

theorem ok_noGrowPow {w : ℕ} [BitCodec Pt] [SampleableType Pt]
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam) (k : ℕ)
    {Γ : List (Ty ASig)} {t : Ty ASig} {P : Env Γ → Prop} (e : Expr AOps Γ t)
    {Q : Env Γ → t.denote → Prop} (he : isNoGrowFixedPureE e = true)
    (hQ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) (hB : fpcPowLe k e = true) :
    ctx.OK P (.ret e) Q (2 ^ k) := by
  obtain ⟨hop, hfit⟩ := isNoGrowFixedPureE_imp ctx.hw64 ctx.hw192 e he
  exact ok_fixedPureE ctx e hop (fun ρ _ _ => hfit ρ) hQ (fpcPowLe_imp e hop hB)

theorem ok_eval20 {w : ℕ} [BitCodec Pt] [SampleableType Pt]
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {t : Ty ASig} {P : Env Γ → Prop} (e : Expr AOps Γ t)
    (he : isNoGrowFixedPureE e = true) (hB : fpcPowLe 20 e = true) :
    ctx.OK P (.ret e) (fun ρ y => y = e.eval ρ) (2 ^ 20) :=
  ok_noGrowPow ctx 20 e he (fun _ _ _ => rfl) hB

theorem ok_trivial20 {w : ℕ} [BitCodec Pt] [SampleableType Pt]
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {t : Ty ASig} {P : Env Γ → Prop} (e : Expr AOps Γ t)
    (he : isNoGrowFixedPureE e = true) (hB : fpcPowLe 20 e = true) :
    ctx.OK P (.ret e) (fun _ _ => True) (2 ^ 20) :=
  ok_noGrowPow ctx 20 e he (fun _ _ _ => trivial) hB

theorem ok_bind_sub {w : ℕ} [BitCodec Pt] [SampleableType Pt]
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {a b : Ty ASig} {P : Env Γ → Prop}
    {c : Comp AOps (withAtomicSmp ctx.I₀) Γ a} {k : Comp AOps (withAtomicSmp ctx.I₀) (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → b.denote → Prop} {Ba B : ℕ}
    (hBa : Ba ≤ B) (hc : ctx.OK P c Qa Ba)
    (hk : ctx.OK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k
      (fun ρ' y => Q (envTl ρ') y) (B - Ba)) :
    ctx.OK P (.bind c k) Q B :=
  (ok_bind ctx hc hk).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem ok_iteE_plain {w : ℕ} [BitCodec Pt] [SampleableType Pt]
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {t : Ty ASig} {P : Env Γ → Prop}
    (ec : Expr AOps Γ .bool) (ea eb : Expr AOps Γ t)
    {Q : Env Γ → t.denote → Prop} {Bc Bbody : ℕ}
    (hc : ctx.OK P (.ret ec) (fun _ _ => True) Bc)
    (ha : ctx.OK P (.ret ea) Q Bbody) (hb : ctx.OK P (.ret eb) Q Bbody) :
    ctx.OK P (.ret (.ite ec ea eb)) Q (Bc + Bbody) :=
  ok_iteE ctx ec ea eb hc
    (ha.conseq (fun _ h => h) (fun _ _ _ h _ => h) le_rfl)
    (hb.conseq (fun _ h => h) (fun _ _ _ h _ => h) le_rfl)

/-! ### 1-Step `liftExpr` Combinators & `ok_spqrAssembleMsg` -/

local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

theorem liftExpr_letE {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    (e : Expr EOps Γ a) (body : Expr EOps (a :: Γ) b) :
    LE (.letE e body) = .letE (LE e) (LE body) := by simp only [liftExpr]

theorem liftExpr_pair {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    (ea : Expr EOps Γ a) (eb : Expr EOps Γ b) :
    LE (.pair ea eb) = .pair (LE ea) (LE eb) := by simp only [liftExpr]

private theorem liftExpr_some {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (e : Expr EOps Γ t) :
    LE (.some e) = .some (LE e) := by simp only [liftExpr]

theorem liftExpr_none {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} :
    LE (.none : Expr _ Γ (.opt t)) = .none := by simp only [liftExpr]

theorem liftExpr_ite {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Expr EOps Γ .bool) (a b : Expr EOps Γ t) :
    LE (.ite c a b) = .ite (LE c) (LE a) (LE b) := by simp only [liftExpr]

theorem liftExpr_caseOpt {Γ : List (Ty (e2eSig ℓ))} {a t : Ty (e2eSig ℓ)}
    (e : Expr EOps Γ (.opt a)) (n : Expr EOps Γ t) (s : Expr EOps (a :: Γ) t) :
    LE (.caseOpt e n s) = .caseOpt (LE e) (LE n) (LE s) := by simp only [liftExpr]

theorem liftExpr_e2ePureOp {Γ : List (Ty (e2eSig ℓ))}
    (o : Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp)
    (a : Expr EOps Γ (o.dom ℓ)) : LE (e2ePureOp o a) = liftPureOpExpr o (LE a) := rfl

theorem liftExpr_e2eCryptoOp {Γ : List (Ty (e2eSig ℓ))}
    (c : Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2ECryptoOp)
    (a : Expr EOps Γ (c.dom ℓ)) : LE (e2eCryptoOp c a) = liftCryptoOpExpr c (LE a) := rfl

theorem ok_letE_lift {w : ℕ} [BitCodec Pt] [SampleableType Pt]
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (e2eSig ℓ))} {a u : Ty (e2eSig ℓ)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr EOps Γ a) (body : Expr EOps (a :: Γ) u)
    {Qe : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) a).denote → Prop}
    {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) u).denote → Prop} {Be B : ℕ}
    (hBe : Be ≤ B) (he : ctx.OK P (.ret (LE e)) Qe Be)
    (hb : ctx.OK (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (envHd ρ')) (.ret (LE body))
      (fun ρ' y => Q (envTl ρ') y) (B - Be)) :
    ctx.OK P (.ret (LE (.letE e body))) Q B := by
  rw [liftExpr_letE]
  exact (ctx.ok_letE (LE e) (LE body) he hb).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem ok_pairE_lift {w : ℕ} [BitCodec Pt] [SampleableType Pt]
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ea : Expr EOps Γ a) (eb : Expr EOps Γ b)
    {Qa : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) a).denote → Prop}
    {Qb : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) b).denote → Prop} {Ba Bb : ℕ}
    (ha : ctx.OK P (.ret (LE ea)) Qa Ba) (hb : ctx.OK P (.ret (LE eb)) Qb Bb) :
    ctx.OK P (.ret (LE (.pair ea eb))) (fun ρ y => Qa ρ y.1 ∧ Qb ρ y.2) (Ba + Bb + 25600) := by
  rw [liftExpr_pair]
  exact (ctx.ok_pairE (LE ea) (LE eb) ha hb).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem ok_someE_lift {w : ℕ} [BitCodec Pt] [SampleableType Pt]
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ea : Expr EOps Γ t) {Qa : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop}
    {Ba : ℕ} (ha : ctx.OK P (.ret (LE ea)) Qa Ba) :
    ctx.OK P (.ret (LE (.some ea))) (fun ρ y => ∃ v, y = some v ∧ Qa ρ v) (Ba + 25600) := by
  rw [liftExpr_some]
  exact (ctx.ok_someE (LE ea) ha).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem ok_spqrAssembleMsg {w : ℕ} [BitCodec Pt] [SampleableType Pt]
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (ea : Expr AOps Γ (.prod U64 (.prod U32 (B 64))))
    {Ba : ℕ} (ha : ctx.OK P (.ret ea)
      (fun _ x => (aEnc ℓ Pt (.bytes 64) x.2.2).length ≤ 2 ^ 20) Ba) :
    ctx.OK P (.ret (sessPureOp .spqrAssembleMsg ea))
      (fun _ pqMsg => (aEnc ℓ Pt (.bytes 32) pqMsg).length ≤ 1024) (Ba + 2 ^ 24) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) ctx.hw64
  have hout : ∀ x : BitVec 64 × BitVec 32 × Bytes,
      (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg x).length ≤ 96 :=
    fun ⟨_, _, _⟩ => List.length_take_le 96 _
  have hio : ∀ x : BitVec 64 × BitVec 32 × Bytes,
      (aEnc ℓ Pt (.bytes 64) x.2.2).length ≤ 2 ^ 20 →
      (atomicPureOps ℓ Pt).ioW .spqrAssembleMsg x ≤ 2 ^ 13 := fun x hx => by
    have := aEnc_bytes_length ℓ Pt 64 x.2.2; have := hout x
    show (1 + 1 + (1 + 1 + ((x.2.2.length + 31) / 32 + 1))) +
      (((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg x).length + 31) / 32 + 1) ≤ 2 ^ 13; omega
  refine ok_pureOpE ctx .spqrAssembleMsg ea ha
    (fun _ x _ _ => by
      have := hout x; show Fits w (aEnc ℓ Pt (.bytes 32) _).length
      rw [aEnc_bytes_length]; exact lt_of_lt_of_le (by omega : 9 * _ + 1 < 2 ^ 64) h2pow)
    (fun _ x _ hx => by
      dsimp only [opFitsK]
      have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 16 ctx.hw192) (Nat.add_le_add_right (hio x hx) 1)
      exact lt_of_lt_of_le (by omega) h2pow)
    (fun _ x _ hx => by have := hio x hx; show 1600 * (6 + _) ≤ 2 ^ 24; omega)
    (fun _ x _ _ => by have := hout x; rw [aEnc_bytes_length]; omega)

end AtomicExprKit

/-- Structural `Sat` constructor for `ghostJoinPartsShpW epMax` from the four dynamic invariants. -/
theorem sat_ghostJoinPartsShpW_of_invs {ℓ epMax : ℕ} {Pt : Type} [BitCodec Pt]
    (p : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote)
    (hep : p.2.2.2.2.2.2.2.1 ≤ epMax)
    (hcEpsLen : p.2.2.2.2.2.2.2.2.1.length ≤ 5)
    (hcEps : ∀ e ∈ p.2.2.2.2.2.2.2.2.1, e ≤ epMax)
    (hrcsLen : p.2.2.2.2.2.2.2.2.2.2.1.length ≤ 5)
    (hrcsEl : ∀ rc ∈ p.2.2.2.2.2.2.2.2.2.2.1, rc.2.2.length ≤ 2000)
    (hpq : Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) p.2.2.2.2.2.2.2.2.2.2.2) :
    Sat (aEnc ℓ Pt) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostJoinPartsShpW epMax) p := by
  rcases p with ⟨isB, ver, locId, remId?, rk, prevCtr, pend, ep, cEps, sc?, rcs, pqSt⟩
  dsimp only at hep hcEpsLen hcEps hrcsLen hrcsEl hpq
  dsimp only [ghostPartsT, drSenderChainT, drRecvChainT, Ty.opt, Ty.prod, Ty.list,
    PK, IdKey, BV256, U32, B, ghostJoinPartsShpW, Sat, atomicSig, AtomicSort.blocks]
  have hbv : ∀ {n : ℕ} (v : BitVec n), (BitCodec.encode v).length ≤ n :=
    fun v => (encode_bv_length v).le
  have hid : ∀ k : CryptoGames.LibsignalSession.IdentityKey, (BitCodec.encode k).length ≤ 256 :=
    fun k => (encode_identityKey_len k).le
  have hpk : ∀ k : PublicKey, (BitCodec.encode k).length ≤ 256 := fun k => (pk_len k).le
  refine ⟨trivial, ⟨⟨le_rfl, hbv ver⟩, ⟨⟨le_rfl, hid locId⟩,
    ⟨?_, ⟨⟨le_rfl, hbv rk⟩, ⟨⟨le_rfl, hbv prevCtr⟩, ⟨trivial, ⟨hep, ⟨⟨hcEpsLen, hcEps⟩,
      ⟨?_, ⟨⟨hrcsLen, ?_⟩, hpq⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · cases remId? with | none => exact trivial | some rid => exact ⟨le_rfl, hid rid⟩
  · cases sc? with
    | none => exact trivial
    | some sc => exact ⟨⟨⟨le_rfl, hpk sc.1.1⟩, ⟨le_rfl, hbv sc.1.2⟩⟩,
        ⟨⟨le_rfl, hbv sc.2.1⟩, ⟨le_rfl, hbv sc.2.2⟩⟩⟩
  · intro rc hrc
    refine ⟨⟨le_rfl, hpk rc.1⟩, ⟨?_, ⟨hrcsEl rc hrc, fun mk _ =>
      ⟨⟨le_rfl, hbv mk.1⟩, ⟨le_rfl, hbv mk.2⟩⟩⟩⟩⟩
    cases rc.2.1 with
    | none => exact trivial
    | some ck => exact ⟨⟨le_rfl, hbv ck.1⟩, ⟨le_rfl, hbv ck.2⟩⟩

end PureKit

end Computational.Proofs.WordRAM.Session.SpkHop2PureKit
