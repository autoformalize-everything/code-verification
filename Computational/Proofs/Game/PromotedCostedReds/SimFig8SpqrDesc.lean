/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8State -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.SpqrSimSend
import Computational.Proofs.E2E.Dsl.SpqrSimRecv
public import Computational.Proofs.ReductionDsl.Fig8Atomic -- proof-setup: allow-public-import

/-!
# `SPQR`, `Fig8Atomic`, and Budget `DescBits` Bounds for `simFig8`

Proves syntactic description-bit bounds for `bits` helpers, variable renamings, lifted SPQR V1
step simulators (`spqrSendAtomicC`, `spqrRecvAtomicC`), and `Fig8Atomic` primitives.
-/

set_option autoImplicit false

open OracleSpec OracleComp
open ReductionDsl (Sig Ty Var Env Ops Iface Expr Comp bits bits_mono lt_two_pow_bits
  atomicSig atomicFig8Ops atomicSessionOps
  AtomicPureOp AtomicSymOp AtomicGroupOp
  B U32 U64 BV128 BV256 BV512 PK IdKey PlainT PtT
  fig8HdrT lpubT lctT wireSaltCtT signalParsedT fsSendStT fsRecvStT fig8CtT)
open CryptoGames.CKA (DHFun)
open CryptoGames.Ratchet.LibsignalInst (dummyKey)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.LibsignalSession (ratchetCostBudget)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes toU8 vecU8)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (zeroPqxdhPrims
  sessPureOp sessSymOp sessCurveOp sessSpqrKemOp
  liftSort liftTy liftVar liftPureOpExpr liftCurveOpExpr liftCryptoOpExpr liftOpExpr
  liftExpr emptyE2EIface liftCompEmpty liftRen renExpr renComp wk1Ren wk1Comp
  spqrSendAtomicC spqrRecvAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost
  (atomicSortDescBits atomicTyDescBits varIdx atomicPureOpDescBits atomicSymOpDescBits
   atomicSessionOpDescBits atomicExprDescBits atomicCompDescBits)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State
  (bits_zero bits_eq_of_bounds bits_le_of_lt_pow atomicFig8OpDescBits)
open Computational.Proofs.ReductionDsl.Fig8Atomic
  (opPure opSym opGrp opPtEncPk pkLitExpr optBytesEqExpr lPubOfExpr chainGenExpr
   appAux unitsPowExpr aeadEncExpr aeadDecExpr fsSendExpr fsRecvExpr
   ckaInitAExpr ckaSendExpr ckaRecvExpr prngUpExpr lamIExpr defaultEExpr)

namespace Computational.Proofs.Game.PromotedCostedReds.SimFig8SpqrDesc

section PrivateInfra

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

private theorem bits_c {n k : ℕ} (hk : 1 ≤ k) (h1 : 2 ^ (k - 1) ≤ n) (h2 : n < 2 ^ k) :
    bits n = k := by
  have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  exact bits_eq_of_bounds (by omega) (by omega) h1 h2

@[local simp] private theorem bc0 : bits 0 = 1 := bits_zero
@[local simp] private theorem bc1 : bits 1 = 1 := bits_c (by omega) (by omega) (by omega)
@[local simp] private theorem bc2 : bits 2 = 2 := bits_c (by omega) (by omega) (by omega)
@[local simp] private theorem bc3 : bits 3 = 2 := bits_c (by omega) (by omega) (by omega)
@[local simp] private theorem bc4 : bits 4 = 3 := bits_c (by omega) (by omega) (by omega)
@[local simp] private theorem bc5 : bits 5 = 3 := bits_c (by omega) (by omega) (by omega)
@[local simp] private theorem bc6 : bits 6 = 3 := bits_c (by omega) (by omega) (by omega)
@[local simp] private theorem bc7 : bits 7 = 3 := bits_c (by omega) (by omega) (by omega)
@[local simp] private theorem bc8 : bits 8 = 4 := bits_c (by omega) (by omega) (by omega)
@[local simp] private theorem bc10 : bits 10 = 4 := bits_c (by omega) (by omega) (by omega)
@[local simp] private theorem bc11 : bits 11 = 4 := bits_c (by omega) (by omega) (by omega)
@[local simp] private theorem bc12 : bits 12 = 4 := bits_c (by omega) (by omega) (by omega)
@[local simp] private theorem bc16 : bits 16 = 5 := bits_c (by omega) (by omega) (by omega)
@[local simp] private theorem bc32 : bits 32 = 6 := bits_c (by omega) (by omega) (by omega)
@[local simp] private theorem bc35 : bits 35 = 6 := bits_c (by omega) (by omega) (by omega)
@[local simp] private theorem bc36 : bits 36 = 6 := bits_c (by omega) (by omega) (by omega)
@[local simp] private theorem bc64 : bits 64 = 7 := bits_c (by omega) (by omega) (by omega)
@[local simp] private theorem bc96 : bits 96 = 7 := bits_c (by omega) (by omega) (by omega)
@[local simp] private theorem bc128 : bits 128 = 8 := bits_c (by omega) (by omega) (by omega)
@[local simp] private theorem bc1568 : bits 1568 = 11 := bits_c (by omega) (by omega) (by omega)
@[local simp] private theorem bc2000 : bits 2000 = 11 := bits_c (by omega) (by omega) (by omega)
@[local simp] private theorem bc2201 : bits 2201 = 12 := bits_c (by omega) (by omega) (by omega)
@[local simp] private theorem bc3168 : bits 3168 = 12 := bits_c (by omega) (by omega) (by omega)
@[local simp] private theorem bc4201 : bits 4201 = 13 := bits_c (by omega) (by omega) (by omega)
@[local simp] private theorem bc25000 : bits 25000 = 15 := bits_c (by omega) (by omega) (by omega)
@[local simp] private theorem bc232 : bits (2 ^ 32) = 33 := bits_c (by omega) (by omega) (by omega)
@[local simp] private theorem bp1 : bits ((1 : ℕ+) : ℕ) = 1 := bc1
@[local simp] private theorem bp8 : bits ((8 : ℕ+) : ℕ) = 4 := bc8
@[local simp] private theorem bp32 : bits ((32 : ℕ+) : ℕ) = 6 := bc32
@[local simp] private theorem bp35 : bits ((35 : ℕ+) : ℕ) = 6 := bc35
@[local simp] private theorem bp64 : bits ((64 : ℕ+) : ℕ) = 7 := bc64
@[local simp] private theorem bp1568 : bits ((1568 : ℕ+) : ℕ) = 11 := bc1568
@[local simp] private theorem bp3168 : bits ((3168 : ℕ+) : ℕ) = 12 := bc3168
@[local simp] private theorem bmfj : bits maxForwardJumps = 15 := bc25000

private theorem L_le_ratchetCostBudget (L qep : ℕ) :
    L + 1 ≤ ratchetCostBudget L (qep + 1) + (qep + 1) := by
  unfold ratchetCostBudget
  have hsq : L + 1 ≤ (L + 1) ^ 2 := Nat.le_self_pow (by omega) (L + 1)
  have hm : maxForwardJumps = 25000 := rfl
  have h2 : L + 1 ≤ (2 ^ 12 * (L + 1) ^ 2) * (maxForwardJumps + bits (qep + 1)) :=
    le_trans (by omega) (Nat.mul_le_mul_left _ (by omega : 1 ≤ maxForwardJumps + bits (qep + 1)))
  omega

private theorem bits_add_le_aux (n : ℕ) : ∀ (k : ℕ), bits (n + k) ≤ bits n + k
  | 0 => le_rfl
  | k + 1 => by
    have hn : n < 2 ^ bits n := lt_two_pow_bits n
    have hb : 1 ≤ bits n := by unfold bits; omega
    have hpow : ∀ m, n + m < 2 ^ (bits n + m) := by
      intro m; induction m with
      | zero => simpa using hn
      | succ m ih =>
        have h1 : 1 ≤ 2 ^ (bits n + m) := Nat.one_le_two_pow
        have hp : 2 ^ (bits n + (m + 1)) = 2 * 2 ^ (bits n + m) := by
          rw [← Nat.add_assoc, Nat.pow_succ]; ring
        omega
    exact bits_le_of_lt_pow (by omega) (hpow (k + 1))

private theorem mul_succ_ge (k x : ℕ) : x ≤ (k + 1) * x :=
  Nat.le_mul_of_pos_left x (Nat.succ_pos k)

private def liftRenB {S0 : Sig} {Γ₁ Γ₂ : List (Ty S0)} {a : Ty S0}
    (ren : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) : ∀ ⦃u⦄, Var (a :: Γ₁) u → Var (a :: Γ₂) u
  | _, .zero => .zero
  | _, .succ w => .succ (ren w)

private theorem liftRenB_varIdx_le {ℓ : ℕ} {Pt : Type} {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))}
    {a : Ty (atomicSig ℓ Pt)} {k : ℕ} {ren : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u}
    (hren : ∀ u (v : Var Γ₁ u), varIdx (ren v) ≤ varIdx v + k) :
    ∀ u (v : Var (a :: Γ₁) u), varIdx (liftRenB ren v) ≤ varIdx v + k
  | _, .zero => Nat.zero_le _
  | _, .succ w => by have := hren _ w; change varIdx (ren w) + 1 ≤ varIdx w + 1 + k; omega

private theorem rename_descBits_le_mul {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (opB : O.Op → ℕ) (k : ℕ) {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ren : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (e : Expr O Γ₁ t)
    (hren : ∀ u (v : Var Γ₁ u), varIdx (ren v) ≤ varIdx v + k) :
    atomicExprDescBits opB (Expr.renameM ren e) ≤ (k + 1) * atomicExprDescBits opB e := by
  have h6 := mul_succ_ge k 6
  induction e generalizing Γ₂ with
  | var v =>
    have hv := le_trans (bits_mono (hren _ v)) (bits_add_le_aux (varIdx v) k)
    have hk6 : 2 * k ≤ k * (2 * bits (varIdx v) + 6) :=
      le_trans (by omega) (Nat.mul_le_mul_left k (by omega : 2 ≤ 2 * bits (varIdx v) + 6))
    have hmul : (k + 1) * (2 * bits (varIdx v) + 6) =
        (2 * bits (varIdx v) + 6) + k * (2 * bits (varIdx v) + 6) := by ring
    dsimp only [Expr.renameM, atomicExprDescBits]; omega
  | unit | bool _ | nat _ | none | nil => exact mul_succ_ge k _
  | add _ _ ha hb | sub _ _ ha hb | lt _ _ ha hb | eqN _ _ ha hb | and _ _ ha hb
  | pair _ _ ha hb | cons _ _ ha hb | take _ _ ha hb | tget _ _ ha hb =>
    have := ha ren hren; have := hb ren hren
    dsimp only [Expr.renameM, atomicExprDescBits]; simp only [Nat.mul_add]; omega
  | mulK m _ ha | divK m _ ha | modK m _ ha =>
    have := ha ren hren; have := mul_succ_ge k (2 * bits m)
    dsimp only [Expr.renameM, atomicExprDescBits]; simp only [Nat.mul_add]; omega
  | not _ ha | fst _ ha | snd _ ha | some _ ha | len _ ha | tconst _ ha =>
    have := ha ren hren
    dsimp only [Expr.renameM, atomicExprDescBits]; simp only [Nat.mul_add]; omega
  | inl _ ha | inr _ ha =>
    have := ha ren hren
    dsimp only [Expr.renameM, atomicExprDescBits]; simp only [Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add (mul_succ_ge k _) ‹_›) h6
  | op o _ ha =>
    have := ha ren hren; have := mul_succ_ge k (opB o)
    dsimp only [Expr.renameM, atomicExprDescBits]; simp only [Nat.mul_add]; omega
  | ite _ _ _ hc ha hb | tset _ _ _ hc ha hb =>
    have := hc ren hren; have := ha ren hren; have := hb ren hren
    dsimp only [Expr.renameM, atomicExprDescBits]; simp only [Nat.mul_add]; omega
  | appendL m _ _ ha hb =>
    have := ha ren hren; have := hb ren hren; have := mul_succ_ge k (2 * bits m)
    dsimp only [Expr.renameM, atomicExprDescBits]; simp only [Nat.mul_add]; omega
  | letE _ _ ha hb =>
    have := ha ren hren
    have : atomicExprDescBits opB (Expr.renameM (liftRenB ren) _) ≤ _ :=
      hb (liftRenB ren) (liftRenB_varIdx_le hren)
    change _ + atomicExprDescBits opB (Expr.renameM (liftRenB ren) _) + 6 ≤ _
    dsimp only [atomicExprDescBits]; simp only [Nat.mul_add]; omega
  | findB m _ _ ha hb | anyB m _ _ ha hb | mapB m _ _ ha hb =>
    have := ha ren hren; have := mul_succ_ge k (2 * bits m)
    have : atomicExprDescBits opB (Expr.renameM (liftRenB ren) _) ≤ _ :=
      hb (liftRenB ren) (liftRenB_varIdx_le hren)
    change 2 * bits m + _ + atomicExprDescBits opB (Expr.renameM (liftRenB ren) _) + 6 ≤ _
    dsimp only [atomicExprDescBits]; simp only [Nat.mul_add]; omega
  | caseOpt _ _ _ hc ha hb =>
    have := hc ren hren; have := ha ren hren
    have : atomicExprDescBits opB (Expr.renameM (liftRenB ren) _) ≤ _ :=
      hb (liftRenB ren) (liftRenB_varIdx_le hren)
    change _ + _ + atomicExprDescBits opB (Expr.renameM (liftRenB ren) _) + 6 ≤ _
    dsimp only [atomicExprDescBits]; simp only [Nat.mul_add]; omega
  | caseSum _ _ _ hc ha hb =>
    have := hc ren hren
    have : atomicExprDescBits opB (Expr.renameM (liftRenB ren) _) ≤ _ :=
      ha (liftRenB ren) (liftRenB_varIdx_le hren)
    have : atomicExprDescBits opB (Expr.renameM (liftRenB ren) _) ≤ _ :=
      hb (liftRenB ren) (liftRenB_varIdx_le hren)
    change _ + atomicExprDescBits opB (Expr.renameM (liftRenB ren) _) +
      atomicExprDescBits opB (Expr.renameM (liftRenB ren) _) + 6 ≤ _
    dsimp only [atomicExprDescBits]; simp only [Nat.mul_add]; omega
  | foldrB m _ _ _ hl hz hf =>
    have := hl ren hren; have := hz ren hren; have := mul_succ_ge k (2 * bits m)
    have : atomicExprDescBits opB (Expr.renameM (liftRenB (liftRenB ren)) _) ≤ _ :=
      hf (liftRenB (liftRenB ren)) (liftRenB_varIdx_le (liftRenB_varIdx_le hren))
    change 2 * bits m + _ + _ + atomicExprDescBits opB (Expr.renameM (liftRenB (liftRenB ren)) _) + 6 ≤ _
    dsimp only [atomicExprDescBits]; simp only [Nat.mul_add]; omega

private theorem liftRen_varIdx {ℓ : ℕ} {Pt : Type}
    {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
    {f : ∀ {t}, Var Γ₁ t → Var Γ₂ t}
    (hf : ∀ {t} (v : Var Γ₁ t), varIdx (f v) = varIdx v) :
    ∀ {t} (v : Var (u :: Γ₁) t), varIdx (liftRen f v) = varIdx v
  | _, .zero => rfl
  | _, .succ v => congrArg (· + 1) (hf v)

private theorem renExpr_descBits_eq {ℓ : ℕ} {Pt : Type} {O' : Ops (atomicSig ℓ Pt)} (opB : O'.Op → ℕ)
    {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O' Γ₁ t)
    (hf : ∀ {u} (v : Var Γ₁ u), varIdx (f v) = varIdx v) :
    atomicExprDescBits opB (renExpr f e) = atomicExprDescBits opB e := by
  induction e generalizing Γ₂ with
  | var v => dsimp only [renExpr, atomicExprDescBits]; rw [hf v]
  | unit | bool _ | nat _ | none | nil => rfl
  | add _ _ ha hb | sub _ _ ha hb | lt _ _ ha hb | eqN _ _ ha hb | and _ _ ha hb
  | pair _ _ ha hb | cons _ _ ha hb | take _ _ ha hb | appendL _ _ _ ha hb | tget _ _ ha hb =>
    simp only [renExpr, atomicExprDescBits, ha f hf, hb f hf]
  | mulK _ _ ha | divK _ _ ha | modK _ _ ha | not _ ha | fst _ ha | snd _ ha
  | inl _ ha | inr _ ha | some _ ha | op _ _ ha | len _ ha | tconst _ ha =>
    simp only [renExpr, atomicExprDescBits, ha f hf]
  | ite _ _ _ hc ha hb | tset _ _ _ hc ha hb =>
    simp only [renExpr, atomicExprDescBits, hc f hf, ha f hf, hb f hf]
  | caseOpt _ _ _ he hn hs =>
    simp only [renExpr, atomicExprDescBits, he f hf, hn f hf, hs (liftRen f) (liftRen_varIdx hf)]
  | caseSum _ _ _ he hl hr =>
    simp only [renExpr, atomicExprDescBits, he f hf,
      hl (liftRen f) (liftRen_varIdx hf), hr (liftRen f) (liftRen_varIdx hf)]
  | letE _ _ he hb | findB _ _ _ he hb | anyB _ _ _ he hb | mapB _ _ _ he hb =>
    simp only [renExpr, atomicExprDescBits, he f hf, hb (liftRen f) (liftRen_varIdx hf)]
  | foldrB _ _ _ _ hl hz hg =>
    simp only [renExpr, atomicExprDescBits, hl f hf, hz f hf,
      hg (liftRen (liftRen f)) (liftRen_varIdx (liftRen_varIdx hf))]

/-! ## Compositional `SPQR` `descBits` bridge -/

open CryptoVerification.E2E.Costed (E2ESort E2EPureOp E2ECurveCheckOp E2ECryptoOp e2eSig e2eOps
  U8 U32 U64 spqrVnT spqrParamsT spqrPrevEntryT spqrDirT spqrEpochLinkT spqrChainT spqrStatePartsT)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp e2eCurveOp e2eCryptoOp)
open Computational.Proofs.E2E.Dsl.SpqrSimSend (spqrRunSendChainComp spqrSendComp)
open Computational.Proofs.E2E.Dsl.SpqrSimRecv (spqrPreambleT spqrRecvGreaterComp
  spqrRecvPrepStateComp spqrRunRecvChainComp spqrRecvV1BodyComp spqrRecvComp)
open Computational.Proofs.E2E.Dsl.SpqrSimChain (spqrNegotiateInitC spqrBraidSendC spqrBraidRecvC
  spqrChainFromVnC spqrChainAddEpochC spqrChainNextKeyC listDropExpr listGetExpr listSetExpr
  spqrEpochIdxExpr spqrResolveChainComp spqrAddEpochOptComp clearLinkSendNextExpr
  linksClearSendPrefixExpr spqrChainSendKeyComp)
open Computational.Proofs.E2E.Dsl.SpqrSimHist (spqrListRevExpr spqrPrevGetFuelExpr spqrPrevGetExpr
  spqrPrevGcFuelExpr spqrPrevGcExpr spqrCatchAccT spqrKeyAdvanceStep spqrKeyAdvanceFuelComp
  spqrKeyAdvanceComp spqrDirKeyFwdComp spqrDirKeyComp spqrChainRecvKeyComp)

@[local simp] private def e2eSortDescBits : E2ESort → ℕ
  | .pbytes w | .bytes w => 2 * bits w + 4
  | .fin n => 2 * bits n + 4
  | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512
  | .pk | .idKey | .plain | .ghostSt | .binSt => 4

@[local simp] private def e2eTyDescBits {ℓ : ℕ} : Ty (e2eSig ℓ) → ℕ
  | .base b => e2eSortDescBits b + 4
  | .unit | .bool | .nat => 4
  | .opt t | .list t | .tbl t => e2eTyDescBits t + 4
  | .prod t u | .sum t u => e2eTyDescBits t + e2eTyDescBits u + 4

private theorem atomicTyDescBits_liftTy {ℓ : ℕ} {Pt : Type} :
    ∀ (t : Ty (e2eSig ℓ)), atomicTyDescBits (liftTy (Pt := Pt) t) = e2eTyDescBits t
  | .base b => by cases b <;> rfl
  | .unit | .bool | .nat => rfl
  | .opt t | .list t | .tbl t => by
    dsimp only [liftTy, atomicTyDescBits, e2eTyDescBits]; rw [atomicTyDescBits_liftTy t]
  | .prod t u | .sum t u => by
    dsimp only [liftTy, atomicTyDescBits, e2eTyDescBits]
    rw [atomicTyDescBits_liftTy t, atomicTyDescBits_liftTy u]

private theorem varIdx_liftVar {ℓ : ℕ} {Pt : Type} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (x : Var Γ t),
      varIdx (liftVar (Pt := Pt) x) = varIdx x
  | _ :: _, _, .zero => rfl
  | _ :: _, _, .succ x => congrArg (· + 1) (varIdx_liftVar x)

private theorem varIdx_lt_len {S0 : Sig} :
    ∀ {Γ : List (Ty S0)} {t : Ty S0} (x : Var Γ t), varIdx x < Γ.length
  | _ :: _, _, .zero => Nat.zero_lt_succ _
  | _ :: _, _, .succ x => Nat.succ_lt_succ (varIdx_lt_len x)

@[local simp] private def e2ePureOpDescBits : E2EPureOp → ℕ
  | .pbytesLit w v | .bytesLit w v => 8 * v.length + 2 * bits v.length + 2 * bits w + 8
  | .pbytesCat m n | .pbytesEq m n | .bytesCat m n | .bytesEq m n | .bytesLtOp m n =>
    2 * bits m + 2 * bits n + 8
  | .pbytesCons _ w | .bytesCons _ w => 2 * bits w + 16
  | .pbytesWiden w d | .bytesWiden w d => 2 * bits w + 2 * bits d + 8
  | .pbytesTakeK w k | .bytesTakeK w k => 2 * bits w + 2 * bits k + 8
  | .pbytesTake w | .pbytesDrop w | .pbytesLen w | .pbytesToBytes w
  | .bytesTake w | .bytesDrop w | .bytesLen w | .bytesToPbytes w => 2 * bits w + 8
  | .pu32Lit _ | .u32Lit _ => 40
  | .u8Lit _ => 16
  | .u64Lit _ => 72
  | .bv256Lit _ => 264
  | .bv512Lit _ => 520
  | .finVal n | .finEq n => 2 * bits n + 8
  | .pu32OfNat | .pu32ToNat | .pu32Eq | .pu32ToU32 | .u32ToPu32
  | .u8OfNat | .u8ToNat | .u8Eq | .u8Lt
  | .u32OfNat | .u32ToNat | .u32Eq | .u32Lt | .u32Add | .u32Sub | .u32BeBytes
  | .u64OfNat | .u64ToNat | .u64Eq | .u64Lt | .u64Add | .u64Sub | .u64Trunc8
  | .bv128Eq | .bv256Eq | .bv256ToPbytes32 | .pbytesToBv256 | .bv256ToBytes32 | .bytesToBv256
  | .bv512ToBytes64 | .idKeyOfPbytes | .idKeySerialize | .idKeyEq
  | .pkOfPbytes | .pkDeserialize | .pkSerialize | .pkEq
  | .plainDefault | .plainToBytes | .bytesToPlain | .plainEq
  | .checkShortCiphertext | .parsePreKeyWire | .partneredInnerBytes | .wireInnerBytes
  | .splitWhisperWire | .isValidSignalWire | .signalMsgParse | .wrapWhisperWire | .wrapPreKeyWire
  | .spqrParsePreamble | .spqrAssembleMsg | .spqrStateSplit | .spqrStateJoin
  | .ghostStateSplit | .ghostStateJoin | .encodeSessionRecord => 8

@[local simp] private def e2eOpDescUB {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (e2eOps ℓ P C K decT encT).Op → ℕ
  | .inl o => e2ePureOpDescBits o + 4
  | .inr (.inl _) => 12
  | .inr (.inr _) => 200

@[local simp] private def edepth {S0 : Sig} {O : Ops S0} :
    {Γ : List (Ty S0)} → {t : Ty S0} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a
  | _, _, .len a | _, _, .tconst a => edepth a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b => max (edepth a) (edepth b)
  | _, _, .ite c a b | _, _, .tset c a b => max (edepth c) (max (edepth a) (edepth b))
  | _, _, .caseOpt e n s => max (edepth e) (max (edepth n) (edepth s + 1))
  | _, _, .caseSum e l r => max (edepth e) (max (edepth l + 1) (edepth r + 1))
  | _, _, .letE e b | _, _, .findB _ e b | _, _, .anyB _ e b | _, _, .mapB _ e b =>
    max (edepth e) (edepth b + 1)
  | _, _, .foldrB _ l z f => max (edepth l) (max (edepth z) (edepth f + 2))

@[local simp] private def cdepth {S0 : Sig} {O : Ops S0} {ι : Type} {T : OracleSpec ι}
    {I : Iface S0 T} : {Γ : List (Ty S0)} → {t : Ty S0} → Comp O I Γ t → ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => edepth e
  | _, _, .bind c k => max (cdepth c) (cdepth k + 1)
  | _, _, .ite b c d => max (edepth b) (max (cdepth c) (cdepth d))
  | _, _, .caseOpt e n s => max (edepth e) (max (cdepth n) (cdepth s + 1))
  | _, _, .caseSum e l r => max (edepth e) (max (cdepth l + 1) (cdepth r + 1))
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
    max (edepth e) (cdepth b + 1)
  | _, _, .consumeFirstM _ l p mk => max (edepth l) (max (cdepth p + 1) (edepth mk + 1))
  | _, _, .foldM _ l z f => max (edepth l) (max (edepth z) (cdepth f + 2))

@[local simp] private def e2eEDescUB {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} → Expr (e2eOps ℓ P C K decT encT) Γ t → ℕ
  | _, _, .var _ => 22
  | _, _, .unit => 6
  | _, _, .bool _ => 7
  | _, _, .nat n => 2 * bits n + 6
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b =>
    e2eEDescUB (Pt := Pt) a + e2eEDescUB (Pt := Pt) b + 6
  | _, _, .mulK k a | _, _, .divK k a | _, _, .modK k a => 2 * bits k + e2eEDescUB (Pt := Pt) a + 6
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .some a
  | _, _, .len a | _, _, .tconst a => e2eEDescUB (Pt := Pt) a + 6
  | _, _, .ite c a b | _, _, .tset c a b =>
    e2eEDescUB (Pt := Pt) c + e2eEDescUB (Pt := Pt) a + e2eEDescUB (Pt := Pt) b + 6
  | _, .sum _ u, .inl a => e2eTyDescBits u + e2eEDescUB (Pt := Pt) a + 6
  | _, .sum t _, .inr a => e2eTyDescBits t + e2eEDescUB (Pt := Pt) a + 6
  | _, .opt t, .none | _, .list t, .nil => e2eTyDescBits t + 6
  | _, _, .caseOpt e n s =>
    e2eEDescUB (Pt := Pt) e + e2eEDescUB (Pt := Pt) n + e2eEDescUB (Pt := Pt) s + 6
  | _, _, .caseSum e l r =>
    e2eEDescUB (Pt := Pt) e + e2eEDescUB (Pt := Pt) l + e2eEDescUB (Pt := Pt) r + 6
  | _, _, .letE e b => e2eEDescUB (Pt := Pt) e + e2eEDescUB (Pt := Pt) b + 6
  | _, _, .op o a => e2eOpDescUB (Pt := Pt) o + e2eEDescUB (Pt := Pt) a + 6
  | _, _, .appendL k a b | _, _, .findB k a b | _, _, .anyB k a b | _, _, .mapB k a b =>
    2 * bits k + e2eEDescUB (Pt := Pt) a + e2eEDescUB (Pt := Pt) b + 6
  | _, _, .foldrB k l z f =>
    2 * bits k + e2eEDescUB (Pt := Pt) l + e2eEDescUB (Pt := Pt) z + e2eEDescUB (Pt := Pt) f + 6

@[local simp] private def e2eCDescUB {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T} :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} → Comp (e2eOps ℓ P C K decT encT) I Γ t → ℕ
  | _, _, .ret e => e2eEDescUB (Pt := Pt) e + 6
  | _, _, .sample _ e | _, _, .query _ e => e2eEDescUB (Pt := Pt) e + 64
  | _, _, .bind c k => e2eCDescUB (Pt := Pt) c + e2eCDescUB (Pt := Pt) k + 6
  | _, _, .ite b c d =>
    e2eEDescUB (Pt := Pt) b + e2eCDescUB (Pt := Pt) c + e2eCDescUB (Pt := Pt) d + 6
  | _, _, .caseOpt e n s =>
    e2eEDescUB (Pt := Pt) e + e2eCDescUB (Pt := Pt) n + e2eCDescUB (Pt := Pt) s + 6
  | _, _, .caseSum e l r =>
    e2eEDescUB (Pt := Pt) e + e2eCDescUB (Pt := Pt) l + e2eCDescUB (Pt := Pt) r + 6
  | _, _, .iter n e b | _, _, .findM n e b | _, _, .anyM n e b | _, _, .mapM n e b =>
    2 * bits n + e2eEDescUB (Pt := Pt) e + e2eCDescUB (Pt := Pt) b + 6
  | _, _, .consumeFirstM k l p mk =>
    2 * bits k + e2eEDescUB (Pt := Pt) l + e2eCDescUB (Pt := Pt) p + e2eEDescUB (Pt := Pt) mk + 6
  | _, _, .foldM k l z f =>
    2 * bits k + e2eEDescUB (Pt := Pt) l + e2eEDescUB (Pt := Pt) z + e2eCDescUB (Pt := Pt) f + 6

section LiftDesc
variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "E0Ops" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "EDesc" => atomicExprDescBits atomicSessionOpDescBits

private theorem op_desc_le {Γ : List (Ty (atomicSig ℓ Pt))} {T : Ty (atomicSig ℓ Pt)}
    {op : (AOps).Op} {a : Expr AOps Γ T} {a' : Expr AOps Γ ((AOps).dom op)} {u : ℕ}
    (ha : EDesc a' = EDesc a) (hop : atomicSessionOpDescBits op ≤ u) :
    EDesc (.op op a') ≤ u + EDesc a + 6 := by
  dsimp only [atomicExprDescBits]; rw [ha]; omega

private theorem letE_desc_le {Γ : List (Ty (atomicSig ℓ Pt))} {T T' U : Ty (atomicSig ℓ Pt)}
    {a : Expr AOps Γ T} {a' : Expr AOps Γ T'} {b : Expr AOps (T' :: Γ) U}
    (ha : EDesc a' = EDesc a) (hb : EDesc b ≤ 200) :
    EDesc (.letE a' b) ≤ 200 + EDesc a + 6 := by
  dsimp only [atomicExprDescBits]; rw [ha]; omega

private theorem liftOpExpr_descBits_le {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : (E0Ops).Op) (a : Expr AOps Γ (liftTy (Pt := Pt) ((E0Ops).dom o))) :
    EDesc (liftOpExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) o a) ≤ e2eOpDescUB (Pt := Pt) o + EDesc a + 6 := by
  rcases o with o | (cc | c)
  · cases o <;> exact le_rfl
  · cases cc with
    | decEncCheck | checkRatchetKeyOnCurve =>
      dsimp only [liftOpExpr, liftCurveOpExpr, sessCurveOp]
      exact op_desc_le rfl (by dsimp only [atomicSessionOpDescBits, e2eOpDescUB]; omega)
  · cases c with
    | x25519 | x25519Base | pow8 | isCanonical | sigSign | sigVerify
    | kemKeyGen | kemEncaps | kemDecaps | hkdfDerive96 =>
      dsimp only [liftOpExpr, liftCryptoOpExpr, e2eOpDescUB]
      refine letE_desc_le rfl ?_
      dsimp only [sessPureOp, E2ECryptoOp.cod,
        CryptoVerification.E2E.Costed.E2ECryptoOp.cod,
        SpecLemmas.Reductions.E2E.CompositionCostedTables.PB,
        CryptoVerification.E2E.Costed.PB, CryptoVerification.E2E.Costed.BV256,
        ReductionDsl.PB, ReductionDsl.BV256, PNat.val_ofNat, List.length_nil,
        liftTy, liftSort, atomicExprDescBits, atomicTyDescBits, atomicSortDescBits,
        atomicSessionOpDescBits, atomicPureOpDescBits]
      try simp only [bc0, bc32, bp32, bc64, bp64, bc1568, bp1568, bc3168, bp3168]
      omega
    | _ =>
      dsimp only [liftOpExpr, liftCryptoOpExpr, sessSymOp, sessSpqrKemOp]
      exact op_desc_le rfl
        (by dsimp only [atomicSessionOpDescBits, atomicSymOpDescBits, e2eOpDescUB]; omega)

private theorem liftExpr_descBits_le {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr E0Ops Γ t) (h : Γ.length + edepth e ≤ 256) :
    EDesc (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) e) ≤ e2eEDescUB (Pt := Pt) e := by
  induction e with
  | var x =>
    have hlt : varIdx x < 2 ^ 8 := lt_of_lt_of_le (varIdx_lt_len x) (by simp [edepth] at h; omega)
    have hb : bits (varIdx x) ≤ 8 := bits_le_of_lt_pow (by omega) hlt
    simp only [liftExpr, atomicExprDescBits, varIdx_liftVar, e2eEDescUB]; omega
  | unit | bool _ | nat _ => simp [liftExpr, atomicExprDescBits, e2eEDescUB]
  | none | nil => simp [liftExpr, atomicExprDescBits, atomicTyDescBits_liftTy, e2eEDescUB]
  | inl _ ih | inr _ ih =>
    simp only [edepth] at h; have := ih h
    simp only [liftExpr, atomicExprDescBits, atomicTyDescBits_liftTy, e2eEDescUB]; omega
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | some _ ih | len _ ih | tconst _ ih =>
    simp only [edepth] at h; have := ih h
    simp only [liftExpr, atomicExprDescBits, e2eEDescUB]; omega
  | op o a ih =>
    simp only [edepth] at h; have := ih h
    have := liftOpExpr_descBits_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) a)
    dsimp only [liftExpr, e2eEDescUB]; omega
  | add _ _ ha hb | sub _ _ ha hb | lt _ _ ha hb | eqN _ _ ha hb | and _ _ ha hb
  | pair _ _ ha hb | cons _ _ ha hb | take _ _ ha hb | appendL _ _ _ ha hb | tget _ _ ha hb =>
    simp only [edepth] at h; have := ha (by omega); have := hb (by omega)
    simp only [liftExpr, atomicExprDescBits, e2eEDescUB]; omega
  | ite _ _ _ hc ha hb | tset _ _ _ hc ha hb =>
    simp only [edepth] at h; have := hc (by omega); have := ha (by omega); have := hb (by omega)
    simp only [liftExpr, atomicExprDescBits, e2eEDescUB]; omega
  | caseOpt _ _ _ he hn hs =>
    simp only [edepth] at h; have := he (by omega); have := hn (by omega); have := hs (by simp; omega)
    simp only [liftExpr, atomicExprDescBits, e2eEDescUB]; omega
  | caseSum _ _ _ he hl hr =>
    simp only [edepth] at h; have := he (by omega); have := hl (by simp; omega); have := hr (by simp; omega)
    simp only [liftExpr, atomicExprDescBits, e2eEDescUB]; omega
  | letE _ _ he hb | findB _ _ _ he hb | anyB _ _ _ he hb | mapB _ _ _ he hb =>
    simp only [edepth] at h; have := he (by omega); have := hb (by simp; omega)
    simp only [liftExpr, atomicExprDescBits, e2eEDescUB]; omega
  | foldrB _ _ _ _ hl hz hf =>
    simp only [edepth] at h; have := hl (by omega); have := hz (by omega); have := hf (by simp; omega)
    simp only [liftExpr, atomicExprDescBits, e2eEDescUB]; omega

private theorem liftCompEmpty_descBits_le {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T}
    (sB : I'.smp.Samp → ℕ) (qB : I'.Tag → ℕ)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp E0Ops (emptyE2EIface I') Γ t) (h : Γ.length + cdepth c ≤ 256) :
    atomicCompDescBits atomicSessionOpDescBits sB qB
      (liftCompEmpty (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I' := I') c) ≤ e2eCDescUB (Pt := Pt) c := by
  have hE := fun {Γ' t'} (e : Expr E0Ops Γ' t') (he : Γ'.length + edepth e ≤ 256) =>
    liftExpr_descBits_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) e he
  induction c with
  | sample s _ => exact s.elim
  | query g _ => exact g.elim
  | ret e =>
    simp only [cdepth] at h; have := hE e h
    simp only [liftCompEmpty, atomicCompDescBits, e2eCDescUB]; omega
  | bind _ _ hc hk =>
    simp only [cdepth] at h; have := hc (by omega); have := hk (by simp; omega)
    simp only [liftCompEmpty, atomicCompDescBits, e2eCDescUB]; omega
  | ite b _ _ hc hd =>
    simp only [cdepth] at h; have := hE b (by omega); have := hc (by omega); have := hd (by omega)
    simp only [liftCompEmpty, atomicCompDescBits, e2eCDescUB]; omega
  | caseOpt e _ _ hn hs =>
    simp only [cdepth] at h; have := hE e (by omega); have := hn (by omega); have := hs (by simp; omega)
    simp only [liftCompEmpty, atomicCompDescBits, e2eCDescUB]; omega
  | caseSum e _ _ hl hr =>
    simp only [cdepth] at h; have := hE e (by omega); have := hl (by simp; omega); have := hr (by simp; omega)
    simp only [liftCompEmpty, atomicCompDescBits, e2eCDescUB]; omega
  | iter _ e _ hb | findM _ e _ hb | anyM _ e _ hb | mapM _ e _ hb =>
    simp only [cdepth] at h; have := hE e (by omega); have := hb (by simp; omega)
    simp only [liftCompEmpty, atomicCompDescBits, e2eCDescUB]; omega
  | consumeFirstM _ l _ mk hp =>
    simp only [cdepth] at h; have := hE l (by omega); have := hp (by simp; omega); have := hE mk (by simp; omega)
    simp only [liftCompEmpty, atomicCompDescBits, e2eCDescUB]; omega
  | foldM _ l z _ hf =>
    simp only [cdepth] at h; have := hE l (by omega); have := hE z (by omega); have := hf (by simp; omega)
    simp only [liftCompEmpty, atomicCompDescBits, e2eCDescUB]; omega
end LiftDesc

private def edepthHide {S0 : Sig} {O : Ops S0} {Γ : List (Ty S0)} {t : Ty S0}
    (e : Expr O Γ t) (ub : ℕ) : ℕ := min (edepth e) ub
private def cdepthHide {S0 : Sig} {O : Ops S0} {ι : Type} {T : OracleSpec ι} {I : Iface S0 T}
    {Γ : List (Ty S0)} {t : Ty S0} (c : Comp O I Γ t) (ub : ℕ) : ℕ := min (cdepth c) ub
private def e2eEDescHide {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t) (ub : ℕ) : ℕ := min (e2eEDescUB (Pt := Pt) e) ub
private def e2eCDescHide {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eOps ℓ P C K decT encT) I Γ t) (ub : ℕ) : ℕ := min (e2eCDescUB (Pt := Pt) c) ub

private theorem edepth_eq_hide {S0 : Sig} {O : Ops S0} {Γ : List (Ty S0)} {t : Ty S0}
    {e : Expr O Γ t} {ub : ℕ} (h : edepth e ≤ ub) : edepth e = edepthHide e ub := (Nat.min_eq_left h).symm
private theorem cdepth_eq_hide {S0 : Sig} {O : Ops S0} {ι : Type} {T : OracleSpec ι} {I : Iface S0 T}
    {Γ : List (Ty S0)} {t : Ty S0} {c : Comp O I Γ t} {ub : ℕ} (h : cdepth c ≤ ub) :
    cdepth c = cdepthHide c ub := (Nat.min_eq_left h).symm
private theorem edesc_eq_hide {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {e : Expr (e2eOps ℓ P C K decT encT) Γ t} {ub : ℕ} (h : e2eEDescUB (Pt := Pt) e ≤ ub) :
    e2eEDescUB (Pt := Pt) e = e2eEDescHide (Pt := Pt) e ub := (Nat.min_eq_left h).symm
private theorem cdesc_eq_hide {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {c : Comp (e2eOps ℓ P C K decT encT) I Γ t} {ub : ℕ} (h : e2eCDescUB (Pt := Pt) c ≤ ub) :
    e2eCDescUB (Pt := Pt) c = e2eCDescHide (Pt := Pt) c ub := (Nat.min_eq_left h).symm

private theorem edepthHide_def {S0 : Sig} {O : Ops S0} {Γ : List (Ty S0)} {t : Ty S0}
    (e : Expr O Γ t) (ub : ℕ) : edepthHide e ub = min (edepth e) ub := rfl
private theorem cdepthHide_def {S0 : Sig} {O : Ops S0} {ι : Type} {T : OracleSpec ι} {I : Iface S0 T}
    {Γ : List (Ty S0)} {t : Ty S0} (c : Comp O I Γ t) (ub : ℕ) :
    cdepthHide c ub = min (cdepth c) ub := rfl
private theorem e2eEDescHide_def {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t) (ub : ℕ) :
    e2eEDescHide (Pt := Pt) e ub = min (e2eEDescUB (Pt := Pt) e) ub := rfl
private theorem e2eCDescHide_def {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eOps ℓ P C K decT encT) I Γ t) (ub : ℕ) :
    e2eCDescHide (Pt := Pt) c ub = min (e2eCDescUB (Pt := Pt) c) ub := rfl

section SpqrSimBounds
set_option maxRecDepth 8192
attribute [local irreducible] edepthHide cdepthHide e2eEDescHide e2eCDescHide

variable {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
  {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T)

local notation "EOps" => e2eOps ℓ P C K decT encT
local notation "EDesc" => e2eEDescUB (Pt := Pt)
local notation "CDesc" => e2eCDescUB (Pt := Pt)
local notation "EHide" => e2eEDescHide (Pt := Pt)
local notation "CHide" => e2eCDescHide (Pt := Pt)
local notation "EB" => CryptoVerification.E2E.Costed.B
local notation "EBV256" => CryptoVerification.E2E.Costed.BV256

@[local simp] private theorem edepth_v0 {S0 O Γ t} : edepth (Expr.v0 (S := S0) (O := O) (Γ := Γ) (t := t)) = 0 := rfl
@[local simp] private theorem edepth_v1 {S0 O Γ t a} : edepth (Expr.v1 (S := S0) (O := O) (Γ := Γ) (t := t) (a := a)) = 0 := rfl
@[local simp] private theorem edepth_v2 {S0 O Γ t a b} : edepth (Expr.v2 (S := S0) (O := O) (Γ := Γ) (t := t) (a := a) (b := b)) = 0 := rfl
@[local simp] private theorem edepth_v3 {S0 O Γ t a b c} : edepth (Expr.v3 (S := S0) (O := O) (Γ := Γ) (t := t) (a := a) (b := b) (c := c)) = 0 := rfl
@[local simp] private theorem edepth_v4 {S0 O Γ t a b c d} : edepth (Expr.v4 (S := S0) (O := O) (Γ := Γ) (t := t) (a := a) (b := b) (c := c) (d := d)) = 0 := rfl
@[local simp] private theorem edepth_v5 {S0 O Γ t a b c d e} : edepth (Expr.v5 (S := S0) (O := O) (Γ := Γ) (t := t) (a := a) (b := b) (c := c) (d := d) (e := e)) = 0 := rfl
@[local simp] private theorem edepth_v6 {S0 O Γ t a b c d e f} : edepth (Expr.v6 (S := S0) (O := O) (Γ := Γ) (t := t) (a := a) (b := b) (c := c) (d := d) (e := e) (f := f)) = 0 := rfl

@[local simp] private theorem edesc_v0 {Γ t} : EDesc (Expr.v0 (O := EOps) (Γ := Γ) (t := t)) = 22 := rfl
@[local simp] private theorem edesc_v1 {Γ t a} : EDesc (Expr.v1 (O := EOps) (Γ := Γ) (t := t) (a := a)) = 22 := rfl
@[local simp] private theorem edesc_v2 {Γ t a b} : EDesc (Expr.v2 (O := EOps) (Γ := Γ) (t := t) (a := a) (b := b)) = 22 := rfl
@[local simp] private theorem edesc_v3 {Γ t a b c} : EDesc (Expr.v3 (O := EOps) (Γ := Γ) (t := t) (a := a) (b := b) (c := c)) = 22 := rfl
@[local simp] private theorem edesc_v4 {Γ t a b c d} : EDesc (Expr.v4 (O := EOps) (Γ := Γ) (t := t) (a := a) (b := b) (c := c) (d := d)) = 22 := rfl
@[local simp] private theorem edesc_v5 {Γ t a b c d e} : EDesc (Expr.v5 (O := EOps) (Γ := Γ) (t := t) (a := a) (b := b) (c := c) (d := d) (e := e)) = 22 := rfl
@[local simp] private theorem edesc_v6 {Γ t a b c d e f} : EDesc (Expr.v6 (O := EOps) (Γ := Γ) (t := t) (a := a) (b := b) (c := c) (d := d) (e := e) (f := f)) = 22 := rfl

@[local simp] private theorem edepth_e2ePureOp {Γ} (o : E2EPureOp) (a : Expr EOps Γ (o.dom ℓ)) :
    edepth (e2ePureOp o a) = edepth a := rfl
@[local simp] private theorem edesc_e2ePureOp {Γ} (o : E2EPureOp) (a : Expr EOps Γ (o.dom ℓ)) :
    EDesc (e2ePureOp o a) = (e2ePureOpDescBits o + 4) + EDesc a + 6 := rfl
@[local simp] private theorem edepth_e2eCryptoOp {Γ} (o : E2ECryptoOp) (a : Expr EOps Γ (o.dom ℓ)) :
    edepth (e2eCryptoOp o a) = edepth a := rfl
@[local simp] private theorem edesc_e2eCryptoOp {Γ} (o : E2ECryptoOp) (a : Expr EOps Γ (o.dom ℓ)) :
    EDesc (e2eCryptoOp o a) = 200 + EDesc a + 6 := rfl

@[local simp] private theorem cdepth_spqrNegotiateInitC {Γ} (a) :
    cdepth (spqrNegotiateInitC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I (Γ := Γ) a) = edepth a := rfl
@[local simp] private theorem cdesc_spqrNegotiateInitC {Γ} (a) :
    CDesc (spqrNegotiateInitC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I (Γ := Γ) a) = EDesc a + 212 := by
  simp [spqrNegotiateInitC]; omega
@[local simp] private theorem cdepth_spqrBraidSendC {Γ} (a) :
    cdepth (spqrBraidSendC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I (Γ := Γ) a) = edepth a := rfl
@[local simp] private theorem cdesc_spqrBraidSendC {Γ} (a) :
    CDesc (spqrBraidSendC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I (Γ := Γ) a) = EDesc a + 212 := by
  simp [spqrBraidSendC]; omega
@[local simp] private theorem cdepth_spqrBraidRecvC {Γ} (a) :
    cdepth (spqrBraidRecvC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I (Γ := Γ) a) = edepth a := rfl
@[local simp] private theorem cdesc_spqrBraidRecvC {Γ} (a) :
    CDesc (spqrBraidRecvC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I (Γ := Γ) a) = EDesc a + 212 := by
  simp [spqrBraidRecvC]; omega
@[local simp] private theorem cdepth_spqrChainFromVnC {Γ} (a) :
    cdepth (spqrChainFromVnC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I (Γ := Γ) a) = edepth a := rfl
@[local simp] private theorem cdesc_spqrChainFromVnC {Γ} (a) :
    CDesc (spqrChainFromVnC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I (Γ := Γ) a) = EDesc a + 212 := by
  simp [spqrChainFromVnC]; omega
@[local simp] private theorem cdepth_spqrChainAddEpochC {Γ} (a) :
    cdepth (spqrChainAddEpochC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I (Γ := Γ) a) = edepth a := rfl
@[local simp] private theorem cdesc_spqrChainAddEpochC {Γ} (a) :
    CDesc (spqrChainAddEpochC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I (Γ := Γ) a) = EDesc a + 212 := by
  simp [spqrChainAddEpochC]; omega
@[local simp] private theorem cdepth_spqrChainNextKeyC {Γ} (a) :
    cdepth (spqrChainNextKeyC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I (Γ := Γ) a) = edepth a := rfl
@[local simp] private theorem cdesc_spqrChainNextKeyC {Γ} (a) :
    CDesc (spqrChainNextKeyC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I (Γ := Γ) a) = EDesc a + 212 := by
  simp [spqrChainNextKeyC]; omega

attribute [local simp] spqrCatchAccT spqrVnT spqrParamsT spqrPrevEntryT spqrDirT
  spqrEpochLinkT spqrChainT spqrStatePartsT CryptoVerification.E2E.Costed.B
  CryptoVerification.E2E.Costed.U8 CryptoVerification.E2E.Costed.U32
  CryptoVerification.E2E.Costed.U64 CryptoVerification.E2E.Costed.BV256
  CryptoVerification.E2E.Costed.BV512

local macro "spqr_d" : tactic => `(tactic| ((try simp only [edepthHide_def, cdepthHide_def]); omega))
local macro "spqr_b" : tactic => `(tactic| ((try simp only [e2eEDescHide_def, e2eCDescHide_def]); omega))

@[local simp] private theorem edepth_clearLink {Γ} (lk : Expr EOps Γ spqrEpochLinkT) :
    edepth (clearLinkSendNextExpr lk) = edepthHide (clearLinkSendNextExpr lk) (edepth lk + 3) :=
  edepth_eq_hide (by simp [clearLinkSendNextExpr])
@[local simp] private theorem edesc_clearLink {Γ} (lk : Expr EOps Γ spqrEpochLinkT) :
    EDesc (clearLinkSendNextExpr lk) = EHide (clearLinkSendNextExpr lk) (EDesc lk + 500) :=
  edesc_eq_hide (by simp [clearLinkSendNextExpr])

@[local simp] private theorem cdepth_spqrChainSendKey {Γ} (ch : Expr EOps Γ spqrChainT) (ep : Expr EOps Γ U64) :
    cdepth (spqrChainSendKeyComp I ch ep) =
      cdepthHide (spqrChainSendKeyComp I ch ep) (edepth ch + edepth ep + 16) :=
  cdepth_eq_hide (by simp [spqrChainSendKeyComp, spqrEpochIdxExpr, linksClearSendPrefixExpr, listDropExpr, listGetExpr, listSetExpr]; spqr_d)
@[local simp] private theorem cdesc_spqrChainSendKey {Γ} (ch : Expr EOps Γ spqrChainT) (ep : Expr EOps Γ U64) :
    CDesc (spqrChainSendKeyComp I ch ep) =
      CHide (spqrChainSendKeyComp I ch ep) (EDesc ch + EDesc ep + 10000) :=
  cdesc_eq_hide (by simp [spqrChainSendKeyComp, spqrEpochIdxExpr, linksClearSendPrefixExpr, listDropExpr, listGetExpr, listSetExpr]; spqr_b)

@[local simp] private theorem edepth_spqrListRev {Γ} {t : Ty (e2eSig ℓ)} (cap : ℕ)
    (dflt : Expr EOps Γ t) (l : Expr EOps Γ (.list t)) :
    edepth (spqrListRevExpr cap dflt l) =
      edepthHide (spqrListRevExpr cap dflt l) (edepth dflt + edepth l + 8) :=
  edepth_eq_hide (by simp [spqrListRevExpr]; spqr_d)
@[local simp] private theorem edesc_spqrListRev {Γ} {t : Ty (e2eSig ℓ)} (cap : ℕ)
    (dflt : Expr EOps Γ t) (l : Expr EOps Γ (.list t)) :
    EDesc (spqrListRevExpr cap dflt l) =
      EHide (spqrListRevExpr cap dflt l) (EDesc dflt + EDesc l + e2eTyDescBits t + 6 * bits cap + 900) :=
  edesc_eq_hide (by simp [spqrListRevExpr]; spqr_b)

@[local simp] private theorem edepth_spqrPrevGet {Γ}
    (es : Expr EOps Γ (.list spqrPrevEntryT)) (tail : Expr EOps Γ (EB 35))
    (atIdx curCtr maxOoo : Expr EOps Γ U32) :
    edepth (spqrPrevGetExpr es tail atIdx curCtr maxOoo) =
      edepthHide (spqrPrevGetExpr es tail atIdx curCtr maxOoo)
        (edepth es + edepth tail + edepth atIdx + edepth curCtr + edepth maxOoo + 12) :=
  edepth_eq_hide (by simp [spqrPrevGetExpr, spqrPrevGetFuelExpr, listGetExpr, listSetExpr]; spqr_d)
@[local simp] private theorem edesc_spqrPrevGet {Γ}
    (es : Expr EOps Γ (.list spqrPrevEntryT)) (tail : Expr EOps Γ (EB 35))
    (atIdx curCtr maxOoo : Expr EOps Γ U32) :
    EDesc (spqrPrevGetExpr es tail atIdx curCtr maxOoo) =
      EHide (spqrPrevGetExpr es tail atIdx curCtr maxOoo)
        (EDesc es + EDesc tail + EDesc atIdx + EDesc curCtr + EDesc maxOoo + 4500) :=
  edesc_eq_hide (by simp [spqrPrevGetExpr, spqrPrevGetFuelExpr, listGetExpr, listSetExpr]; spqr_b)

@[local simp] private theorem edepth_spqrPrevGc {Γ}
    (es : Expr EOps Γ (.list spqrPrevEntryT)) (curKey maxOoo : Expr EOps Γ U32) (trim : Expr EOps Γ .nat) :
    edepth (spqrPrevGcExpr es curKey maxOoo trim) =
      edepthHide (spqrPrevGcExpr es curKey maxOoo trim)
        (edepth es + edepth curKey + edepth maxOoo + edepth trim + 14) :=
  edepth_eq_hide (by simp [spqrPrevGcExpr, spqrPrevGcFuelExpr]; spqr_d)
@[local simp] private theorem edesc_spqrPrevGc {Γ}
    (es : Expr EOps Γ (.list spqrPrevEntryT)) (curKey maxOoo : Expr EOps Γ U32) (trim : Expr EOps Γ .nat) :
    EDesc (spqrPrevGcExpr es curKey maxOoo trim) =
      EHide (spqrPrevGcExpr es curKey maxOoo trim)
        (EDesc es + EDesc curKey + EDesc maxOoo + EDesc trim + 5000) :=
  edesc_eq_hide (by simp [spqrPrevGcExpr, spqrPrevGcFuelExpr]; spqr_b)

@[local simp] private theorem cdepth_spqrKeyAdvance {Γ} (ctr0 : Expr EOps Γ U32)
    (next0 : Expr EOps Γ (EB 32)) (es0 : Expr EOps Γ (.list spqrPrevEntryT))
    (atIdx maxOoo : Expr EOps Γ U32) :
    cdepth (spqrKeyAdvanceComp I ctr0 next0 es0 atIdx maxOoo) =
      cdepthHide (spqrKeyAdvanceComp I ctr0 next0 es0 atIdx maxOoo)
        (edepth ctr0 + edepth next0 + edepth es0 + edepth atIdx + edepth maxOoo + 14) :=
  cdepth_eq_hide (by simp [spqrKeyAdvanceComp, spqrKeyAdvanceFuelComp, spqrKeyAdvanceStep]; spqr_d)
@[local simp] private theorem cdesc_spqrKeyAdvance {Γ} (ctr0 : Expr EOps Γ U32)
    (next0 : Expr EOps Γ (EB 32)) (es0 : Expr EOps Γ (.list spqrPrevEntryT))
    (atIdx maxOoo : Expr EOps Γ U32) :
    CDesc (spqrKeyAdvanceComp I ctr0 next0 es0 atIdx maxOoo) =
      CHide (spqrKeyAdvanceComp I ctr0 next0 es0 atIdx maxOoo)
        (EDesc ctr0 + EDesc next0 + EDesc es0 + EDesc atIdx + EDesc maxOoo + 6000) :=
  cdesc_eq_hide (by simp [spqrKeyAdvanceComp, spqrKeyAdvanceFuelComp, spqrKeyAdvanceStep]; spqr_b)

@[local simp] private theorem cdepth_spqrDirKey {Γ} (rd : Expr EOps Γ spqrDirT)
    (atIdx maxJ maxOoo : Expr EOps Γ U32) (trim : Expr EOps Γ .nat) :
    cdepth (spqrDirKeyComp I rd atIdx maxJ maxOoo trim) =
      cdepthHide (spqrDirKeyComp I rd atIdx maxJ maxOoo trim)
        (edepth rd + edepth atIdx + edepth maxJ + edepth maxOoo + edepth trim + 22) :=
  cdepth_eq_hide (by simp [spqrDirKeyComp, spqrDirKeyFwdComp]; spqr_d)
@[local simp] private theorem cdesc_spqrDirKey {Γ} (rd : Expr EOps Γ spqrDirT)
    (atIdx maxJ maxOoo : Expr EOps Γ U32) (trim : Expr EOps Γ .nat) :
    CDesc (spqrDirKeyComp I rd atIdx maxJ maxOoo trim) =
      CHide (spqrDirKeyComp I rd atIdx maxJ maxOoo trim)
        (EDesc rd + EDesc atIdx + EDesc maxJ + EDesc maxOoo + EDesc trim + 20000) :=
  cdesc_eq_hide (by simp [spqrDirKeyComp, spqrDirKeyFwdComp]; spqr_b)

@[local simp] private theorem cdepth_spqrChainRecvKey {Γ} (ch : Expr EOps Γ spqrChainT)
    (ep : Expr EOps Γ U64) (idx : Expr EOps Γ U32) :
    cdepth (spqrChainRecvKeyComp I ch ep idx) =
      cdepthHide (spqrChainRecvKeyComp I ch ep idx) (edepth ch + edepth ep + edepth idx + 32) :=
  cdepth_eq_hide (by simp [spqrChainRecvKeyComp, spqrEpochIdxExpr, listGetExpr, listSetExpr]; spqr_d)
@[local simp] private theorem cdesc_spqrChainRecvKey {Γ} (ch : Expr EOps Γ spqrChainT)
    (ep : Expr EOps Γ U64) (idx : Expr EOps Γ U32) :
    CDesc (spqrChainRecvKeyComp I ch ep idx) =
      CHide (spqrChainRecvKeyComp I ch ep idx) (EDesc ch + EDesc ep + EDesc idx + 28000) :=
  cdesc_eq_hide (by simp [spqrChainRecvKeyComp, spqrEpochIdxExpr, listGetExpr, listSetExpr]; spqr_b)

@[local simp] private theorem cdepth_spqrResolveChain {Γ}
    (vn? : Expr EOps Γ (.opt spqrVnT)) (ch? : Expr EOps Γ (.opt spqrChainT)) :
    cdepth (spqrResolveChainComp I vn? ch?) =
      cdepthHide (spqrResolveChainComp I vn? ch?) (edepth vn? + edepth ch? + 2) :=
  cdepth_eq_hide (by simp [spqrResolveChainComp]; spqr_d)
@[local simp] private theorem cdesc_spqrResolveChain {Γ}
    (vn? : Expr EOps Γ (.opt spqrVnT)) (ch? : Expr EOps Γ (.opt spqrChainT)) :
    CDesc (spqrResolveChainComp I vn? ch?) =
      CHide (spqrResolveChainComp I vn? ch?) (EDesc vn? + EDesc ch? + 600) :=
  cdesc_eq_hide (by simp [spqrResolveChainComp]; spqr_b)

@[local simp] private theorem cdepth_spqrAddEpochOpt {Γ} (ch : Expr EOps Γ spqrChainT)
    (epSec? : Expr EOps Γ (.opt (.prod U64 EBV256))) :
    cdepth (spqrAddEpochOptComp I ch epSec?) =
      cdepthHide (spqrAddEpochOptComp I ch epSec?) (edepth ch + edepth epSec? + 4) :=
  cdepth_eq_hide (by simp [spqrAddEpochOptComp]; spqr_d)
@[local simp] private theorem cdesc_spqrAddEpochOpt {Γ} (ch : Expr EOps Γ spqrChainT)
    (epSec? : Expr EOps Γ (.opt (.prod U64 EBV256))) :
    CDesc (spqrAddEpochOptComp I ch epSec?) =
      CHide (spqrAddEpochOptComp I ch epSec?) (EDesc ch + EDesc epSec? + 600) :=
  cdesc_eq_hide (by simp [spqrAddEpochOptComp])

@[local simp] private theorem cdepth_spqrRunSendChain {Γ}
    (vn? : Expr EOps Γ (.opt spqrVnT)) (ch? : Expr EOps Γ (.opt spqrChainT))
    (epSec? : Expr EOps Γ (.opt (.prod U64 EBV256))) (msgEp : Expr EOps Γ U64) :
    cdepth (spqrRunSendChainComp I vn? ch? epSec? msgEp) =
      cdepthHide (spqrRunSendChainComp I vn? ch? epSec? msgEp)
        (edepth vn? + edepth ch? + edepth epSec? + edepth msgEp + 21) :=
  cdepth_eq_hide (by simp [spqrRunSendChainComp]; spqr_d)
@[local simp] private theorem cdesc_spqrRunSendChain {Γ}
    (vn? : Expr EOps Γ (.opt spqrVnT)) (ch? : Expr EOps Γ (.opt spqrChainT))
    (epSec? : Expr EOps Γ (.opt (.prod U64 EBV256))) (msgEp : Expr EOps Γ U64) :
    CDesc (spqrRunSendChainComp I vn? ch? epSec? msgEp) =
      CHide (spqrRunSendChainComp I vn? ch? epSec? msgEp)
        (EDesc vn? + EDesc ch? + EDesc epSec? + EDesc msgEp + 13000) :=
  cdesc_eq_hide (by simp [spqrRunSendChainComp]; spqr_b)

private theorem spqrSendComp_ub {Γ}
    (e : Expr EOps Γ (.prod (EB 32) CryptoVerification.E2E.Costed.BV512)) :
    cdepth (spqrSendComp I e) ≤ edepth e + 28 ∧ CDesc (spqrSendComp I e) ≤ EDesc e + 18000 :=
  ⟨by simp [spqrSendComp]; spqr_d, by simp [spqrSendComp]; spqr_b⟩

@[local simp] private theorem cdepth_spqrRecvGreater {Γ}
    (parts : Expr EOps Γ spqrStatePartsT) (msgIdx : Expr EOps Γ U32) :
    cdepth (spqrRecvGreaterComp I parts msgIdx) =
      cdepthHide (spqrRecvGreaterComp I parts msgIdx) (edepth parts + edepth msgIdx + 35) :=
  cdepth_eq_hide (by simp [spqrRecvGreaterComp]; spqr_d)
@[local simp] private theorem cdesc_spqrRecvGreater {Γ}
    (parts : Expr EOps Γ spqrStatePartsT) (msgIdx : Expr EOps Γ U32) :
    CDesc (spqrRecvGreaterComp I parts msgIdx) =
      CHide (spqrRecvGreaterComp I parts msgIdx) (EDesc parts + EDesc msgIdx + 30000) :=
  cdesc_eq_hide (by simp [spqrRecvGreaterComp]; spqr_b)

@[local simp] private theorem cdepth_spqrRecvPrepState {Γ} (parts : Expr EOps Γ spqrStatePartsT)
    (msgVer curVer : Expr EOps Γ U8) (stillNeg : Expr EOps Γ .bool) :
    cdepth (spqrRecvPrepStateComp I parts msgVer curVer stillNeg) =
      cdepthHide (spqrRecvPrepStateComp I parts msgVer curVer stillNeg)
        (edepth parts + edepth msgVer + edepth curVer + edepth stillNeg + 7) :=
  cdepth_eq_hide (by simp [spqrRecvPrepStateComp]; spqr_d)
@[local simp] private theorem cdesc_spqrRecvPrepState {Γ} (parts : Expr EOps Γ spqrStatePartsT)
    (msgVer curVer : Expr EOps Γ U8) (stillNeg : Expr EOps Γ .bool) :
    CDesc (spqrRecvPrepStateComp I parts msgVer curVer stillNeg) =
      CHide (spqrRecvPrepStateComp I parts msgVer curVer stillNeg)
        (EDesc parts + EDesc msgVer + EDesc curVer + EDesc stillNeg + 3500) :=
  cdesc_eq_hide (by simp [spqrRecvPrepStateComp]; spqr_b)

@[local simp] private theorem cdepth_spqrRunRecvChain {Γ}
    (vn? : Expr EOps Γ (.opt spqrVnT)) (ch? : Expr EOps Γ (.opt spqrChainT))
    (epSec? : Expr EOps Γ (.opt (.prod U64 EBV256))) (msgEp : Expr EOps Γ U64)
    (msgIdx : Expr EOps Γ U32) :
    cdepth (spqrRunRecvChainComp I vn? ch? epSec? msgEp msgIdx) =
      cdepthHide (spqrRunRecvChainComp I vn? ch? epSec? msgEp msgIdx)
        (edepth vn? + edepth ch? + edepth epSec? + edepth msgEp + edepth msgIdx + 37) :=
  cdepth_eq_hide (by simp [spqrRunRecvChainComp]; spqr_d)
@[local simp] private theorem cdesc_spqrRunRecvChain {Γ}
    (vn? : Expr EOps Γ (.opt spqrVnT)) (ch? : Expr EOps Γ (.opt spqrChainT))
    (epSec? : Expr EOps Γ (.opt (.prod U64 EBV256))) (msgEp : Expr EOps Γ U64)
    (msgIdx : Expr EOps Γ U32) :
    CDesc (spqrRunRecvChainComp I vn? ch? epSec? msgEp msgIdx) =
      CHide (spqrRunRecvChainComp I vn? ch? epSec? msgEp msgIdx)
        (EDesc vn? + EDesc ch? + EDesc epSec? + EDesc msgEp + EDesc msgIdx + 31000) :=
  cdesc_eq_hide (by simp [spqrRunRecvChainComp]; spqr_b)

@[local simp] private theorem cdepth_spqrRecvV1Body {Γ} (stP : Expr EOps Γ spqrStatePartsT)
    (msgEp : Expr EOps Γ U64) (msgIdx : Expr EOps Γ U32) (msgRem : Expr EOps Γ (EB 32)) :
    cdepth (spqrRecvV1BodyComp I stP msgEp msgIdx msgRem) =
      cdepthHide (spqrRecvV1BodyComp I stP msgEp msgIdx msgRem)
        (edepth stP + edepth msgEp + edepth msgIdx + edepth msgRem + 44) :=
  cdepth_eq_hide (by simp [spqrRecvV1BodyComp]; spqr_d)
@[local simp] private theorem cdesc_spqrRecvV1Body {Γ} (stP : Expr EOps Γ spqrStatePartsT)
    (msgEp : Expr EOps Γ U64) (msgIdx : Expr EOps Γ U32) (msgRem : Expr EOps Γ (EB 32)) :
    CDesc (spqrRecvV1BodyComp I stP msgEp msgIdx msgRem) =
      CHide (spqrRecvV1BodyComp I stP msgEp msgIdx msgRem)
        (EDesc stP + EDesc msgEp + EDesc msgIdx + EDesc msgRem + 34000) :=
  cdesc_eq_hide (by simp [spqrRecvV1BodyComp]; spqr_b)

private theorem spqrRecvComp_ub {Γ} (e : Expr EOps Γ (.prod (EB 32) (EB 32))) :
    cdepth (spqrRecvComp I e) ≤ edepth e + 55 ∧ CDesc (spqrRecvComp I e) ≤ EDesc e + 75000 :=
  ⟨by simp [spqrRecvComp]; spqr_d, by simp [spqrRecvComp]; spqr_b⟩

end SpqrSimBounds

section Fig8Priv
variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "FDesc" => atomicFig8OpDescBits (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
  (encPt := encPt) (encT := encT) (lam := lam)

@[local simp] private theorem fdesc_opPure {Γ : List (Ty ASig)} (o : AtomicPureOp)
    (a : Expr FOps Γ (o.dom ℓ Pt)) :
    atomicExprDescBits FDesc (opPure ℓ Pt C Dh encPt encT lam o a) =
      (atomicPureOpDescBits o + 4) + atomicExprDescBits FDesc a + 6 := rfl
@[local simp] private theorem fdesc_opPtEncPk {Γ : List (Ty ASig)} (a : Expr FOps Γ PtT) :
    atomicExprDescBits FDesc (opPtEncPk ℓ Pt C Dh encPt encT lam a) =
      13 + atomicExprDescBits FDesc a + 6 := rfl
@[local simp] private theorem fdesc_opSym {Γ : List (Ty ASig)} (o : AtomicSymOp)
    (a : Expr FOps Γ (o.dom ℓ Pt)) :
    atomicExprDescBits FDesc (opSym ℓ Pt C Dh encPt encT lam o a) =
      (atomicSymOpDescBits o + 5) + atomicExprDescBits FDesc a + 6 := rfl
@[local simp] private theorem fdesc_opGrp {Γ : List (Ty ASig)} (o : AtomicGroupOp)
    (a : Expr FOps Γ (o.dom ℓ Pt)) :
    atomicExprDescBits FDesc (opGrp ℓ Pt C Dh encPt encT lam o a) =
      11 + atomicExprDescBits FDesc a + 6 := rfl
@[local simp] private theorem pdesc_u8Lit (x : BitVec 8) : atomicPureOpDescBits (.u8Lit x) = 16 := rfl
@[local simp] private theorem pdesc_u32Lit (x : BitVec 32) : atomicPureOpDescBits (.u32Lit x) = 40 := rfl
@[local simp] private theorem pdesc_u64Lit (x : BitVec 64) : atomicPureOpDescBits (.u64Lit x) = 72 := rfl
@[local simp] private theorem pdesc_bv256Lit (x : BitVec 256) : atomicPureOpDescBits (.bv256Lit x) = 264 := rfl
@[local simp] private theorem pdesc_bytesLit (w : ℕ+) (v : Bytes) :
    atomicPureOpDescBits (.bytesLit w v) = 8 * v.length + 2 * bits v.length + 2 * bits (w : ℕ) + 8 := rfl
@[local simp] private theorem pdesc_pbytesLit (w : ℕ+) (v : SignalPqxdh.Bytes) :
    atomicPureOpDescBits (.pbytesLit w v) = 8 * v.length + 2 * bits v.length + 2 * bits (w : ℕ) + 8 := rfl

private theorem pkLitExpr_descBits_le {Γ : List (Ty ASig)} (pk : PublicKey) :
    atomicExprDescBits FDesc (pkLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) pk) ≤ 350 := by
  have hlen : (vecU8 pk.bytes).length = 32 := by simp [vecU8, toU8]
  simp only [pkLitExpr, atomicExprDescBits, atomicPureOpDescBits, fdesc_opPure, pdesc_pbytesLit,
    hlen, bc32, bp32]; omega

private theorem appAux_descBits_le {Γ : List (Ty ASig)} {a b : Ty ASig}
    (f : Expr FOps [a, .prod IdKey IdKey] b) (arg : Expr FOps Γ a) (vAux : Var Γ (.prod IdKey IdKey)) :
    atomicExprDescBits FDesc (appAux ℓ Pt C Dh encPt encT lam f arg vAux) ≤
      atomicExprDescBits FDesc arg + (varIdx vAux + 1) * atomicExprDescBits FDesc f + 6 := by
  dsimp only [appAux, atomicExprDescBits]
  refine Nat.add_le_add_right (Nat.add_le_add_left
    (rename_descBits_le_mul FDesc (varIdx vAux) _ f fun _ v => ?_) _) 6
  cases v with
  | zero => exact Nat.zero_le _
  | succ w => cases w with
    | zero => change varIdx vAux + 1 ≤ 0 + 1 + varIdx vAux; omega
    | succ z => nomatch z

private theorem aeadEncExpr_descBits_le :
    atomicExprDescBits FDesc (aeadEncExpr ℓ Pt C Dh encPt encT lam) ≤ 2100 := by
  have hpk := pkLitExpr_descBits_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam)
    (Γ := [.prod BV256 (.prod BV256 (.prod BV128 U32)),
           .prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) PlainT), .prod IdKey IdKey]) dummyKey
  simp only [aeadEncExpr, atomicExprDescBits, atomicSymOpDescBits, atomicPureOpDescBits,
    fdesc_opPure, fdesc_opPtEncPk, fdesc_opSym, pdesc_u8Lit, pdesc_u32Lit,
    varIdx, Nat.reduceAdd, bc0, bc1, bc2, bc8, bc32, bp8, bp32]; omega

end Fig8Priv

end PrivateInfra

public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

theorem small_bits_bounds :
    bits 0 = 1 ∧ bits 1 = 1 ∧ bits 2 = 2 ∧ bits 3 = 2 ∧ bits 4 = 3 ∧ bits 5 = 3 ∧
    bits 6 = 3 ∧ bits 8 = 4 ∧ bits 10 = 4 ∧ bits 16 = 5 ∧ bits 32 = 6 ∧
    bits ((32 : ℕ+) : ℕ) = 6 ∧ bits 64 = 7 ∧ bits 96 = 7 ∧ bits 128 = 8 ∧
    bits 2000 = 11 ∧ bits 25000 = 15 ∧ bits (2 ^ 32) = 33 :=
  ⟨bc0, bc1, bc2, bc3, bc4, bc5, bc6, bc8, bc10, bc16, bc32, bc32,
   bc64, bc96, bc128, bc2000, bc25000, bc232⟩

theorem bits_mul_le_add {k a b : ℕ} (_ha : 1 ≤ a) (ha2 : a ≤ 2 ^ k) :
    bits (a * b) ≤ k + bits b := by
  by_cases hb0 : b = 0
  · subst hb0; rw [Nat.mul_zero, bits_zero]; omega
  · have hlt : a * b < 2 ^ (k + bits b) :=
      calc a * b ≤ 2 ^ k * b := Nat.mul_le_mul_right b ha2
        _ < 2 ^ k * 2 ^ bits b := Nat.mul_lt_mul_of_pos_left (lt_two_pow_bits b) (Nat.two_pow_pos k)
        _ = 2 ^ (k + bits b) := (Nat.pow_add 2 k (bits b)).symm
    exact bits_le_of_lt_pow (by unfold bits; omega) hlt

theorem bits_clampB_le_budget (L qep : ℕ) :
    bits (2 ^ 32 + L + 2) ≤ 34 + bits (ratchetCostBudget L (qep + 1) + (qep + 1)) := by
  have hbud := L_le_ratchetCostBudget L qep
  calc bits (2 ^ 32 + L + 2)
      ≤ bits (2 ^ 33 * (ratchetCostBudget L (qep + 1) + (qep + 1))) := bits_mono (by omega)
    _ ≤ 33 + bits (ratchetCostBudget L (qep + 1) + (qep + 1)) := bits_mul_le_add (by omega) le_rfl
    _ ≤ 34 + bits (ratchetCostBudget L (qep + 1) + (qep + 1)) := by omega

theorem bits_skipB_le_budget (L qep : ℕ) :
    bits (25000 * L) ≤ 15 + bits (ratchetCostBudget L (qep + 1) + (qep + 1)) := by
  have hbud := L_le_ratchetCostBudget L qep
  calc bits (25000 * L)
      ≤ bits (25000 * (ratchetCostBudget L (qep + 1) + (qep + 1))) :=
        bits_mono (Nat.mul_le_mul_left 25000 (by omega))
    _ ≤ 15 + bits (ratchetCostBudget L (qep + 1) + (qep + 1)) :=
        bits_mul_le_add (by omega) (show 25000 ≤ 2 ^ 15 by omega)

theorem bits_L_le_budget (L qep : ℕ) :
    bits L ≤ bits (ratchetCostBudget L (qep + 1) + (qep + 1)) := by
  have hbud := L_le_ratchetCostBudget L qep; exact bits_mono (by omega)

theorem bits_qep1_le_budget (L qep : ℕ) :
    bits (qep + 1) ≤ bits (ratchetCostBudget L (qep + 1) + (qep + 1)) :=
  bits_mono (by omega)

theorem bits_add_le (n : ℕ) : ∀ (k : ℕ), bits (n + k) ≤ bits n + k :=
  bits_add_le_aux n

theorem renComp_descBits_eq {ℓ : ℕ} {Pt : Type} {O' : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T}
    (opB : O'.Op → ℕ) (sB : I'.smp.Samp → ℕ) (qB : I'.Tag → ℕ)
    {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O' I' Γ₁ t)
    (hf : ∀ {u} (v : Var Γ₁ u), varIdx (f v) = varIdx v) :
    atomicCompDescBits opB sB qB (renComp f c) = atomicCompDescBits opB sB qB c := by
  induction c generalizing Γ₂ with
  | ret e | sample _ e | query _ e =>
    simp only [renComp, atomicCompDescBits, renExpr_descBits_eq opB f e hf]
  | bind _ _ hc hk =>
    simp only [renComp, atomicCompDescBits, hc f hf, hk (liftRen f) (liftRen_varIdx hf)]
  | ite b _ _ hc hd =>
    simp only [renComp, atomicCompDescBits, renExpr_descBits_eq opB f b hf, hc f hf, hd f hf]
  | caseOpt e _ _ hn hs =>
    simp only [renComp, atomicCompDescBits, renExpr_descBits_eq opB f e hf,
      hn f hf, hs (liftRen f) (liftRen_varIdx hf)]
  | caseSum e _ _ hl hr =>
    simp only [renComp, atomicCompDescBits, renExpr_descBits_eq opB f e hf,
      hl (liftRen f) (liftRen_varIdx hf), hr (liftRen f) (liftRen_varIdx hf)]
  | iter _ e _ hb | findM _ e _ hb | anyM _ e _ hb | mapM _ e _ hb =>
    simp only [renComp, atomicCompDescBits, renExpr_descBits_eq opB f e hf,
      hb (liftRen f) (liftRen_varIdx hf)]
  | consumeFirstM _ l _ mk hp =>
    simp only [renComp, atomicCompDescBits, renExpr_descBits_eq opB f l hf,
      hp (liftRen f) (liftRen_varIdx hf), renExpr_descBits_eq opB (liftRen f) mk (liftRen_varIdx hf)]
  | foldM _ l z _ hg =>
    simp only [renComp, atomicCompDescBits, renExpr_descBits_eq opB f l hf,
      renExpr_descBits_eq opB f z hf, hg (liftRen (liftRen f)) (liftRen_varIdx (liftRen_varIdx hf))]

@[simp] theorem wk1Comp_descBits_eq {ℓ : ℕ} {Pt : Type} {O' : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T}
    (opB : O'.Op → ℕ) (sB : I'.smp.Samp → ℕ) (qB : I'.Tag → ℕ)
    {a b : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))} (c : Comp O' I' [a] b) :
    atomicCompDescBits opB sB qB (wk1Comp (Γ := Γ) c) = atomicCompDescBits opB sB qB c :=
  renComp_descBits_eq opB sB qB wk1Ren c fun {_} v => by cases v with | zero => rfl | succ w => nomatch w

theorem spqrSendAtomicC_descBits_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T)
    (sB : I'.smp.Samp → ℕ) (qB : I'.Tag → ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod (B 32) BV512)) :
    atomicCompDescBits atomicSessionOpDescBits sB qB
      (spqrSendAtomicC I' inpE) ≤
      atomicExprDescBits atomicSessionOpDescBits inpE + 25000 := by
  let v0E : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
      [.prod (CryptoVerification.E2E.Costed.B 32) CryptoVerification.E2E.Costed.BV512]
      (.prod (CryptoVerification.E2E.Costed.B 32) CryptoVerification.E2E.Costed.BV512) := .v0
  have hub := spqrSendComp_ub (Pt := Pt) (P := zeroPqxdhPrims) (C := C) (K := K)
    (decT := decT) (encT := encT) (emptyE2EIface I') v0E
  have hd0 : edepth v0E = 0 := rfl; have he0 : e2eEDescUB (Pt := Pt) v0E = 22 := rfl
  have hlift := liftCompEmpty_descBits_le (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) sB qB
    (Computational.Proofs.E2E.Dsl.SpqrSimSend.spqrSendComp (P := zeroPqxdhPrims) (C := C) (K := K)
      (decT := decT) (encT := encT) (emptyE2EIface I') v0E)
    (by dsimp only [List.length_cons, List.length_nil]; omega)
  dsimp only [v0E] at hub hlift hd0 he0
  dsimp only [spqrSendAtomicC, atomicCompDescBits]; rw [wk1Comp_descBits_eq]; omega

theorem spqrRecvAtomicC_descBits_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T)
    (sB : I'.smp.Samp → ℕ) (qB : I'.Tag → ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod (B 32) (B 32))) :
    atomicCompDescBits atomicSessionOpDescBits sB qB
      (spqrRecvAtomicC I' inpE) ≤
      atomicExprDescBits atomicSessionOpDescBits inpE + 90000 := by
  let v0E : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
      [.prod (CryptoVerification.E2E.Costed.B 32) (CryptoVerification.E2E.Costed.B 32)]
      (.prod (CryptoVerification.E2E.Costed.B 32) (CryptoVerification.E2E.Costed.B 32)) := .v0
  have hub := spqrRecvComp_ub (Pt := Pt) (P := zeroPqxdhPrims) (C := C) (K := K)
    (decT := decT) (encT := encT) (emptyE2EIface I') v0E
  have hd0 : edepth v0E = 0 := rfl; have he0 : e2eEDescUB (Pt := Pt) v0E = 22 := rfl
  have hlift := liftCompEmpty_descBits_le (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) sB qB
    (Computational.Proofs.E2E.Dsl.SpqrSimRecv.spqrRecvComp (P := zeroPqxdhPrims) (C := C) (K := K)
      (decT := decT) (encT := encT) (emptyE2EIface I') v0E)
    (by dsimp only [List.length_cons, List.length_nil]; omega)
  dsimp only [v0E] at hub hlift hd0 he0
  dsimp only [spqrRecvAtomicC, atomicCompDescBits]; rw [wk1Comp_descBits_eq]; omega

section Fig8DescBits

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "FDesc" => atomicFig8OpDescBits (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
  (encPt := encPt) (encT := encT) (lam := lam)

theorem lPubOfExpr_descBits_le {Γ : List (Ty ASig)} (cV : Expr FOps Γ wireSaltCtT) :
    atomicExprDescBits FDesc (lPubOfExpr ℓ Pt C Dh encPt encT lam cV) ≤
      atomicExprDescBits FDesc cV + 400 := by
  simp only [lPubOfExpr, lpubT, B, U32, BV256, atomicExprDescBits, atomicTyDescBits,
    atomicSortDescBits, atomicPureOpDescBits, fdesc_opPure, pdesc_bytesLit,
    varIdx, Nat.reduceAdd, List.length_replicate, List.length_nil, bc0, bc1, bc8, bc32, bp8, bp32]; omega

theorem chainGenExpr_descBits_le {Γ : List (Ty ASig)} (ck : Expr FOps Γ BV256) :
    atomicExprDescBits FDesc (chainGenExpr ℓ Pt C Dh encPt encT lam ck) ≤
      atomicExprDescBits FDesc ck + 200 := by
  simp only [chainGenExpr, atomicExprDescBits, atomicSymOpDescBits, atomicPureOpDescBits,
    fdesc_opPure, fdesc_opSym, pdesc_bytesLit,
    varIdx, Nat.reduceAdd, List.length_cons, List.length_nil, bc0, bc1, bc32, bp1, bp32]; omega

theorem unitsPowExpr_descBits_le :
    ∀ (k : ℕ) {Γ : List (Ty ASig)},
      atomicExprDescBits FDesc (unitsPowExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) k) ≤
        k * k + 40 * k + 30
  | 0, _ => by simp only [unitsPowExpr, atomicExprDescBits, atomicTyDescBits]; omega
  | k + 1, Γ => by
    have ih := unitsPowExpr_descBits_le k (Γ := Γ)
    have hpow : bits (2 ^ (k + 1)) ≤ k + 2 :=
      bits_le_of_lt_pow (by omega) (Nat.pow_lt_pow_right (by omega) (by omega))
    have hsq : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
    simp only [unitsPowExpr, atomicExprDescBits, varIdx, bc0]; omega

theorem fsSendExpr_descBits_le :
    atomicExprDescBits FDesc (fsSendExpr ℓ Pt C Dh encPt encT lam) ≤ 7500 := by
  have hcg := chainGenExpr_descBits_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam)
    (Γ := [.prod fsSendStT (.prod fig8HdrT (.prod lpubT PlainT)), .prod IdKey IdKey])
    (.fst (.fst (.var .zero)))
  have hae := aeadEncExpr_descBits_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam)
  let vArg1 : Expr FOps [.prod BV256 BV256, .prod fsSendStT (.prod fig8HdrT (.prod lpubT PlainT)),
    .prod IdKey IdKey] _ := Expr.var (.succ .zero)
  let encArg := Expr.pair (.snd (.var .zero))
    (.pair (.pair (.pair (Expr.add (.snd (.fst vArg1)) (.nat 1)) (.fst (.snd vArg1)))
      (.fst (.snd (.snd vArg1)))) (.snd (.snd (.snd vArg1))))
  have happ := appAux_descBits_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) (aeadEncExpr ℓ Pt C Dh encPt encT lam) encArg (.succ (.succ .zero))
  simp only [encArg, vArg1, atomicExprDescBits, varIdx, Nat.reduceAdd, bc0, bc1] at hcg happ
  dsimp only [fsSendExpr]; simp only [atomicExprDescBits, varIdx, Nat.reduceAdd, bc0, bc1]; omega

theorem fsRecvExpr_descBits_tight (B0 Bmax : ℕ) :
    atomicExprDescBits FDesc (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 Bmax) ≤
      6 * bits B0 + 4 * bits Bmax + 5605 := by
  let inT : Ty ASig := .prod fsRecvStT (.prod fig8HdrT lctT)
  let Γ₀ : List (Ty ASig) := [inT, .prod IdKey IdKey]
  let Γ₁ : List (Ty ASig) := [lpubT, inT, .prod IdKey IdKey]
  have hlpub := lPubOfExpr_descBits_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) (Γ := Γ₀) (.snd (.snd (.snd (.var .zero))))
  have hpow := unitsPowExpr_descBits_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) 15 (Γ := Γ₁)
  have hcg1 := chainGenExpr_descBits_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) (Γ := .unit :: fsRecvStT :: Γ₁) (.fst (.var (.succ .zero)))
  have hcg2 := chainGenExpr_descBits_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) (Γ := fsRecvStT :: Γ₁) (.fst (.var .zero))
  have hdk : dummyKey.bytes.toList.length = 32 := rfl
  dsimp only [fsRecvExpr, appAux, aeadDecExpr, pkLitExpr, optBytesEqExpr, Expr.renameM,
    ReductionDsl.liftRen, atomicFig8Ops, ReductionDsl.atomicFsOps,
    ReductionDsl.atomicGroupOps, ReductionDsl.Ops.sum,
    ReductionDsl.atomicPureOps, ReductionDsl.atomicPtEncOps,
    ReductionDsl.atomicSymOps, wireSaltCtT, U64, BV128,
    Sum.elim_inl, Sum.elim_inr, AtomicPureOp.dom, AtomicSymOp.dom, opPure, opPtEncPk, opSym]
    at hlpub hpow hcg1 hcg2 ⊢
  simp only [inT, Γ₀, Γ₁, hdk, fsRecvStT, lpubT, PlainT, B, U32, BV256, vecU8, toU8,
    atomicExprDescBits, atomicFig8OpDescBits, atomicTyDescBits, atomicSortDescBits,
    atomicSymOpDescBits, atomicPureOpDescBits, List.length_map, Vector.length_toList,
    List.length_replicate, List.length_nil, varIdx, Nat.reduceAdd,
    bc0, bc1, bc2, bc3, bc4, bc5, bc6, bc7, bc8, bc32, bp8, bp32, bmfj] at hlpub hpow hcg1 hcg2 ⊢
  omega

theorem fsRecvExpr_descBits_le (B0 Bmax : ℕ) :
    atomicExprDescBits FDesc (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 Bmax) ≤
      6 * bits B0 + 4 * bits Bmax + 16000 :=
  (fsRecvExpr_descBits_tight B0 Bmax).trans (by omega)

theorem ckaInitAExpr_descBits_le :
    atomicExprDescBits FDesc (ckaInitAExpr ℓ Pt C Dh encPt encT lam) ≤ 80 := by
  simp only [ckaInitAExpr, BV256, atomicExprDescBits, atomicTyDescBits, atomicSortDescBits,
    fdesc_opGrp, varIdx, bc0]; omega

theorem ckaSendExpr_descBits_le :
    atomicExprDescBits FDesc (ckaSendExpr ℓ Pt C Dh encPt encT lam) ≤ 300 := by
  simp only [ckaSendExpr, PtT, BV256, atomicExprDescBits, atomicTyDescBits, atomicSortDescBits,
    fdesc_opGrp, varIdx, Nat.reduceAdd, bc0, bc1]; omega

theorem ckaRecvExpr_descBits_le :
    atomicExprDescBits FDesc (ckaRecvExpr ℓ Pt C Dh encPt encT lam) ≤ 200 := by
  simp only [ckaRecvExpr, PtT, BV256, atomicExprDescBits, atomicTyDescBits, atomicSortDescBits,
    fdesc_opGrp, varIdx, Nat.reduceAdd, bc0, bc1]; omega

theorem prngUpExpr_descBits_le :
    atomicExprDescBits FDesc (prngUpExpr ℓ Pt C Dh encPt encT lam) ≤ 80 := by
  simp only [prngUpExpr, atomicExprDescBits, fdesc_opGrp, varIdx, bc0]; omega

theorem lamIExpr_descBits_le :
    atomicExprDescBits FDesc (lamIExpr ℓ Pt C Dh encPt encT lam) ≤ 40 := by
  simp only [lamIExpr, atomicExprDescBits, fdesc_opGrp]; omega

theorem defaultEExpr_descBits_le :
    atomicExprDescBits FDesc (defaultEExpr ℓ Pt C Dh encPt encT lam) ≤ 450 := by
  simp only [defaultEExpr, atomicExprDescBits, fdesc_opPure, pdesc_bytesLit, pdesc_u64Lit,
    pdesc_bv256Lit, List.length_nil, bc0, bc32, bp32]; omega

end Fig8DescBits

end

end Computational.Proofs.Game.PromotedCostedReds.SimFig8SpqrDesc
