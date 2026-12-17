/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.CostWBounds -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.SizeWSimp -- proof-setup: allow-public-import
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Shared Weighted Step-Cost (`compCostW`) and AST-Size (`compSizeW`) SM Engine Bounds

Provides reusable weighted step-cost and AST-size bounds for the SM Construction engine helpers
shared across `BucketFSAuthCostA`, `BucketFSAuthCostB`, `BucketPRNGProgBounds`, and Stage-2
reduction bound files.
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.SessionCostedFig8.CostWEngine

open _root_.ReductionDsl (Sig Ty Var Ops Iface Expr Comp bits)
open _root_.CryptoGames.SM.Construction (Header healEpoch bucketAuthCfgEC)
open _root_.CryptoGames.SM.Engine (HooksC cGsTy vpTblTy esTy cRecTy optNatLit cInTransitE
  cEpMgmtE cRecordE cMustBeCorrectE cChallContainsE cTrivialE cCorrAllowedE cAfterCorrE
  cAuthOKE vSendC vRecvC commitEC deliverEC injectEC)
open _root_.CryptoGames.SM (posTy validGuessE)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (exprCostW compCostW)
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (ckaOpC)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mono bits_succ_le)
open Computational.Proofs.SessionCostedFig8.Bundles (exprSizeW compSizeW ckaOpS)
open Computational.Proofs.SessionCostedFig8.ProgSizeBounds (HooksSizeBounded optNatLit_sizeW
  cInTransitE_sizeW_le vRecvC_sizeW_le commitEC_sizeW_le)

/-! ## Generic `bits` / `Option` / `compCostW` combinators -/

theorem healEpoch_le_of_forall_some {tL : Option ℕ} {qep : ℕ}
    (htL : ∀ x, tL = some x → x ≤ qep + 3) : healEpoch tL ≤ qep + 6 := by
  cases tL with
  | none => simp [healEpoch]
  | some x =>
    have := htL x rfl
    simp [healEpoch]
    omega

theorem optGetD_le_of_forall_some {tL : Option ℕ} {qep : ℕ}
    (htL : ∀ x, tL = some x → x ≤ qep + 3) : tL.getD 0 ≤ qep + 3 := by
  cases tL with
  | none => simp
  | some x => exact htL x rfl

theorem bits_healEpoch_le_getD (tL : Option ℕ) :
    bits (healEpoch tL) ≤ bits (tL.getD 0) + 2 := by
  cases tL with
  | none => simp [healEpoch]
  | some l =>
    have h1 := bits_succ_le (l + 1)
    have h2 := bits_succ_le l
    simpa [healEpoch, Option.getD, Nat.add_assoc] using le_trans h1 (Nat.add_le_add_right h2 1)

theorem bits_le_bits_add {x y d : ℕ} (h : x ≤ y + d) :
    bits x ≤ bits y + d := by
  induction d generalizing x with
  | zero => exact bits_mono (by omega)
  | succ d ih =>
    by_cases hle : x ≤ y + d
    · have := ih hle
      omega
    · have hx : x = (y + d) + 1 := by omega
      rw [hx]
      have := bits_succ_le (y + d)
      have := ih (Nat.le_refl (y + d))
      omega

structure BoxEq (a b : ℕ) : Prop where
  eq : a = b

theorem box_le {x y : ℕ} (h : x ≤ y) : ∃ n : ℕ, BoxEq x n ∧ n ≤ y :=
  ⟨x, ⟨rfl⟩, h⟩

theorem optNatLit_costW_le {S' : Sig} {O' : Ops S'} (opC : O'.Op → ℕ)
    {Γ' : List (Ty S')} (o : Option ℕ) :
    exprCostW opC (optNatLit (O' := O') (Γ' := Γ') o) ≤ bits (o.getD 0) + 2 := by
  cases o <;> simp [optNatLit, Option.getD, rdsl_costW]

theorem compCostW_bind_le {S' : Sig} {O' : Ops S'} {ι : Type} {E_sp : OracleSpec.{0, 0} ι}
    {I' : Iface S' E_sp} {opC : O'.Op → ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {Γ' : List (Ty S')} {τ₁ τ₂ : Ty S'}
    (c1 : Comp O' I' Γ' τ₁) (c2 : Comp O' I' (τ₁ :: Γ') τ₂) (k1 k2 : ℕ)
    (h1 : compCostW opC sC qC c1 ≤ k1) (h2 : compCostW opC sC qC c2 ≤ k2) :
    compCostW opC sC qC (.bind c1 c2) ≤ k1 + k2 + 1 := by
  rdsl_costW_le

theorem compCostW_ite_le {S' : Sig} {O' : Ops S'} {ι : Type} {E_sp : OracleSpec.{0, 0} ι}
    {I' : Iface S' E_sp} {opC : O'.Op → ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {Γ' : List (Ty S')} {τ : Ty S'}
    (b : Expr O' Γ' .bool) (c1 c2 : Comp O' I' Γ' τ) (kb kc : ℕ)
    (hb : exprCostW opC b ≤ kb)
    (h1 : compCostW opC sC qC c1 ≤ kc) (h2 : compCostW opC sC qC c2 ≤ kc) :
    compCostW opC sC qC (.ite b c1 c2) ≤ kb + kc + 1 := by
  rdsl_costW_le

theorem compCostW_caseOpt_le {S' : Sig} {O' : Ops S'} {ι : Type} {E_sp : OracleSpec.{0, 0} ι}
    {I' : Iface S' E_sp} {opC : O'.Op → ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {Γ' : List (Ty S')} {τ₁ τ₂ : Ty S'}
    (e : Expr O' Γ' (.opt τ₁)) (c1 : Comp O' I' Γ' τ₂) (c2 : Comp O' I' (τ₁ :: Γ') τ₂)
    (ke kc : ℕ) (he : exprCostW opC e ≤ ke)
    (h1 : compCostW opC sC qC c1 ≤ kc) (h2 : compCostW opC sC qC c2 ≤ kc) :
    compCostW opC sC qC (.caseOpt e c1 c2) ≤ ke + kc + 1 := by
  rdsl_costW_le

theorem compCostW_caseSum_le {S' : Sig} {O' : Ops S'} {ι : Type} {E_sp : OracleSpec.{0, 0} ι}
    {I' : Iface S' E_sp} {opC : O'.Op → ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {Γ' : List (Ty S')} {τ₁ τ₂ τ₃ : Ty S'}
    (e : Expr O' Γ' (.sum τ₁ τ₂)) (c1 : Comp O' I' (τ₁ :: Γ') τ₃)
    (c2 : Comp O' I' (τ₂ :: Γ') τ₃) (ke kc : ℕ) (he : exprCostW opC e ≤ ke)
    (h1 : compCostW opC sC qC c1 ≤ kc) (h2 : compCostW opC sC qC c2 ≤ kc) :
    compCostW opC sC qC (.caseSum e c1 c2) ≤ ke + kc + 1 := by
  rdsl_costW_le

/-! ## Shared SM Engine `costW` & `sizeW` bounds -/

section GenericEngine

set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA : KC → Γ} {ckaInitB : KC → Γ}
  {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}

local notation "S_cka" => _root_.CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  _root_.CryptoGames.PRFPRNG.prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "hdrT" => _root_.CryptoGames.CKA.ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtT" => _root_.CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation:max "vpT!" a:arg b:arg c:arg d:arg =>
  @vpTblTy KC Γ CCoins T I KR RSt K SS RS M E a b c d
local notation:max "cW" B0:arg e:arg => exprCostW (ckaOpC B0) e
local notation:max "sW" B0:arg e:arg => exprSizeW (ckaOpS B0) e

local syntax:max "cka!" ident : term
local macro_rules
  | `(cka! $f:ident) =>
    `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE))

structure HooksCostWBounded {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} (B0 : ℕ) (sC : I'.smp.Samp → ℕ) (qC : I'.Tag → ℕ)
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (W_o W_s W_r W_cm W_rv : ℕ) : Prop where
  startSend_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT)
      (ctx : Expr OO_cka Γ' (cGsTy (vpT! γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (t : Expr OO_cka Γ' .nat) (γv : Expr OO_cka Γ' γvT)
      (σ : Expr OO_cka Γ' svT) (r : Expr OO_cka Γ' (.opt (.base .ccoins))),
      compCostW (ckaOpC B0) sC qC (hk.startSend h ctx p t γv σ r) ≤
        cW B0 h + cW B0 ctx + cW B0 p + cW B0 t + cW B0 γv + cW B0 σ + cW B0 r + W_o
  startRecv_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT)
      (ctx : Expr OO_cka Γ' (cGsTy (vpT! γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (t : Expr OO_cka Γ' .nat) (γv : Expr OO_cka Γ' γvT)
      (σ : Expr OO_cka Γ' svT) (tn : Expr OO_cka Γ' (.base .t)),
      compCostW (ckaOpC B0) sC qC (hk.startRecv h ctx p t γv σ tn) ≤
        2 * cW B0 h + cW B0 ctx + cW B0 p + cW B0 t + cW B0 γv + cW B0 σ + cW B0 tn + W_o
  fsSend_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT)
      (ctx : Expr OO_cka Γ' (cGsTy (vpT! γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (t : Expr OO_cka Γ' .nat) (ss : Expr OO_cka Γ' ssvT)
      (hdr : Expr OO_cka Γ' hdrT) (m : Expr OO_cka Γ' (.base .msg))
      (pair : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg)))),
      compCostW (ckaOpC B0) sC qC (hk.fsSend h ctx p t ss hdr m pair) ≤
        cW B0 h + cW B0 ctx + cW B0 p + cW B0 t + cW B0 ss + cW B0 hdr + cW B0 m + cW B0 pair + W_s
  fsRecv_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT)
      (ctx : Expr OO_cka Γ' (cGsTy (vpT! γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (t : Expr OO_cka Γ' .nat) (rs : Expr OO_cka Γ' rsvT)
      (hdr : Expr OO_cka Γ' hdrT) (e : Expr OO_cka Γ' (.base .ct))
      (rec_ : Expr OO_cka Γ' (.opt cRecTy)),
      compCostW (ckaOpC B0) sC qC (hk.fsRecv h ctx p t rs hdr e rec_) ≤
        cW B0 h + cW B0 ctx + cW B0 p + cW B0 t + cW B0 rs + cW B0 hdr + cW B0 e + cW B0 rec_ + W_r
  commit_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT)
      (ctx : Expr OO_cka Γ' (cGsTy (vpT! γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (old new : Expr OO_cka Γ' (vpT! γvT svT ssvT rsvT)),
      compCostW (ckaOpC B0) sC qC (hk.commit h ctx p old new) ≤
        cW B0 h + cW B0 ctx + cW B0 p + cW B0 old + cW B0 new + W_cm
  reveal_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT)
      (ctx : Expr OO_cka Γ' (cGsTy (vpT! γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (vp : Expr OO_cka Γ' (vpT! γvT svT ssvT rsvT)),
      compCostW (ckaOpC B0) sC qC (hk.reveal h ctx p vp) ≤
        cW B0 h + cW B0 ctx + cW B0 p + cW B0 vp + W_rv

theorem validGuessE3_costW_le (B0 : ℕ) (tL : Option ℕ) {Γ'} (tE : Expr OO_cka Γ' .nat) :
    cW B0 (validGuessE 3 (optNatLit tL) tE) ≤ 4 * cW B0 tE + 2 * bits (tL.getD 0) + 60 := by
  rdsl_ub! keeping [optNatLit] using [optNatLit_costW_le (O' := OO_cka) (ckaOpC B0) tL]

theorem cInTransitE_costW_le {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (cGsTy vpT)) (qParty : Expr OO_cka Γ' .bool)
    (c : Expr OO_cka Γ' hdrCtT) :
    cW B0 (cInTransitE L s qParty c) ≤ cW B0 s + cW B0 qParty + cW B0 c + 250 * L + 60 := by
  rdsl_ub!

theorem cEpMgmtE3_costW_le {vpT : Ty S_cka} (B0 qep : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (cGsTy vpT)) (p bad : Expr OO_cka Γ' .bool) :
    cW B0 (cEpMgmtE (2 + 1) qep s p bad) ≤ cW B0 s + cW B0 p + cW B0 bad + 2 * bits qep + 600 := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  rdsl_ub!

theorem cRecordE3_costW_le {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (cGsTy vpT)) (p : Expr OO_cka Γ' .bool)
    (st' : Expr OO_cka Γ' vpT) (r : Expr OO_cka Γ' cRecTy) (isChall : Expr OO_cka Γ' .bool) :
    cW B0 (cRecordE L (2 + 1) s p st' r isChall) ≤
      cW B0 s + cW B0 p + cW B0 st' + cW B0 r + cW B0 isChall + 800 := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  rdsl_ub!

theorem cMustBeCorrectE_costW_le {vpT : Ty S_cka} (B0 L maxSkip : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (cGsTy vpT)) (p : Expr OO_cka Γ' .bool) (r : Expr OO_cka Γ' cRecTy) :
    cW B0 (cMustBeCorrectE L maxSkip s p r) ≤
      cW B0 s + cW B0 p + cW B0 r + bits maxSkip + 400 := by
  rdsl_ub!

theorem cChallContainsE_costW_le {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (cGsTy vpT)) (pos : Expr OO_cka Γ' posTy) :
    cW B0 (cChallContainsE L s pos) ≤ cW B0 s + cW B0 pos + 50 * L + 40 := by
  rdsl_ub!

theorem cTrivialE3_costW_le {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (cGsTy vpT)) (pos : Expr OO_cka Γ' posTy) :
    cW B0 (cTrivialE L (2 + 1) s pos) ≤ cW B0 s + cW B0 pos + 60 * L + 350 := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  rdsl_ub!

theorem cCorrAllowedE_costW_le {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (cGsTy vpT)) (p : Expr OO_cka Γ' .bool) :
    cW B0 (cCorrAllowedE L s p) ≤ cW B0 s + cW B0 p + 250 * L + 60 := by
  rdsl_ub!

theorem cAfterCorrE_costW_le {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (cGsTy vpT)) (p : Expr OO_cka Γ' .bool) :
    cW B0 (cAfterCorrE L s p) ≤ cW B0 s + cW B0 p + 6000 * L + 5000 := by
  rdsl_ub!

theorem cAuthOKE3_costW_le {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (tLStar : Expr OO_cka Γ' (.opt .nat)) (tStar : Expr OO_cka Γ' .nat)
    (s : Expr OO_cka Γ' (cGsTy vpT)) :
    cW B0 (cAuthOKE L (2 + 1) tLStar tStar s) ≤
      cW B0 tLStar + cW B0 tStar + cW B0 s + 160 * L + 250 := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  rdsl_ub!

theorem vSendC_costW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    {W_o W_s W_r W_cm W_rv : ℕ} (hhk : HooksCostWBounded B0 sC qC hk W_o W_s W_r W_cm W_rv)
    {Γ'} (h : Expr OO_cka Γ' hsT) (ctx : Expr OO_cka Γ' (cGsTy (vpT! γvT svT ssvT rsvT)))
    (p : Expr OO_cka Γ' .bool) (s : Expr OO_cka Γ' (vpT! γvT svT ssvT rsvT))
    (m : Expr OO_cka Γ' (.base .msg))
    (pair : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (r : Expr OO_cka Γ' (.opt (.base .ccoins))) :
    compCostW (ckaOpC B0) sC qC (vSendC hk h ctx p s m pair r) ≤
      cW B0 h + cW B0 ctx + cW B0 p + cW B0 s + cW B0 m + cW B0 pair + cW B0 r + W_o + W_s + 400 := by
  have hss := @hhk.startSend_le
  have hfs := @hhk.fsSend_le
  rdsl_ub! using [hss, hfs]

theorem vRecvC_costW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    {W_o W_s W_r W_cm W_rv : ℕ} (hhk : HooksCostWBounded B0 sC qC hk W_o W_s W_r W_cm W_rv)
    {Γ'} (h : Expr OO_cka Γ' hsT) (ctx : Expr OO_cka Γ' (cGsTy (vpT! γvT svT ssvT rsvT)))
    (p : Expr OO_cka Γ' .bool) (s : Expr OO_cka Γ' (vpT! γvT svT ssvT rsvT))
    (c : Expr OO_cka Γ' hdrCtT) (rec_ : Expr OO_cka Γ' (.opt cRecTy)) :
    compCostW (ckaOpC B0) sC qC (vRecvC hk h ctx p s c rec_) ≤
      cW B0 h + cW B0 ctx + cW B0 p + cW B0 s + cW B0 c + cW B0 rec_ + W_o + W_r + 1500 := by
  have hsr := @hhk.startRecv_le
  have hfr := @hhk.fsRecv_le
  rdsl_ub! using [hsr, hfr]

theorem commitEC_costW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (L : ℕ)
    {W_o W_s W_r W_cm W_rv : ℕ} (hhk : HooksCostWBounded B0 sC qC hk W_o W_s W_r W_cm W_rv)
    {Γ'} (es : Expr OO_cka Γ' (esTy (vpT! γvT svT ssvT rsvT) hsT))
    (s : Expr OO_cka Γ' (cGsTy (vpT! γvT svT ssvT rsvT))) (p : Expr OO_cka Γ' .bool)
    (old new : Expr OO_cka Γ' (vpT! γvT svT ssvT rsvT)) (pos : Expr OO_cka Γ' posTy) :
    compCostW (ckaOpC B0) sC qC (commitEC hk L es s p old new pos) ≤
      cW B0 es + cW B0 s + 2 * cW B0 p + cW B0 old + 2 * cW B0 new + 2 * cW B0 pos +
        W_cm + 200 * L + 1800 := by
  have hcm := @hhk.commit_le
  rdsl_ub! using [hcm]

theorem deliverEC_bucket_costW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (L maxSkip : ℕ) (tL : Option ℕ)
    {W_o W_s W_r W_cm W_rv : ℕ} (hhk : HooksCostWBounded B0 sC qC hk W_o W_s W_r W_cm W_rv)
    {Γ'} (es : Expr OO_cka Γ' (esTy (vpT! γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool hdrCtT)) :
    compCostW (ckaOpC B0) sC qC (deliverEC hk L maxSkip (bucketAuthCfgEC 1 tL) es arg) ≤
      exprCostW (ckaOpC B0) es + exprCostW (ckaOpC B0) arg +
        W_o + W_r + W_cm + 700 * L + bits maxSkip + 40000 := by
  rdsl_ub! keeping [cInTransitE, vRecvC, cMustBeCorrectE, commitEC, cChallContainsE]
    using [cka! cInTransitE_costW_le B0 L, vRecvC_costW_le hk hhk,
      cka! cMustBeCorrectE_costW_le B0 L maxSkip, commitEC_costW_le hk L hhk,
      cka! cChallContainsE_costW_le B0 L]

theorem injectEC_bucket_costW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (L qep : ℕ) (tL : Option ℕ)
    {W_o W_s W_r W_cm W_rv : ℕ} (hhk : HooksCostWBounded B0 sC qC hk W_o W_s W_r W_cm W_rv)
    {Γ'} (es : Expr OO_cka Γ' (esTy (vpT! γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool hdrCtT)) :
    compCostW (ckaOpC B0) sC qC (injectEC hk L (2 + 1) qep (bucketAuthCfgEC 1 tL) es arg) ≤
      exprCostW (ckaOpC B0) es + exprCostW (ckaOpC B0) arg +
        W_o + W_r + W_cm + 700 * L + bits qep + 2 * bits (tL.getD 0) + 8000 := by
  have hbq1 := bits_succ_le qep
  have hvg : ∀ {Γ'} (tE : Expr OO_cka Γ' .nat),
      cW B0 ((bucketAuthCfgEC 1 tL).injectFullE tE) ≤ 4 * cW B0 tE + 2 * bits (tL.getD 0) + 60 :=
    fun tE => cka! validGuessE3_costW_le B0 tL tE
  rdsl_ub! keeping [cInTransitE, vRecvC, cTrivialE, commitEC]
    using [hbq1, cka! cInTransitE_costW_le B0 L, vRecvC_costW_le hk hhk,
      cka! cTrivialE3_costW_le B0 L, commitEC_costW_le hk L hhk, hvg]

/-! ### Shared SM Engine `sizeW` bounds -/

theorem validGuessE3_sizeW_le (B0 : ℕ) (tL : Option ℕ) {Γ'} (tE : Expr OO_cka Γ' .nat) :
    sW B0 (validGuessE 3 (optNatLit tL) tE) ≤ 8 * sW B0 tE + 4 * bits (tL.getD 0) + 100 := by
  cases tL <;> rdsl_sizeW_le [validGuessE, _root_.CryptoGames.SM.healedByE,
    _root_.CryptoGames.SM.optNatEqE, _root_.CryptoGames.SM.ltOptE, _root_.CryptoGames.SM.leN,
    _root_.CryptoGames.SM.maxN, _root_.CryptoGames.SM.boolEq, _root_.CryptoGames.SM.receiverOfE,
    optNatLit, Option.getD]

theorem cEpMgmtE3_sizeW_le {vpT : Ty S_cka} (B0 qep : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (cGsTy vpT)) (p bad : Expr OO_cka Γ' .bool) :
    sW B0 (cEpMgmtE (2 + 1) qep s p bad) ≤
      20 * (sW B0 s + sW B0 p + sW B0 bad) + 4 * bits qep + 1000 := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  rdsl_ub!

theorem cRecordE3_sizeW_le {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (cGsTy vpT)) (p : Expr OO_cka Γ' .bool)
    (st' : Expr OO_cka Γ' vpT) (r : Expr OO_cka Γ' cRecTy) (isChall : Expr OO_cka Γ' .bool) :
    sW B0 (cRecordE L (2 + 1) s p st' r isChall) ≤
      20 * (sW B0 s + sW B0 p + sW B0 st' + sW B0 r + sW B0 isChall) + 4 * bits L + 1000 := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  rdsl_ub!

private theorem cTrivialE3_sizeW_le {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (cGsTy vpT)) (pos : Expr OO_cka Γ' posTy) :
    sW B0 (cTrivialE L (2 + 1) s pos) ≤ 8 * (sW B0 s + sW B0 pos) + 4 * bits L + 500 := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  rdsl_ub!

theorem cCorrAllowedE_sizeW_le {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (cGsTy vpT)) (p : Expr OO_cka Γ' .bool) :
    sW B0 (cCorrAllowedE L s p) ≤ 8 * (sW B0 s + sW B0 p) + 4 * bits L + 500 := by
  rdsl_ub!

theorem cAfterCorrE_sizeW_le {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (cGsTy vpT)) (p : Expr OO_cka Γ' .bool) :
    sW B0 (cAfterCorrE L s p) ≤ 40 * (sW B0 s + sW B0 p) + 20 * bits L + 8000 := by
  rdsl_ub!

theorem cAuthOKE3_sizeW_le {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (tLStar : Expr OO_cka Γ' (.opt .nat)) (tStar : Expr OO_cka Γ' .nat)
    (s : Expr OO_cka Γ' (cGsTy vpT)) :
    sW B0 (cAuthOKE L (2 + 1) tLStar tStar s) ≤
      8 * (sW B0 tLStar + sW B0 tStar + sW B0 s) + 10 * bits L + 500 := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  rdsl_ub!

private theorem vRecvC_strip_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (Ho_sr Hs Hr : ℕ)
    (hhk_sr : HooksSizeBounded B0 sS qS { hk with
      startSend := fun h _ _ _ _ _ _ => .ret (.pair .none h),
      reveal := fun h _ _ _ => .ret (.pair .none h) } Ho_sr Hs Hr)
    {Γ'} (h : Expr OO_cka Γ' hsT) (ctx : Expr OO_cka Γ' (cGsTy (vpT! γvT svT ssvT rsvT)))
    (p : Expr OO_cka Γ' .bool) (s : Expr OO_cka Γ' (vpT! γvT svT ssvT rsvT))
    (c : Expr OO_cka Γ' hdrCtT) (rec_ : Expr OO_cka Γ' (.opt cRecTy)) :
    compSizeW (ckaOpS B0) sS qS (vRecvC hk h ctx p s c rec_) ≤
      6 * (sW B0 h + sW B0 ctx + sW B0 p + sW B0 s + sW B0 c + sW B0 rec_) + Ho_sr + Hr + 800 :=
  vRecvC_sizeW_le _ Ho_sr Hs Hr hhk_sr h ctx p s c rec_

private theorem commitEC_strip_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (Ho_cm Hs Hr L : ℕ)
    (hhk_cm : HooksSizeBounded B0 sS qS { hk with
      startSend := fun h _ _ _ _ _ _ => .ret (.pair .none h),
      startRecv := fun h _ _ _ _ _ _ => .ret (.pair .none h),
      reveal := fun h _ _ _ => .ret (.pair .none h) } Ho_cm Hs Hr)
    {Γ'} (es : Expr OO_cka Γ' (esTy (vpT! γvT svT ssvT rsvT) hsT))
    (s : Expr OO_cka Γ' (cGsTy (vpT! γvT svT ssvT rsvT))) (p : Expr OO_cka Γ' .bool)
    (old new : Expr OO_cka Γ' (vpT! γvT svT ssvT rsvT)) (pos : Expr OO_cka Γ' posTy) :
    compSizeW (ckaOpS B0) sS qS (commitEC hk L es s p old new pos) ≤
      6 * (sW B0 es + sW B0 s + sW B0 p + sW B0 old + sW B0 new + sW B0 pos) +
        Ho_cm + 5 * bits L + 1000 :=
  commitEC_sizeW_le _ Ho_cm Hs Hr L hhk_cm es s p old new pos

theorem deliverEC_bucket_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho_sr Ho_cm Hs Hr L maxSkip : ℕ) (tL : Option ℕ)
    (hhk_sr : HooksSizeBounded B0 sS qS { hk with
      startSend := fun h _ _ _ _ _ _ => .ret (.pair .none h),
      reveal := fun h _ _ _ => .ret (.pair .none h) } Ho_sr Hs Hr)
    (hhk_cm : HooksSizeBounded B0 sS qS { hk with
      startSend := fun h _ _ _ _ _ _ => .ret (.pair .none h),
      startRecv := fun h _ _ _ _ _ _ => .ret (.pair .none h),
      reveal := fun h _ _ _ => .ret (.pair .none h) } Ho_cm Hs Hr)
    {Γ'} (es : Expr OO_cka Γ' (esTy (vpT! γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool hdrCtT)) :
    compSizeW (ckaOpS B0) sS qS (deliverEC hk L maxSkip (bucketAuthCfgEC 1 tL) es arg) ≤
      6 * (exprSizeW (ckaOpS B0) es + exprSizeW (ckaOpS B0) arg) +
        Ho_sr + Ho_cm + Hr + 9 * bits L + 5 * bits maxSkip + 6000 := by
  rdsl_ub! keeping [cInTransitE, vRecvC, commitEC]
    using [cka! cInTransitE_sizeW_le B0 L, vRecvC_strip_sizeW_le hk Ho_sr Hs Hr hhk_sr,
      commitEC_strip_sizeW_le hk Ho_cm Hs Hr L hhk_cm]

theorem injectEC_bucket_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho_sr Ho_cm Hs Hr L qep : ℕ) (tL : Option ℕ)
    (hhk_sr : HooksSizeBounded B0 sS qS { hk with
      startSend := fun h _ _ _ _ _ _ => .ret (.pair .none h),
      reveal := fun h _ _ _ => .ret (.pair .none h) } Ho_sr Hs Hr)
    (hhk_cm : HooksSizeBounded B0 sS qS { hk with
      startSend := fun h _ _ _ _ _ _ => .ret (.pair .none h),
      startRecv := fun h _ _ _ _ _ _ => .ret (.pair .none h),
      reveal := fun h _ _ _ => .ret (.pair .none h) } Ho_cm Hs Hr)
    {Γ'} (es : Expr OO_cka Γ' (esTy (vpT! γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool hdrCtT)) :
    compSizeW (ckaOpS B0) sS qS (injectEC hk L (2 + 1) qep (bucketAuthCfgEC 1 tL) es arg) ≤
      6 * (exprSizeW (ckaOpS B0) es + exprSizeW (ckaOpS B0) arg) +
        Ho_sr + Ho_cm + Hr + 10 * bits L + 4 * bits qep + 6 * bits (tL.getD 0) + 6000 := by
  have hbq1 := bits_succ_le qep
  have hvg : ∀ {Γ'} (tE : Expr OO_cka Γ' .nat),
      sW B0 ((bucketAuthCfgEC 1 tL).injectFullE tE) ≤ 8 * sW B0 tE + 4 * bits (tL.getD 0) + 100 :=
    fun tE => cka! validGuessE3_sizeW_le B0 tL tE
  rdsl_ub! keeping [cInTransitE, vRecvC, cTrivialE, commitEC]
    using [hbq1, cka! cInTransitE_sizeW_le B0 L, vRecvC_strip_sizeW_le hk Ho_sr Hs Hr hhk_sr,
      cka! cTrivialE3_sizeW_le B0 L, commitEC_strip_sizeW_le hk Ho_cm Hs Hr L hhk_cm, hvg]

theorem HooksSizeBounded.strip_sr {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    {hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT} {Ho Hs Hr : ℕ}
    (h : HooksSizeBounded B0 sS qS hk Ho Hs Hr) (hHo : 4 ≤ Ho) :
    HooksSizeBounded B0 sS qS { hk with
      startSend := fun h _ _ _ _ _ _ => .ret (.pair .none h),
      reveal := fun h _ _ _ => .ret (.pair .none h) } Ho Hs Hr :=
  ⟨fun _ _ _ _ _ _ _ => by rdsl_sizeW_le, h.startRecv_le, h.fsSend_le, h.fsRecv_le, h.commit_le,
    fun _ _ _ _ => by rdsl_sizeW_le⟩

theorem HooksSizeBounded.strip_cm {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    {hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT} {Ho Hs Hr : ℕ}
    (h : HooksSizeBounded B0 sS qS hk Ho Hs Hr) (hHo : 4 ≤ Ho) :
    HooksSizeBounded B0 sS qS { hk with
      startSend := fun h _ _ _ _ _ _ => .ret (.pair .none h),
      startRecv := fun h _ _ _ _ _ _ => .ret (.pair .none h),
      reveal := fun h _ _ _ => .ret (.pair .none h) } Ho Hs Hr :=
  ⟨fun _ _ _ _ _ _ _ => by rdsl_sizeW_le, fun _ _ _ _ _ _ _ => by rdsl_sizeW_le,
    h.fsSend_le, h.fsRecv_le, h.commit_le, fun _ _ _ _ => by rdsl_sizeW_le⟩

end GenericEngine

end Computational.Proofs.SessionCostedFig8.CostWEngine
