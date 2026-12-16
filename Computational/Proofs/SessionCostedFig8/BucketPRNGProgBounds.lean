/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Fig8WeightedParts -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.Bundles -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.CostWBounds
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.SessionCostedFig8.CostWEngine
import Computational.Proofs.SessionCostedFig8.ProgSizeBounds
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Weighted Step-Cost (`compCostW`) and AST-Size (`compSizeW`) Bounds for `redPRNGAuthBucketHybridProg`
-/

namespace Computational.Proofs.SessionCostedFig8.BucketPRNGProgBounds

public section

set_option autoImplicit false

open _root_.ReductionDsl (Sig Ty Var Ops Iface Expr Comp bits reductionSizeBudget)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.LibsignalSession (maxForwardJumps)
open _root_.CryptoGames.SM.Construction (Header healEpoch prngVpTy prngHsTy)
open _root_.CryptoVerification.LibsignalSession (ratchetCostBudget)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (exprCostW compCostW)
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (ckaOpC ckaSampC prngQueryC)
open Computational.Proofs.ReductionDsl.Fig8WeightedParts (fig8AtomicStepBound bits_le_add_one)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_succ_le)
open Computational.Proofs.SessionCostedFig8.Bundles (exprSizeW compSizeW ckaOpS ckaSampS ckaQueryS)
open Computational.Proofs.SessionCostedFig8.ProgSizeBounds (HooksSizeBounded
  bits_B0_le_ratchetCostBudget bits_le_ratchetCostBudget_of_le_linear
  bits_qep_le_ratchetCostBudget optNatLit_sizeW vSendC_sizeW_le size_le_ratchetSizeBudget)
open Computational.Proofs.SessionCostedFig8.CostWEngine (healEpoch_le_of_forall_some
  optGetD_le_of_forall_some bits_le_bits_add optNatLit_costW_le
  HooksCostWBounded validGuessE3_costW_le cEpMgmtE3_costW_le cRecordE3_costW_le
  cCorrAllowedE_costW_le cAfterCorrE_costW_le cAuthOKE3_costW_le vSendC_costW_le
  deliverEC_bucket_costW_le injectEC_bucket_costW_le
  validGuessE3_sizeW_le cEpMgmtE3_sizeW_le cRecordE3_sizeW_le cCorrAllowedE_sizeW_le
  cAfterCorrE_sizeW_le cAuthOKE3_sizeW_le deliverEC_bucket_sizeW_le injectEC_bucket_sizeW_le)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (
  prngBucketAuthHsTy postLeakBucketE rootPRNGBucketAuthHybridC
  prngBucketAuthStartSendC prngBucketAuthStartRecvC prngBucketAuthMainStartRecvC
  prngBucketAuthFsSendC prngBucketAuthFsRecvC prngBucketAuthCommitC
  prngBucketAuthRevealC prngBucketAuthForgedHdrRevealC hooksPRNGBucketAuthC
  hooksPRNGBucketAuthMainC hooksPRNGBucketAuthForgedHdrC
  initPRNGBucketAuthEStateC redPRNGAuthBucketHybridProg)

section GenericCkaBounds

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
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local notation "S_cka" => _root_.CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  _root_.CryptoGames.PRFPRNG.prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "pbaVpT" => @prngVpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "pbaHsT" => @prngBucketAuthHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "cGsT" => _root_.CryptoGames.SM.Engine.cGsTy

local syntax:max "s5!" ident : term
local macro_rules
  | `(s5! $fn) =>
    `($fn (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK))

local syntax:max "pba!" ident : term
local macro_rules
  | `(pba! $fn) =>
    `($fn (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
      (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK))

local syntax:max "eC!" term:max : term
local syntax:max "cC!" term:max : term
local syntax:max "eS!" term:max : term
local syntax:max "cS!" term:max : term
local macro_rules
  | `(eC! $b) => `(exprCostW (ckaOpC $b))
  | `(cC! $b) => `(compCostW (ckaOpC $b) ckaSampC prngQueryC)
  | `(eS! $b) => `(exprSizeW (ckaOpS $b))
  | `(cS! $b) => `(compSizeW (ckaOpS $b) ckaSampS ckaQueryS)

private theorem htL_some_le {qep : ℕ} {tL : Option ℕ}
    (htL : tL ∈ _root_.CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) (qep + 1)) :
    ∀ x, tL = some x → x ≤ qep + 3 := by
  rintro x rfl
  simp only [_root_.CryptoGames.SM.admissibleLastLeakGuesses, Finset.mem_insert,
    Finset.mem_image, Finset.mem_range, reduceCtorEq, Option.some.injEq, false_or] at htL
  rcases htL with ⟨y, hy, rfl⟩; omega

/-! ### Weighted Step-Cost (`compCostW`) Bounds -/

private theorem postLeak_costW_le (B0 : ℕ) (tL : Option ℕ) {vpT : Ty S_cka} {Γ'}
    (ctx : Expr OO_cka Γ' (cGsT vpT)) :
    eC! B0 (postLeakBucketE tL ctx) ≤ eC! B0 ctx + bits (tL.getD 0) + 25 := by
  rdsl_ub! keeping [_root_.CryptoGames.SM.Engine.optNatLit]
    using [optNatLit_costW_le (O' := OO_cka) (ckaOpC B0) tL]

private theorem rootHybrid_costW_le (B0 L : ℕ) (tL : Option ℕ) (t : ℕ) {Γ'}
    (hE : Expr OO_cka Γ' pbaHsT) (tE : Expr OO_cka Γ' .nat) (plE : Expr OO_cka Γ' .bool)
    (ikE : Expr OO_cka Γ' (.base .i)) (σvE : Expr OO_cka Γ' (.opt (.base .sig))) :
    cC! B0 (s5! rootPRNGBucketAuthHybridC L tL t hE tE plE ikE σvE) ≤
      eC! B0 hE + eC! B0 tE + eC! B0 plE + eC! B0 ikE + eC! B0 σvE +
        30 * L + 2 * bits t + 3 * bits (healEpoch tL) + 2000 := by rdsl_ub!

private theorem startSend_costW_le (B0 L : ℕ) (tL : Option ℕ) (t : ℕ) {Γ'}
    (hE : Expr OO_cka Γ' pbaHsT) (ctxE : Expr OO_cka Γ' (cGsT pbaVpT))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (γE : Expr OO_cka Γ' (.base .γ)) (σvE : Expr OO_cka Γ' (.opt (.base .sig)))
    (rE : Expr OO_cka Γ' (.opt (.base .ccoins))) :
    cC! B0 (s5! prngBucketAuthStartSendC L tL t hE ctxE pE tE γE σvE rE) ≤
      eC! B0 hE + eC! B0 ctxE + eC! B0 pE + eC! B0 tE + eC! B0 γE + eC! B0 σvE + eC! B0 rE +
        30 * L + bits (tL.getD 0) + 2 * bits t + 3 * bits (healEpoch tL) + 4000 := by
  rdsl_ub! keeping [postLeakBucketE, rootPRNGBucketAuthHybridC]
    using [postLeak_costW_le B0 tL, s5! rootHybrid_costW_le B0 L tL t]

private theorem reveal_costW_le (B0 : ℕ) (tL : Option ℕ) {Γ'}
    (hE : Expr OO_cka Γ' pbaHsT) (ctxE : Expr OO_cka Γ' (cGsT pbaVpT))
    (pE : Expr OO_cka Γ' .bool) (vpE : Expr OO_cka Γ' pbaVpT) :
    cC! B0 (s5! prngBucketAuthRevealC tL hE ctxE pE vpE) ≤
      eC! B0 hE + eC! B0 ctxE + eC! B0 pE + eC! B0 vpE +
        bits (tL.getD 0) + 2 * bits (healEpoch tL) + 1500 := by
  rdsl_ub! keeping [postLeakBucketE] using [postLeak_costW_le B0 tL]

private theorem forgedReveal_costW_le (B0 : ℕ) (tL : Option ℕ) {Γ'}
    (hE : Expr OO_cka Γ' pbaHsT) (ctxE : Expr OO_cka Γ' (cGsT pbaVpT))
    (pE : Expr OO_cka Γ' .bool) (vpE : Expr OO_cka Γ' pbaVpT) :
    cC! B0 (s5! prngBucketAuthForgedHdrRevealC tL hE ctxE pE vpE) ≤
      eC! B0 hE + eC! B0 ctxE + eC! B0 pE + eC! B0 vpE + 2 * bits (healEpoch tL) + 1000 := by rdsl_ub!

private theorem hooksForged_costWBounded (B0 L qep : ℕ) (tL : Option ℕ) (t : ℕ) :
    HooksCostWBounded B0 ckaSampC prngQueryC (pba! hooksPRNGBucketAuthForgedHdrC L B0 1 qep tL t)
      (30 * L + bits qep + 3 * bits (tL.getD 0) + 2 * bits t + 3 * bits (healEpoch tL) + 4000)
      380100 (20 * B0 + 3 * bits B0 + 2710100) 10 (2 * bits (healEpoch tL) + 1000) where
  startSend_le h ctx p tE γ σ r := (startSend_costW_le B0 L tL t h ctx p tE γ σ r).trans (by omega)
  startRecv_le _ _ _ _ _ _ _ := by
    have hbq1 := bits_succ_le qep
    dsimp only [hooksPRNGBucketAuthForgedHdrC, hooksPRNGBucketAuthC]
    rdsl_ub! keeping [postLeakBucketE, _root_.CryptoGames.SM.validGuessE]
      using [postLeak_costW_le B0 tL, validGuessE3_costW_le B0 tL]
  fsSend_le _ _ _ _ _ _ _ _ := by dsimp only [hooksPRNGBucketAuthForgedHdrC, hooksPRNGBucketAuthC]; rdsl_ub!
  fsRecv_le _ _ _ _ _ _ _ _ := by dsimp only [hooksPRNGBucketAuthForgedHdrC, hooksPRNGBucketAuthC]; rdsl_ub!
  commit_le _ _ _ _ _ := by dsimp only [hooksPRNGBucketAuthForgedHdrC, hooksPRNGBucketAuthC]; rdsl_ub!
  reveal_le h ctx p vp := (forgedReveal_costW_le B0 tL h ctx p vp).trans (by omega)

private theorem hooksMain_costWBounded (B0 L qep : ℕ) (tL : Option ℕ) (t : ℕ) :
    HooksCostWBounded B0 ckaSampC prngQueryC (pba! hooksPRNGBucketAuthMainC L B0 1 qep tL t)
      (30 * L + bits qep + 3 * bits (tL.getD 0) + 2 * bits t + 3 * bits (healEpoch tL) + 4000)
      380100 (20 * B0 + 3 * bits B0 + 2710100) 10
      (bits (tL.getD 0) + 2 * bits (healEpoch tL) + 1500) where
  startSend_le h ctx p tE γ σ r := (startSend_costW_le B0 L tL t h ctx p tE γ σ r).trans (by omega)
  startRecv_le _ _ _ _ _ _ _ := by
    have hbq1 := bits_succ_le qep
    dsimp only [hooksPRNGBucketAuthMainC, hooksPRNGBucketAuthC]
    rdsl_ub! keeping [_root_.CryptoGames.SM.validGuessE] using [validGuessE3_costW_le B0 tL]
  fsSend_le _ _ _ _ _ _ _ _ := by dsimp only [hooksPRNGBucketAuthMainC, hooksPRNGBucketAuthC]; rdsl_ub!
  fsRecv_le _ _ _ _ _ _ _ _ := by dsimp only [hooksPRNGBucketAuthMainC, hooksPRNGBucketAuthC]; rdsl_ub!
  commit_le _ _ _ _ _ := by dsimp only [hooksPRNGBucketAuthMainC, hooksPRNGBucketAuthC]; rdsl_ub!
  reveal_le h ctx p vp := (reveal_costW_le B0 tL h ctx p vp).trans (by omega)

/-- Atomic step-cost parts bound for `redPRNGAuthBucketHybridProg` against `fig8AtomicStepBound`. -/
theorem redPRNGAuthBucketHybridProg_parts_le_qep (q qep t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2)
    (htL : tL ∈ _root_.CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) (qep + 1)) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let R := pba! redPRNGAuthBucketHybridProg (q + 1) B0 1 qep maxForwardJumps tL t
    cC! B0 R.init + cC! B0 R.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      cC! B0 R.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  have hgen : ∀ (B0 L maxSkip : ℕ),
      let R := pba! redPRNGAuthBucketHybridProg L B0 1 qep maxSkip tL t
      cC! B0 R.init + cC! B0 R.finish ≤
          200 * L + bits (tL.getD 0) + 2 * bits t + 3 * bits (healEpoch tL) + 10000 ∧
        cC! B0 R.handle ≤
          20 * B0 + 3 * bits B0 + 7000 * L + 4 * bits qep + 6 * bits (tL.getD 0) +
            2 * bits t + 5 * bits (healEpoch tL) + bits maxSkip + 2800000 := by
    intro B0 L maxSkip
    have hhkF := pba! hooksForged_costWBounded B0 L qep tL t
    have hhkM := pba! hooksMain_costWBounded B0 L qep tL t
    have hInit : ∀ {Γ'} (bE : Expr OO_cka Γ' .bool),
        cC! B0 (s5! initPRNGBucketAuthEStateC L tL t bE) ≤
          eC! B0 bE + 30 * L + 2 * bits t + 3 * bits (healEpoch tL) + 5000 := fun _ => by
      rdsl_ub! keeping [rootPRNGBucketAuthHybridC] using [s5! rootHybrid_costW_le B0 L tL t]
    dsimp only [redPRNGAuthBucketHybridProg]
    constructor
    · rdsl_ub! keeping [initPRNGBucketAuthEStateC, _root_.CryptoGames.SM.Engine.cAuthOKE,
          _root_.CryptoGames.SM.Engine.optNatLit]
        using [hInit, cAuthOKE3_costW_le (vpT := pbaVpT) B0 L,
          optNatLit_costW_le (O' := OO_cka) (ckaOpC B0) tL]
    · have h1 : ∀ a b c : ℕ, a + max b c = max (a + b) (a + c) := fun _ _ _ => by omega
      have h2 : ∀ a b c : ℕ, max a b + c = max (a + c) (b + c) := fun _ _ _ => by omega
      rdsl_ub_step! keeping [_root_.CryptoGames.SM.Engine.cEpMgmtE, _root_.CryptoGames.SM.Engine.vSendC,
          _root_.CryptoGames.SM.Engine.cRecordE, _root_.CryptoGames.SM.Engine.deliverEC,
          _root_.CryptoGames.SM.Engine.injectEC, _root_.CryptoGames.SM.Engine.cCorrAllowedE,
          _root_.CryptoGames.SM.Engine.cAfterCorrE, prngBucketAuthForgedHdrRevealC,
          prngBucketAuthRevealC]
        using [cEpMgmtE3_costW_le (vpT := pbaVpT) B0 qep,
          vSendC_costW_le (hooksPRNGBucketAuthForgedHdrC L B0 1 qep tL t) hhkF,
          vSendC_costW_le (hooksPRNGBucketAuthMainC L B0 1 qep tL t) hhkM,
          cRecordE3_costW_le (vpT := pbaVpT) B0 L,
          deliverEC_bucket_costW_le (hooksPRNGBucketAuthForgedHdrC L B0 1 qep tL t) L maxSkip tL hhkF,
          deliverEC_bucket_costW_le (hooksPRNGBucketAuthMainC L B0 1 qep tL t) L maxSkip tL hhkM,
          injectEC_bucket_costW_le (hooksPRNGBucketAuthForgedHdrC L B0 1 qep tL t) L qep tL hhkF,
          injectEC_bucket_costW_le (hooksPRNGBucketAuthMainC L B0 1 qep tL t) L qep tL hhkM,
          cCorrAllowedE_costW_le (vpT := pbaVpT) B0 L, cAfterCorrE_costW_le (vpT := pbaVpT) B0 L,
          s5! forgedReveal_costW_le B0 tL, s5! reveal_costW_le B0 tL]
      simp only [h1, h2, max_le_iff]; repeat' constructor <;> omega
  have htL_all := htL_some_le htL
  have hbt : bits t ≤ bits qep + 2 := bits_le_bits_add (by omega : t ≤ qep + 2)
  have hbg : bits (tL.getD 0) ≤ bits qep + 3 := bits_le_bits_add (optGetD_le_of_forall_some htL_all)
  have hbh : bits (healEpoch tL) ≤ bits qep + 6 := bits_le_bits_add (healEpoch_le_of_forall_some htL_all)
  have hmfj : bits maxForwardJumps ≤ 25001 := by
    have := bits_le_add_one maxForwardJumps; have : maxForwardJumps = 25000 := rfl; omega
  have hbB0 := bits_le_add_one ((q + 1) * (maxForwardJumps + 1))
  obtain ⟨hIF, hH⟩ := hgen ((q + 1) * (maxForwardJumps + 1)) (q + 1) maxForwardJumps
  unfold fig8AtomicStepBound; dsimp only at hIF hH ⊢
  generalize bits qep = bq at hbt hbg hbh hIF hH ⊢
  generalize (q + 1) * (3 * bq + 60) = qbq
  generalize bits ((q + 1) * (maxForwardJumps + 1)) = bB at hbB0 hH
  generalize bits t = bt at hbt hIF hH
  generalize bits (tL.getD 0) = bg at hbg hIF hH
  generalize bits (healEpoch tL) = bh at hbh hIF hH
  generalize bits maxForwardJumps = bm at hmfj hH
  generalize (q + 1) * (maxForwardJumps + 1) = B at hbB0 hIF hH ⊢
  omega

/-! ### Weighted AST-Size (`compSizeW`) Bounds -/

private theorem postLeak_sizeW_le (B0 : ℕ) (tL : Option ℕ) {vpT : Ty S_cka} {Γ'}
    (ctx : Expr OO_cka Γ' (cGsT vpT)) :
    eS! B0 (postLeakBucketE tL ctx) ≤ eS! B0 ctx + bits (tL.getD 0) + 25 := by
  have hopt : ∀ {Γ''}, eS! B0 (_root_.CryptoGames.SM.Engine.optNatLit (O' := OO_cka) (Γ' := Γ'') tL) ≤
      bits (tL.getD 0) + 4 := fun {_} => by
    cases tL <;> (simp [_root_.CryptoGames.SM.Engine.optNatLit, exprSizeW]; try omega)
  rdsl_ub! keeping [_root_.CryptoGames.SM.Engine.optNatLit] using [hopt]

private theorem rootHybrid_sizeW_le (B0 L : ℕ) (tL : Option ℕ) (t : ℕ) {Γ'}
    (hE : Expr OO_cka Γ' pbaHsT) (tE : Expr OO_cka Γ' .nat) (plE : Expr OO_cka Γ' .bool)
    (ikE : Expr OO_cka Γ' (.base .i)) (σvE : Expr OO_cka Γ' (.opt (.base .sig))) :
    cS! B0 (s5! rootPRNGBucketAuthHybridC L tL t hE tE plE ikE σvE) ≤
      eS! B0 hE + eS! B0 tE + eS! B0 plE + eS! B0 ikE + eS! B0 σvE +
        bits L + 2 * bits t + 3 * bits (healEpoch tL) + 4000 := by rdsl_ub!

private theorem startSend_sizeW_le (B0 L : ℕ) (tL : Option ℕ) (t : ℕ) {Γ'}
    (hE : Expr OO_cka Γ' pbaHsT) (ctxE : Expr OO_cka Γ' (cGsT pbaVpT))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (γE : Expr OO_cka Γ' (.base .γ)) (σvE : Expr OO_cka Γ' (.opt (.base .sig)))
    (rE : Expr OO_cka Γ' (.opt (.base .ccoins))) :
    cS! B0 (s5! prngBucketAuthStartSendC L tL t hE ctxE pE tE γE σvE rE) ≤
      eS! B0 hE + eS! B0 ctxE + eS! B0 pE + eS! B0 tE + eS! B0 γE + eS! B0 σvE + eS! B0 rE +
        bits L + bits (tL.getD 0) + 2 * bits t + 3 * bits (healEpoch tL) + 6000 := by
  rdsl_ub! keeping [postLeakBucketE, rootPRNGBucketAuthHybridC]
    using [postLeak_sizeW_le B0 tL, s5! rootHybrid_sizeW_le B0 L tL t]

private theorem reveal_sizeW_le (B0 : ℕ) (tL : Option ℕ) {Γ'}
    (hE : Expr OO_cka Γ' pbaHsT) (ctxE : Expr OO_cka Γ' (cGsT pbaVpT))
    (pE : Expr OO_cka Γ' .bool) (vpE : Expr OO_cka Γ' pbaVpT) :
    cS! B0 (s5! prngBucketAuthRevealC tL hE ctxE pE vpE) ≤
      eS! B0 hE + eS! B0 ctxE + eS! B0 pE + eS! B0 vpE +
        bits (tL.getD 0) + 2 * bits (healEpoch tL) + 2000 := by
  rdsl_ub! keeping [postLeakBucketE] using [postLeak_sizeW_le B0 tL]

private theorem forgedReveal_sizeW_le (B0 : ℕ) (tL : Option ℕ) {Γ'}
    (hE : Expr OO_cka Γ' pbaHsT) (ctxE : Expr OO_cka Γ' (cGsT pbaVpT))
    (pE : Expr OO_cka Γ' .bool) (vpE : Expr OO_cka Γ' pbaVpT) :
    cS! B0 (s5! prngBucketAuthForgedHdrRevealC tL hE ctxE pE vpE) ≤
      eS! B0 hE + eS! B0 ctxE + eS! B0 pE + eS! B0 vpE + 2 * bits (healEpoch tL) + 1500 := by rdsl_ub!

private theorem hooksForged_sizeBounded (B0 L qep : ℕ) (tL : Option ℕ) (t : ℕ) :
    HooksSizeBounded B0 ckaSampS ckaQueryS (pba! hooksPRNGBucketAuthForgedHdrC L B0 1 qep tL t)
      (bits L + bits qep + 5 * bits (tL.getD 0) + 2 * bits t + 3 * bits (healEpoch tL) + 6000)
      500 (5 * bits B0 + 1500) where
  startSend_le h ctx p tE γ σ r := (startSend_sizeW_le B0 L tL t h ctx p tE γ σ r).trans (by omega)
  startRecv_le _ _ _ _ _ _ _ := by
    have hbq1 := bits_succ_le qep
    dsimp only [hooksPRNGBucketAuthForgedHdrC, hooksPRNGBucketAuthC]
    rdsl_ub! keeping [postLeakBucketE, _root_.CryptoGames.SM.validGuessE]
      using [postLeak_sizeW_le B0 tL, validGuessE3_sizeW_le B0 tL]
  fsSend_le _ _ _ _ _ _ _ _ := by dsimp only [hooksPRNGBucketAuthForgedHdrC, hooksPRNGBucketAuthC]; rdsl_ub!
  fsRecv_le _ _ _ _ _ _ _ _ := by dsimp only [hooksPRNGBucketAuthForgedHdrC, hooksPRNGBucketAuthC]; rdsl_ub!
  commit_le _ _ _ _ _ := by dsimp only [hooksPRNGBucketAuthForgedHdrC, hooksPRNGBucketAuthC]; rdsl_ub!
  reveal_le h ctx p vp := (forgedReveal_sizeW_le B0 tL h ctx p vp).trans (by omega)

private theorem hooksMain_sizeBounded (B0 L qep : ℕ) (tL : Option ℕ) (t : ℕ) :
    HooksSizeBounded B0 ckaSampS ckaQueryS (pba! hooksPRNGBucketAuthMainC L B0 1 qep tL t)
      (bits L + bits qep + 5 * bits (tL.getD 0) + 2 * bits t + 3 * bits (healEpoch tL) + 6000)
      500 (5 * bits B0 + 1500) where
  startSend_le h ctx p tE γ σ r := (startSend_sizeW_le B0 L tL t h ctx p tE γ σ r).trans (by omega)
  startRecv_le _ _ _ _ _ _ _ := by
    have hbq1 := bits_succ_le qep
    dsimp only [hooksPRNGBucketAuthMainC, hooksPRNGBucketAuthC]
    rdsl_ub! keeping [_root_.CryptoGames.SM.validGuessE] using [validGuessE3_sizeW_le B0 tL]
  fsSend_le _ _ _ _ _ _ _ _ := by dsimp only [hooksPRNGBucketAuthMainC, hooksPRNGBucketAuthC]; rdsl_ub!
  fsRecv_le _ _ _ _ _ _ _ _ := by dsimp only [hooksPRNGBucketAuthMainC, hooksPRNGBucketAuthC]; rdsl_ub!
  commit_le _ _ _ _ _ := by dsimp only [hooksPRNGBucketAuthMainC, hooksPRNGBucketAuthC]; rdsl_ub!
  reveal_le h ctx p vp := (reveal_sizeW_le B0 tL h ctx p vp).trans (by omega)

/-- Weighted AST-size bound for `redPRNGAuthBucketHybridProg` against `reductionSizeBudget`. -/
theorem redPRNGAuthBucketHybridProg_size_le_qep (q qep t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2)
    (htL : tL ∈ _root_.CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) (qep + 1))
    (hqep : qep ≤ 4096 * q + 100000000) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let R := pba! redPRNGAuthBucketHybridProg (q + 1) B0 1 qep maxForwardJumps tL t
    cS! B0 R.init + cS! B0 R.handle + cS! B0 R.finish + 400 ≤
        reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  have hgen : ∀ (B0 L maxSkip : ℕ),
      let R := pba! redPRNGAuthBucketHybridProg L B0 1 qep maxSkip tL t
      cS! B0 R.init + cS! B0 R.handle + cS! B0 R.finish ≤
          25 * bits B0 + 140 * bits L + 40 * bits qep + 85 * bits (tL.getD 0) +
            35 * bits t + 60 * bits (healEpoch tL) + 10 * bits maxSkip + 250000 := by
    intro B0 L maxSkip R
    let Ho := bits L + bits qep + 5 * bits (tL.getD 0) + 2 * bits t + 3 * bits (healEpoch tL) + 6000
    let Hs := 500; let Hr := 5 * bits B0 + 1500
    have hhkF : HooksSizeBounded B0 ckaSampS ckaQueryS
        (hooksPRNGBucketAuthForgedHdrC L B0 1 qep tL t) Ho Hs Hr := pba! hooksForged_sizeBounded B0 L qep tL t
    have hhkM : HooksSizeBounded B0 ckaSampS ckaQueryS
        (hooksPRNGBucketAuthMainC L B0 1 qep tL t) Ho Hs Hr := pba! hooksMain_sizeBounded B0 L qep tL t
    have hInit : ∀ {Γ'} (bE : Expr OO_cka Γ' .bool),
        cS! B0 (s5! initPRNGBucketAuthEStateC L tL t bE) ≤
          eS! B0 bE + bits L + 2 * bits t + 3 * bits (healEpoch tL) + 9000 := fun _ => by
      rdsl_ub! keeping [rootPRNGBucketAuthHybridC] using [s5! rootHybrid_sizeW_le B0 L tL t]
    dsimp only [R, redPRNGAuthBucketHybridProg]
    rdsl_ub! keeping [initPRNGBucketAuthEStateC, _root_.CryptoGames.SM.Engine.cAuthOKE,
        _root_.CryptoGames.SM.Engine.optNatLit, _root_.CryptoGames.SM.Engine.cEpMgmtE,
        _root_.CryptoGames.SM.Engine.vSendC, _root_.CryptoGames.SM.Engine.cRecordE,
        _root_.CryptoGames.SM.Engine.deliverEC, _root_.CryptoGames.SM.Engine.injectEC,
        _root_.CryptoGames.SM.Engine.cCorrAllowedE, _root_.CryptoGames.SM.Engine.cAfterCorrE,
        prngBucketAuthForgedHdrRevealC, prngBucketAuthRevealC]
      using [hInit, cAuthOKE3_sizeW_le (vpT := pbaVpT) B0 L, optNatLit_sizeW (O' := OO_cka) (ckaOpS B0),
        cEpMgmtE3_sizeW_le (vpT := pbaVpT) B0 qep,
        vSendC_sizeW_le (hooksPRNGBucketAuthForgedHdrC L B0 1 qep tL t) Ho Hs Hr hhkF,
        vSendC_sizeW_le (hooksPRNGBucketAuthMainC L B0 1 qep tL t) Ho Hs Hr hhkM,
        cRecordE3_sizeW_le (vpT := pbaVpT) B0 L,
        deliverEC_bucket_sizeW_le (hooksPRNGBucketAuthForgedHdrC L B0 1 qep tL t) Ho Ho Hs Hr L maxSkip tL
          (CostWEngine.HooksSizeBounded.strip_sr hhkF (by dsimp [Ho]; omega))
          (CostWEngine.HooksSizeBounded.strip_cm hhkF (by dsimp [Ho]; omega)),
        deliverEC_bucket_sizeW_le (hooksPRNGBucketAuthMainC L B0 1 qep tL t) Ho Ho Hs Hr L maxSkip tL
          (CostWEngine.HooksSizeBounded.strip_sr hhkM (by dsimp [Ho]; omega))
          (CostWEngine.HooksSizeBounded.strip_cm hhkM (by dsimp [Ho]; omega)),
        injectEC_bucket_sizeW_le (hooksPRNGBucketAuthForgedHdrC L B0 1 qep tL t) Ho Ho Hs Hr L qep tL
          (CostWEngine.HooksSizeBounded.strip_sr hhkF (by dsimp [Ho]; omega))
          (CostWEngine.HooksSizeBounded.strip_cm hhkF (by dsimp [Ho]; omega)),
        injectEC_bucket_sizeW_le (hooksPRNGBucketAuthMainC L B0 1 qep tL t) Ho Ho Hs Hr L qep tL
          (CostWEngine.HooksSizeBounded.strip_sr hhkM (by dsimp [Ho]; omega))
          (CostWEngine.HooksSizeBounded.strip_cm hhkM (by dsimp [Ho]; omega)),
        cCorrAllowedE_sizeW_le (vpT := pbaVpT) B0 L, cAfterCorrE_sizeW_le (vpT := pbaVpT) B0 L,
        s5! forgedReveal_sizeW_le B0 tL, s5! reveal_sizeW_le B0 tL]
  have htL_all := htL_some_le htL
  have hgetD := optGetD_le_of_forall_some htL_all
  have hheal := healEpoch_le_of_forall_some htL_all
  have hbB0 := bits_B0_le_ratchetCostBudget q qep
  have hbL : bits (q + 1) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbqep := bits_qep_le_ratchetCostBudget hqep
  have hbTL : bits (tL.getD 0) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbt : bits t ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbTH : bits (healEpoch tL) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbSk : bits maxForwardJumps ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (by unfold maxForwardJumps; omega)
  have hgen' := hgen ((q + 1) * (maxForwardJumps + 1)) (q + 1) maxForwardJumps
  dsimp only at hgen' ⊢
  refine size_le_ratchetSizeBudget (C₀ := 250400) (C₁ := 395) (by norm_num) (by norm_num) ?_
  generalize bits (ratchetCostBudget q qep) = bR at hbB0 hbL hbqep hbTL hbt hbTH hbSk ⊢
  generalize bits ((q + 1) * (maxForwardJumps + 1)) = bB at hbB0 hgen'
  generalize bits (q + 1) = bL at hbL hgen'
  generalize bits qep = bq at hbqep hgen'
  generalize bits (tL.getD 0) = bTL at hbTL hgen'
  generalize bits t = bt at hbt hgen'
  generalize bits (healEpoch tL) = bTH at hbTH hgen'
  generalize bits maxForwardJumps = bSk at hbSk hgen'
  omega

end GenericCkaBounds

end

end Computational.Proofs.SessionCostedFig8.BucketPRNGProgBounds
