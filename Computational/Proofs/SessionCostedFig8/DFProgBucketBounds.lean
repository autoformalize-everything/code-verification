/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.DeliverForge -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperBucketPRNG -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.DFProgBoundsBase -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Fig8SourceCosts
import Computational.Proofs.ReductionDsl.Fig8ExcessCosts
public import Computational.Proofs.SessionCostedFig8.ProgSizeBounds -- proof-setup: allow-public-import
import Computational.Proofs.SessionCostedFig8.DFProgSizeBounds
import Computational.Proofs.SessionCostedFig8.CostWEngine
import Computational.Proofs.ReductionDsl.Fig8WeightedParts
import Computational.Proofs.ReductionDsl.Notation
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Weighted Program Bounds and `GRedBounded` Wrappers for `(tL, par)`-Bucket `DeliverForge` Reductions

Establishes weighted step-cost, excess-cost, and description-size bounds together with compiled
atomic `CostedReduction` programs and `GRedBounded` certificates (plus `0`-query out-of-range
fallbacks) for the Stage-2 `(tL, par)`-bucket CKA and ascending `t`-hybrid PRF-PRNG reductions
`redCKAAuthDF{,Paper}BucketProg` and `redPRNGAuthDF{,Paper}BucketHybridProg`.-/

namespace Computational.Proofs.SessionCostedFig8.DFProgBucketBounds

public section

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Ops Iface Expr Comp CostedReduction bits reductionSizeBudget
  bits_le_succ atomicFig8Ops fig8SmCodecDF ckaTargetIface prngTargetIface)
open scoped Computational.Proofs.ReductionDsl.Notation
open _root_.CryptoGames (Party)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey maxForwardJumps)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoGames.SM.Construction (Header healEpoch)
open _root_.CryptoVerification.LibsignalSession (ratchetCostBudget GRedBounded)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (exprCostW compCostW)
open Computational.Proofs.ReductionDsl.Fig8SourceCosts (HooksCostBounded bits_succ_le
  bits_le_bits_qep_add cInTransitE_cost_le cCompContainsE_cost_le vRecvC_cost_le
  commitEC_cost_le)
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (ckaOpC ckaSampC ckaQueryC prngQueryC
  fsQueryC exprExcessUB compExcessUB compCostW_le_cost_add_excessUB HooksExcessBounded
  cInTransitE_excessUB vRecvC_excessUB_le commitEC_excessUB_le initCKAEStateC_excessUB_le
  exprExcessUB_bool)
open Computational.Proofs.ReductionDsl.Fig8WeightedParts (fig8AtomicStepBound bits_le_add_one)
open Computational.Proofs.SessionCostedFig8.Bundles (exprSizeW compSizeW ckaOpS ckaSampS ckaQueryS)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsBase (hdrEqE_cost_le hdrEqE_excessUB)
open Computational.Proofs.SessionCostedFig8.DFProgSizeBounds (hdrEqE_sizeW_le)
open Computational.Proofs.SessionCostedFig8.ProgSizeBounds (HooksSizeBounded
  bits_B0_le_ratchetCostBudget bits_le_ratchetCostBudget_of_le_linear bits_qep_le_ratchetCostBudget
  cInTransitE_sizeW_le vSendC_sizeW_le vRecvC_sizeW_le commitEC_sizeW_le compSizeW_caseSum
  compSizeW_ret exprSizeW_bool exprSizeW_inl exprSizeW_inr exprSizeW_none exprSizeW_pair
  exprSizeW_unit exprSizeW_v0 exprSizeW_v1 hooksCKAC_sizeBounded initCKAEStateC_sizeW_le
  size_le_ratchetSizeBudget)

/-! ## 1. Dummy `0`-Query `SM.specDF` Fallbacks (`[B4]` / `[B7]`) -/

section DummyFsStage2

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
  (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)

local notation "Fig8Msg" => LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ
local notation "Fig8Ct" => ℕ × LibsignalCiphertextWithSalt32
local notation "Fig8DDH" => CryptoGames.CKA.DDH.State (BitVec 256) Pt
local notation "Fig8SS" => CryptoGames.FSAEAD.RatchetSenderState (BitVec 256)
local notation "Fig8RS" => CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)
local notation "Fig8SpecDF" => CryptoGames.SM.specDF (Fig8St Pt) Fig8Msg (BitVec 256) (Fig8C Pt)
local notation "Fig8PrngCodecDF" => CryptoGames.PRFPRNG.prngSMCodecDF (BitVec 256) Fig8DDH
  (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) Fig8SS Fig8RS Fig8Msg Fig8Ct

@[expose, reducible] def dummyDFHandle {S' : Sig} {O' : Ops S'} {ι : Type}
    {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S' TSpec}
    {q1 q2 q3 q4 q5 q6 r1 r2 r3 r4 r5 r6 : Ty S'} :
    Comp O' I' [.unit, .sum (.sum (.sum (.sum (.sum q1 q2) q3) q4) q5) q6]
      (.prod (.sum (.sum (.sum (.sum (.sum (.opt r1) (.opt r2)) (.opt r3)) (.opt r4)) (.opt r5))
        (.opt r6)) .unit) :=
  .caseSum .v1
    (.caseSum .v0
      (.caseSum .v0
        (.caseSum .v0
          (.caseSum .v0
            (.ret (.pair (.inl (.inl (.inl (.inl (.inl .none))))) .unit))
            (.ret (.pair (.inl (.inl (.inl (.inl (.inr .none))))) .unit)))
          (.ret (.pair (.inl (.inl (.inl (.inr .none)))) .unit)))
        (.ret (.pair (.inl (.inl (.inr .none))) .unit)))
      (.ret (.pair (.inl (.inr .none)) .unit)))
    (.ret (.pair (.inr .none) .unit))

@[expose, reducible] def dummyDFProg {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    (I' : Iface _ TSpec) :
    CostedReduction (Bundles.fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam 0)
      I' Fig8SpecDF Fig8PrngCodecDF .unit .unit .bool .bool where
  σ := .unit
  init := .ret (.pair .unit .unit)
  handle := dummyDFHandle
  finish := .ret (.bool false)

omit [Zero Pt] [SampleableType Pt] in
private theorem dummyDFProg_bounds {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    (I' : Iface _ TSpec) (sC sS : I'.smp.Samp → ℕ) (qC qS : I'.Tag → ℕ) (q qep qOut : ℕ) :
    let R := dummyDFProg Dh encPt C ℓ encT idOf lam I'
    (compCostW (ckaOpC 0) sC qC R.init + compCostW (ckaOpC 0) sC qC R.finish +
        100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC 0) sC qC R.handle + 200000 ≤ fig8AtomicStepBound q qep) ∧
    compSizeW (ckaOpS 0) sS qS R.init +
      compSizeW (ckaOpS 0) sS qS R.handle +
      compSizeW (ckaOpS 0) sS qS R.finish + 520 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) ∧
    R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [fig8AtomicStepBound, compCostW, exprCostW]
    omega
  · simp only [fig8AtomicStepBound, compCostW, exprCostW, Expr.v0, Expr.v1]
    omega
  · simp only [compSizeW_ret, compSizeW_caseSum, exprSizeW_pair, exprSizeW_unit,
      exprSizeW_bool, exprSizeW_inl, exprSizeW_inr, exprSizeW_none, exprSizeW_v0, exprSizeW_v1,
      reductionSizeBudget]
    omega
  · simp [CostedReduction.totalQueries, Comp.queries]

@[expose] def dummyFsDFShallowProg :=
  dummyDFProg Dh encPt C ℓ encT idOf lam
    (CryptoGames.PRFPRNG.fsaeadHeaderAdIface (BitVec 256) Fig8DDH (BitVec 256) Pt Pt
      (BitVec 256) (BitVec 256) (BitVec 256) Fig8SS Fig8RS Fig8Msg Fig8Ct
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))

@[expose] def dummyFsStage2AtomicProg :=
  Bundles.compileFsDFAtomic ℓ Pt C Dh encPt encT idOf lam 0
    (dummyFsDFShallowProg Dh encPt C ℓ encT idOf lam)

theorem dummyFsStage2AtomicProg_gRedBounded (qep q qOut : ℕ) :
    GRedBounded (dummyFsStage2AtomicProg Dh encPt C ℓ encT idOf lam)
      (fun _ => 1) (fun _ => 0) q qOut (ratchetCostBudget q qep) := by
  obtain ⟨h1, h2, h3⟩ := dummyDFProg_bounds Dh encPt C ℓ encT idOf lam
    (CryptoGames.PRFPRNG.fsaeadHeaderAdIface (BitVec 256) Fig8DDH (BitVec 256) Pt Pt
      (BitVec 256) (BitVec 256) (BitVec 256) Fig8SS Fig8RS Fig8Msg Fig8Ct
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
    ckaSampC ckaSampS fsQueryC ckaQueryS q qep qOut
  exact DFProgBoundsBase.compileFsDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam 0 _ q qep
    qOut h1 h2 h3

@[expose] def dummyPrngDFShallowProg :=
  dummyDFProg Dh encPt C ℓ encT idOf lam
    (CryptoGames.PRFPRNG.prngIface (BitVec 256) Fig8DDH (BitVec 256) Pt Pt
      (BitVec 256) (BitVec 256) (BitVec 256) Fig8SS Fig8RS Fig8Msg Fig8Ct
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))

@[expose] def dummyPrngStage2AtomicProg :=
  Bundles.compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam 0
    (dummyPrngDFShallowProg Dh encPt C ℓ encT idOf lam)

private theorem dummyPrngStage2AtomicProg_gRedBounded (qep q qOut : ℕ) :
    GRedBounded (dummyPrngStage2AtomicProg Dh encPt C ℓ encT idOf lam)
      (fun _ => 1) (fun _ => 0) q qOut (ratchetCostBudget q qep) := by
  obtain ⟨h1, h2, h3⟩ := dummyDFProg_bounds Dh encPt C ℓ encT idOf lam
    (CryptoGames.PRFPRNG.prngIface (BitVec 256) Fig8DDH (BitVec 256) Pt Pt
      (BitVec 256) (BitVec 256) (BitVec 256) Fig8SS Fig8RS Fig8Msg Fig8Ct
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
    ckaSampC ckaSampS prngQueryC ckaQueryS q qep qOut
  exact DFProgBoundsBase.compilePrngDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam 0 _ q qep
    qOut h1 h2 h3

end DummyFsStage2

/-! ## 2. Generic `ConfigEC` & Arbitrary-`Δ ≤ 4` Engine Helpers -/

section GenericEngineBounds

open _root_.CryptoGames.SM.Engine (HooksC ConfigEC vpTblTy esTy cGsTy cRecTy optNatLit hdrEqE
  cSafeInjE cEpMgmtE cRecordE cTrivialE cCorrAllowedE cCorrAllowedPaperE cAfterCorrE cAuthOKE
  vSendC deliverEC injectEC deliverForgeEC esG esH esMk esAbort cGsSt cGsWin cGsEpoch cGsIdx)

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ}
  {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local notation "S_cka" => CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  CryptoGames.CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation:max "vpT'" a:arg b:arg c:arg d:arg =>
  @vpTblTy KC Γ CCoins T I KR RSt K SS RS M E a b c d
local notation "ckaHdrCtT" => CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E

local syntax:max "cka!" ident : term
local macro_rules
  | `(cka! $f:ident) =>
    `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE))

local syntax:max "ckas!" ident : term
local macro_rules
  | `(ckas! $f:ident) =>
    `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK))

local notation:max "eW" B0:arg e:arg => exprCostW (ckaOpC B0) e
local notation:max "cW" B0:arg sC:arg qC:arg c:arg => compCostW (ckaOpC B0) sC qC c
local notation:max "esW" B0:arg e:arg => exprSizeW (ckaOpS B0) e
local notation:max "sW" B0:arg sS:arg qS:arg c:arg => compSizeW (ckaOpS B0) sS qS c

private theorem optNatLit_sizeW_le {O' : Ops S_cka} (opS : O'.Op → ℕ) (tL : Option ℕ) {Γ'} :
    exprSizeW opS (optNatLit (O' := O') (Γ' := Γ') tL) ≤ bits (tL.getD 0) + 4 := by
  cases tL <;> simp [optNatLit, exprSizeW]

private theorem cSafeInjE_any_cost_le {O' : Ops S_cka} {vpT : Ty S_cka} (Δ : ℕ) (hΔ : Δ ≤ 4) {Γ'}
    (s : Expr O' Γ' (cGsTy vpT)) :
    (cSafeInjE Δ s).cost ≤ s.cost + 80 := by
  have hΔb : bits Δ ≤ 3 := (ReductionDsl.bits_mono hΔ).trans (by decide)
  rdsl_ub! using [hΔb]

theorem cEpMgmtE_any_cost_le {O' : Ops S_cka} {vpT : Ty S_cka} (Δ qep : ℕ) (hΔ : Δ ≤ 4) {Γ'}
    (s : Expr O' Γ' (cGsTy vpT)) (p bad : Expr O' Γ' .bool) :
    (cEpMgmtE Δ qep s p bad).cost ≤ s.cost + p.cost + bad.cost + 5 * bits qep + 750 := by
  have hΔb : bits Δ ≤ 3 := (ReductionDsl.bits_mono hΔ).trans (by decide)
  rdsl_ub! using [hΔb]

theorem cRecordE_any_cost_le {O' : Ops S_cka} {vpT : Ty S_cka} (L Δ : ℕ) (hΔ : Δ ≤ 4) {Γ'}
    (s : Expr O' Γ' (cGsTy vpT)) (p : Expr O' Γ' .bool) (st' : Expr O' Γ' vpT)
    (r : Expr O' Γ' cRecTy) (isChall : Expr O' Γ' .bool) :
    (cRecordE L Δ s p st' r isChall).cost ≤
      s.cost + p.cost + st'.cost + r.cost + isChall.cost + 750 := by
  have hΔb : bits Δ ≤ 3 := (ReductionDsl.bits_mono hΔ).trans (by decide)
  rdsl_ub! using [hΔb]

private theorem cTrivialE_any_cost_le {O' : Ops S_cka} {vpT : Ty S_cka} (L Δ : ℕ) (hΔ : Δ ≤ 4)
    {Γ'} (s : Expr O' Γ' (cGsTy vpT)) (pos : Expr O' Γ' CryptoGames.SM.posTy) :
    (cTrivialE L Δ s pos).cost ≤ s.cost + pos.cost + 150 * L + 360 := by
  have hΔb : bits Δ ≤ 3 := (ReductionDsl.bits_mono hΔ).trans (by decide)
  rdsl_ub! using [hΔb]

theorem cCorrAllowedPaperE_cost_le {O' : Ops S_cka} {vpT : Ty S_cka} (L : ℕ) {Γ'}
    (s : Expr O' Γ' (cGsTy vpT)) (p : Expr O' Γ' .bool) :
    (cCorrAllowedPaperE L s p).cost ≤ s.cost + p.cost + 300 * L + 150 := by rdsl_ub!

theorem cCorrAllowedE_cost_le {O' : Ops S_cka} {vpT : Ty S_cka} (L : ℕ) {Γ'}
    (s : Expr O' Γ' (cGsTy vpT)) (p : Expr O' Γ' .bool) :
    (cCorrAllowedE L s p).cost ≤ s.cost + p.cost + 300 * L + 150 := by rdsl_ub!

theorem cAfterCorrE_cost_le {O' : Ops S_cka} {vpT : Ty S_cka} (L : ℕ) {Γ'}
    (s : Expr O' Γ' (cGsTy vpT)) (p : Expr O' Γ' .bool) :
    (cAfterCorrE L s p).cost ≤ s.cost + p.cost + 5500 * L + 4000 := by rdsl_ub!

theorem cAuthOKE_any_cost_le {O' : Ops S_cka} {vpT : Ty S_cka} (L Δ : ℕ) (hΔ : Δ ≤ 4) {Γ'}
    (tLStar : Expr O' Γ' (.opt .nat)) (tStar : Expr O' Γ' .nat) (s : Expr O' Γ' (cGsTy vpT)) :
    (cAuthOKE L Δ tLStar tStar s).cost ≤ tLStar.cost + tStar.cost + s.cost + 100 * L + 250 := by
  have hΔb : bits Δ ≤ 3 := (ReductionDsl.bits_mono hΔ).trans (by decide)
  rdsl_ub! using [hΔb]

theorem vSendC_any_cost_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H : ℕ) (hhk : HooksCostBounded hk H)
    {Γ'} (h : Expr OO_cka Γ' hsT) (ctx : Expr OO_cka Γ' (cGsTy (vpT' γvT svT ssvT rsvT)))
    (p : Expr OO_cka Γ' .bool) (s : Expr OO_cka Γ' (vpT' γvT svT ssvT rsvT))
    (m : Expr OO_cka Γ' (.base .msg))
    (pair : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (r : Expr OO_cka Γ' (.opt (.base .ccoins))) :
    (vSendC hk h ctx p s m pair r).cost ≤
      2 * (h.cost + ctx.cost + p.cost + s.cost + m.cost + pair.cost + r.cost) + 2 * H + 900 := by
  have hss := @hhk.startSend_le
  have hfs := @hhk.fsSend_le
  rdsl_ub! using [hss, hfs]

theorem deliverEC_any_cost_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H L maxSkip : ℕ) (cfg : ConfigEC OO_cka)
    (hhk : HooksCostBounded hk H) {Γ'} (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool ckaHdrCtT)) :
    (deliverEC hk L maxSkip cfg es arg).cost ≤
      2 * (es.cost + arg.cost) + 3 * H + 800 * L + 2 * (maxSkip + 1) + 5500 := by
  have hms := bits_le_succ maxSkip
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, CryptoGames.SM.Engine.vRecvC,
      CryptoGames.SM.Engine.commitEC]
    using [hms, cInTransitE_cost_le L, vRecvC_cost_le hk H hhk, commitEC_cost_le hk H L hhk]

theorem deliverEC_any_excessUB_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho Hs Hr L maxSkip : ℕ) (cfg : ConfigEC OO_cka) (hhk : HooksExcessBounded B0 sC qC hk Ho Hs Hr)
    {Γ'} (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool ckaHdrCtT)) :
    compExcessUB (ckaOpC B0) sC qC (deliverEC hk L maxSkip cfg es arg) ≤
      6 * (exprExcessUB (ckaOpC B0) es + exprExcessUB (ckaOpC B0) arg) +
        2 * Ho + Hr + 150 * L + 32000 := by
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, CryptoGames.SM.Engine.vRecvC,
      CryptoGames.SM.Engine.commitEC]
    using [cka! cInTransitE_excessUB B0 L, vRecvC_excessUB_le hk Ho Hs Hr hhk,
      commitEC_excessUB_le hk Ho Hs Hr L hhk]

theorem deliverEC_any_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho Hs Hr L maxSkip : ℕ) (cfg : ConfigEC OO_cka) (hhk : HooksSizeBounded B0 sS qS hk Ho Hs Hr)
    {Γ'} (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool ckaHdrCtT)) :
    compSizeW (ckaOpS B0) sS qS (deliverEC hk L maxSkip cfg es arg) ≤
      6 * (exprSizeW (ckaOpS B0) es + exprSizeW (ckaOpS B0) arg) +
        2 * Ho + Hr + 9 * bits L + 5 * bits maxSkip + 6000 := by
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, CryptoGames.SM.Engine.vRecvC,
      CryptoGames.SM.Engine.commitEC]
    using [cka! cInTransitE_sizeW_le B0 L, vRecvC_sizeW_le hk Ho Hs Hr hhk,
      commitEC_sizeW_le hk Ho Hs Hr L hhk]

theorem injectEC_anyCfg_cost_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H L Δ qep C_inj : ℕ) (hΔ : Δ ≤ 4)
    (cfg : ConfigEC OO_cka)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), (cfg.injectFullE e).cost ≤ 3 * e.cost + C_inj)
    (hhk : HooksCostBounded hk H) {Γ'} (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool ckaHdrCtT)) :
    (injectEC hk L Δ qep cfg es arg).cost ≤
      2 * (es.cost + arg.cost) + 3 * H + 800 * L + bits qep + C_inj + 4700 := by
  have hqep1 := bits_succ_le qep
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, cSafeInjE, CryptoGames.SM.Engine.vRecvC,
      cTrivialE, CryptoGames.SM.Engine.commitEC]
    using [hqep1, hcfg, cInTransitE_cost_le L, cSafeInjE_any_cost_le (O' := OO_cka) Δ hΔ,
      vRecvC_cost_le hk H hhk, cTrivialE_any_cost_le (O' := OO_cka) L Δ hΔ,
      commitEC_cost_le hk H L hhk]

theorem injectEC_anyCfg_excessUB_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho Hs Hr L Δ qep : ℕ) (cfg : ConfigEC OO_cka)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat),
      exprExcessUB (ckaOpC B0) (cfg.injectFullE e) ≤ 4 * exprExcessUB (ckaOpC B0) e)
    (hhk : HooksExcessBounded B0 sC qC hk Ho Hs Hr)
    {Γ'} (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool ckaHdrCtT)) :
    compExcessUB (ckaOpC B0) sC qC (injectEC hk L Δ qep cfg es arg) ≤
      6 * (exprExcessUB (ckaOpC B0) es + exprExcessUB (ckaOpC B0) arg) +
        2 * Ho + Hr + 150 * L + 500 := by
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, CryptoGames.SM.Engine.vRecvC,
      CryptoGames.SM.Engine.commitEC]
    using [hcfg, cka! cInTransitE_excessUB B0 L, vRecvC_excessUB_le hk Ho Hs Hr hhk,
      commitEC_excessUB_le hk Ho Hs Hr L hhk]

theorem injectEC_anyCfg_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho Hs Hr L Δ qep S_inj : ℕ) (hΔ : Δ ≤ 4) (cfg : ConfigEC OO_cka)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat),
      exprSizeW (ckaOpS B0) (cfg.injectFullE e) ≤ 4 * exprSizeW (ckaOpS B0) e + S_inj)
    (hhk : HooksSizeBounded B0 sS qS hk Ho Hs Hr)
    {Γ'} (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool ckaHdrCtT)) :
    compSizeW (ckaOpS B0) sS qS (injectEC hk L Δ qep cfg es arg) ≤
      6 * (exprSizeW (ckaOpS B0) es + exprSizeW (ckaOpS B0) arg) +
        2 * Ho + Hr + 8 * bits L + 4 * bits qep + 3 * S_inj + 6200 := by
  have hqep1 := bits_succ_le qep
  have hΔb : bits Δ ≤ 3 := (ReductionDsl.bits_mono hΔ).trans (by decide)
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, CryptoGames.SM.Engine.vRecvC,
      CryptoGames.SM.Engine.commitEC]
    using [hqep1, hΔb, hcfg, cka! cInTransitE_sizeW_le B0 L, vRecvC_sizeW_le hk Ho Hs Hr hhk,
      commitEC_sizeW_le hk Ho Hs Hr L hhk]

theorem deliverForgeEC_anyCfg_cost_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H L Δ qep C_inj : ℕ) (hΔ : Δ ≤ 4)
    (cfg : ConfigEC OO_cka)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), (cfg.injectFullE e).cost ≤ 3 * e.cost + C_inj)
    (hhk : HooksCostBounded hk H) {Γ'} (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod ckaHdrCtT ckaHdrCtT))) :
    (deliverForgeEC hk L Δ qep cfg es arg).cost ≤
      es.cost + arg.cost + 3 * H + 650 * L + bits qep + C_inj + 5100 := by
  have hqep1 := bits_succ_le qep
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, CryptoGames.SM.Engine.cCompContainsE,
      hdrEqE, CryptoGames.SM.Engine.vRecvC, cTrivialE, CryptoGames.SM.Engine.commitEC]
    using [hqep1, hcfg, cInTransitE_cost_le L, cCompContainsE_cost_le (O' := OO_cka) L,
      cka! hdrEqE_cost_le, vRecvC_cost_le hk H hhk, cTrivialE_any_cost_le (O' := OO_cka) L Δ hΔ,
      commitEC_cost_le hk H L hhk]

theorem deliverForgeEC_anyCfg_excessUB_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho Hs Hr L Δ qep : ℕ) (cfg : ConfigEC OO_cka)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat),
      exprExcessUB (ckaOpC B0) (cfg.injectFullE e) ≤ 4 * exprExcessUB (ckaOpC B0) e)
    (hhk : HooksExcessBounded B0 sC qC hk Ho Hs Hr)
    {Γ'} (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod ckaHdrCtT ckaHdrCtT))) :
    compExcessUB (ckaOpC B0) sC qC (deliverForgeEC hk L Δ qep cfg es arg) ≤
      60 * (exprExcessUB (ckaOpC B0) es + exprExcessUB (ckaOpC B0) arg) +
        2 * Ho + Hr + 300 * L + 1000 := by
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, hdrEqE, CryptoGames.SM.Engine.vRecvC,
      CryptoGames.SM.Engine.commitEC]
    using [hcfg, cka! cInTransitE_excessUB B0 L, cka! hdrEqE_excessUB B0,
      vRecvC_excessUB_le hk Ho Hs Hr hhk, commitEC_excessUB_le hk Ho Hs Hr L hhk]

theorem deliverForgeEC_anyCfg_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho Hs Hr L Δ qep S_inj : ℕ) (hΔ : Δ ≤ 4) (cfg : ConfigEC OO_cka)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat),
      exprSizeW (ckaOpS B0) (cfg.injectFullE e) ≤ 4 * exprSizeW (ckaOpS B0) e + S_inj)
    (hhk : HooksSizeBounded B0 sS qS hk Ho Hs Hr)
    {Γ'} (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod ckaHdrCtT ckaHdrCtT))) :
    compSizeW (ckaOpS B0) sS qS (deliverForgeEC hk L Δ qep cfg es arg) ≤
      10 * (exprSizeW (ckaOpS B0) es + exprSizeW (ckaOpS B0) arg) +
        2 * Ho + Hr + 20 * bits L + 5 * bits qep + 5 * S_inj + 10500 := by
  have hqep1 := bits_succ_le qep
  have hΔb : bits Δ ≤ 3 := (ReductionDsl.bits_mono hΔ).trans (by decide)
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, hdrEqE, CryptoGames.SM.Engine.vRecvC,
      CryptoGames.SM.Engine.commitEC]
    using [hqep1, hΔb, hcfg, cka! cInTransitE_sizeW_le B0 L, cka! hdrEqE_sizeW_le B0,
      vRecvC_sizeW_le hk Ho Hs Hr hhk, commitEC_sizeW_le hk Ho Hs Hr L hhk]

/-! ## 3. Shared `(tL, par)`-Bucket `bucketHandleC` and Bucket CKA/PRNG Bounds -/

@[expose, reducible] def corrAllowedChoiceE {vpT : Ty S_cka}
    (paper : Bool) (L : ℕ) {Γ'} (s0 : Expr OO_cka Γ' (cGsTy vpT))
    (p0 : Expr OO_cka Γ' .bool) : Expr OO_cka Γ' .bool :=
  match paper with
  | true => cCorrAllowedPaperE (O' := OO_cka) L s0 p0
  | false => cCorrAllowedE (O' := OO_cka) L s0 p0

@[expose] def bucketHandleC {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (paper : Bool) (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (L Δ qep maxSkip : ℕ) (cfg : ConfigEC OO_cka) :
    Comp OO_cka I'
      [.prod (esTy (vpT' γvT svT ssvT rsvT) hsT) (.opt .nat),
       (CryptoGames.CKA.ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E).Q]
      (.prod (CryptoGames.CKA.ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E).R
        (.prod (esTy (vpT' γvT svT ssvT rsvT) hsT) (.opt .nat))) :=
  rdsl [st, q] do
    (es0, winEp0, q0) ← return (st.1, st.2, q)
    match q0 with
    | .inl qBase =>
      match qBase with
      | .inl (.inl (.inl (.inl x))) =>
        (p0, m0, r0) ← return x
        if CryptoGames.SM.orE (esAbort es0) (cGsWin (esG es0)) then
          return (.inl (inl (inl (inl (inl none)))), (es0, winEp0))
        else
          match cEpMgmtE (raw Δ) (raw qep) (esG es0) p0 (CryptoGames.SM.isSomeE r0) with
          | none => return (.inl (inl (inl (inl (inl none)))), (es0, winEp0))
          | some s1 =>
            (res, h') ← vSendC (raw hk) (esH es0) s1 p0
              (CryptoGames.SM.pGet (cGsSt s1) p0) m0 none r0
            match res with
            | none =>
              return (.inl (inl (inl (inl (inl none)))), (esMk (esG es0) h' true, winEp0))
            | some (st', ct) =>
              let recE :=
                ((p0, CryptoGames.SM.pGet (cGsEpoch s1) p0,
                  CryptoGames.SM.pGet (cGsIdx s1) p0 + 1), m0, ct)
              let g' := cRecordE (raw L) (raw Δ) s1 p0 st' recE false
              return (.inl (inl (inl (inl (inl (some ct))))), (esMk g' h' (esAbort es0), winEp0))
      | .inl (.inl (.inl (.inr _))) =>
        return (.inl (inl (inl (inl (inr none)))), (es0, winEp0))
      | .inl (.inl (.inr x)) =>
        (out, es') ← deliverEC (raw hk) L maxSkip (raw cfg) es0 x
        return (.inl (inl (inl (inr out))), (es', winEp0))
      | .inl (.inr x) =>
        let wasWin := cGsWin (esG es0)
        (out, es') ← injectEC (raw hk) L (raw Δ) qep (raw cfg) es0 x
        let winEp' := if !wasWin && cGsWin (esG es') then some x.2.1.1 else winEp0
        return (.inl (inl (inr out)), (es', winEp'))
      | .inr p0 =>
        let s0 := esG es0
        if CryptoGames.SM.orE (esAbort es0)
            (CryptoGames.SM.orE (cGsWin s0) (!(corrAllowedChoiceE (raw paper) (raw L) s0 p0))) then
          return (.inl (inr none), (es0, winEp0))
        else
          let s1 := cAfterCorrE (raw L) s0 p0
          (res, h') ← HooksC.reveal (raw hk) (esH es0) s0 p0 (CryptoGames.SM.pGet (cGsSt s0) p0)
          match res with
          | none => return (.inl (inr none), (esMk s0 h' true, winEp0))
          | some stOut => return (.inl (inr (some stOut)), (esMk s1 h' (esAbort es0), winEp0))
    | .inr x =>
      let wasWin := cGsWin (esG es0)
      (out, es') ← deliverForgeEC (raw hk) L (raw Δ) qep (raw cfg) es0 x
      let winEp' := if !wasWin && cGsWin (esG es') then some x.2.2.1.1 else winEp0
      return (.inr out, (es', winEp'))

private def bucketFinish0C {ι : Type} {Spec' : OracleSpec.{0, 0} ι}
    (I' : Iface S_cka Spec') (vpT hsT : Ty S_cka) (L Δ : ℕ) (tL : Option ℕ) :
    Comp OO_cka I' [.prod (esTy vpT hsT) (.opt .nat), .bool] .bool :=
  rdsl [st, _] do
    (es0, winEp0) ← return (st.1, st.2)
    match winEp0 with
    | none => return false
    | some tWin =>
      return ((!(esAbort es0) && cGsWin (esG es0)) &&
        cAuthOKE (raw L) (raw Δ) (optNatLit (raw tL)) tWin (esG es0))

private theorem corrAllowedChoiceE_sizeW_le {vpT : Ty S_cka} (B0 : ℕ) (paper : Bool) (L : ℕ) {Γ'}
    (s0 : Expr OO_cka Γ' (cGsTy vpT)) (p0 : Expr OO_cka Γ' .bool) :
    exprSizeW (ckaOpS B0) (corrAllowedChoiceE paper L s0 p0) ≤
      2 * (exprSizeW (ckaOpS B0) s0 + exprSizeW (ckaOpS B0) p0) + 4 * bits L + 200 := by
  cases paper <;> (dsimp only [corrAllowedChoiceE]; rdsl_ub!)

private theorem bucketHandleC_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} (paper : Bool)
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (Ho Hs Hr L Δ qep maxSkip S_inj : ℕ)
    (hΔ : Δ ≤ 4) (cfg : ConfigEC OO_cka)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), esW B0 (cfg.injectFullE e) ≤ 4 * esW B0 e + S_inj)
    (hhk : HooksSizeBounded B0 sS qS hk Ho Hs Hr) :
    sW B0 sS qS (bucketHandleC paper hk L Δ qep maxSkip cfg) ≤
      10 * Ho + 2 * Hs + 4 * Hr + 60 * bits L + 20 * bits qep +
        10 * bits maxSkip + 8 * S_inj + 40000 := by
  have hΔb : bits Δ ≤ 3 := (ReductionDsl.bits_mono hΔ).trans (by decide)
  have hqep1 := bits_succ_le qep
  have hrv := @hhk.reveal_le
  rdsl_ub! keeping [vSendC, deliverEC, injectEC, corrAllowedChoiceE, deliverForgeEC]
    using [hΔb, hqep1, vSendC_sizeW_le hk Ho Hs Hr hhk,
      deliverEC_any_sizeW_le hk Ho Hs Hr L maxSkip cfg hhk,
      injectEC_anyCfg_sizeW_le hk Ho Hs Hr L Δ qep S_inj hΔ cfg hcfg hhk,
      cka! corrAllowedChoiceE_sizeW_le B0 paper L, hrv,
      deliverForgeEC_anyCfg_sizeW_le hk Ho Hs Hr L Δ qep S_inj hΔ cfg hcfg hhk]

private theorem bind_ret_bucketInit_costW_le {S' : Sig} {O' : Ops S'} {ι : Type}
    {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S' TSpec} {opC : O'.Op → ℕ}
    {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ} {σ : Ty S'} (c : Comp O' I' [.unit] σ) :
    compCostW opC sC qC (Comp.bind c (Comp.ret (.pair .unit (.pair .v0 (.none (t := .nat)))))) ≤
      compCostW opC sC qC c + 10 := by rdsl_ub!

private theorem bind_ret_bucketInit_sizeW_le {S' : Sig} {O' : Ops S'} {ι : Type}
    {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S' TSpec} {opS : O'.Op → ℕ}
    {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ} {σ : Ty S'} (c : Comp O' I' [.unit] σ) :
    compSizeW opS sS qS (Comp.bind c (Comp.ret (.pair .unit (.pair .v0 (.none (t := .nat)))))) ≤
      compSizeW opS sS qS c + 10 := by rdsl_ub!

private theorem hdrEqE_costW_le (B0 : ℕ) {Γ'} (c₁ c₂ : Expr OO_cka Γ' ckaHdrCtT) :
    eW B0 (hdrEqE c₁ c₂) ≤ eW B0 c₁ + eW B0 c₂ + 60 := by rdsl_ub!

private theorem validGuessBucketParPaperE_costW_le (B0 : ℕ) (tL : Option ℕ) (par : Bool)
    {Γ'} (e : Expr OO_cka Γ' .nat) :
    eW B0 (CryptoGames.SM.Construction.validGuessBucketParPaperE 4 tL par e) ≤
      4 * eW B0 e + 3 * bits (tL.getD 0) + 120 := by
  rdsl_ub! keeping [optNatLit] using [CostWEngine.optNatLit_costW_le (O' := OO_cka) (ckaOpC B0) tL]

private theorem validGuessBucketParPaperE_sizeW_le (B0 : ℕ) (tL : Option ℕ) (par : Bool)
    {Γ'} (e : Expr OO_cka Γ' .nat) :
    esW B0 (CryptoGames.SM.Construction.validGuessBucketParPaperE 4 tL par e) ≤
      4 * esW B0 e + (4 * bits (tL.getD 0) + 150) := by
  rdsl_ub! keeping [optNatLit] using [optNatLit_sizeW_le (O' := OO_cka) (ckaOpS B0) tL]

private theorem corrAllowedChoiceE_costW_le {vpT : Ty S_cka} (B0 : ℕ) (paper : Bool) (L : ℕ) {Γ'}
    (s0 : Expr OO_cka Γ' (cGsTy vpT)) (p0 : Expr OO_cka Γ' .bool) :
    eW B0 (corrAllowedChoiceE paper L s0 p0) ≤ eW B0 s0 + eW B0 p0 + 250 * L + 100 := by
  cases paper
  · exact (CostWEngine.cCorrAllowedE_costW_le (vpT := vpT) B0 L s0 p0).trans (by omega)
  · dsimp only [corrAllowedChoiceE]
    rdsl_ub!

private theorem deliverEC_cfg_costW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (L maxSkip : ℕ) (cfg : ConfigEC OO_cka) {W_o W_s W_r W_cm W_rv : ℕ}
    (hhk : CostWEngine.HooksCostWBounded B0 sC qC hk W_o W_s W_r W_cm W_rv)
    {Γ'} (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool ckaHdrCtT)) :
    cW B0 sC qC (deliverEC hk L maxSkip cfg es arg) ≤
      eW B0 es + eW B0 arg + W_o + W_r + W_cm + 700 * L + bits maxSkip + 40000 := by
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, CryptoGames.SM.Engine.vRecvC,
      CryptoGames.SM.Engine.cMustBeCorrectE, CryptoGames.SM.Engine.commitEC,
      CryptoGames.SM.Engine.cChallContainsE]
    using [cka! CostWEngine.cInTransitE_costW_le B0 L, CostWEngine.vRecvC_costW_le hk hhk,
      cka! CostWEngine.cMustBeCorrectE_costW_le B0 L maxSkip, CostWEngine.commitEC_costW_le hk L hhk,
      cka! CostWEngine.cChallContainsE_costW_le B0 L]

private theorem injectEC_cfg_costW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (L qep C_inj : ℕ) (cfg : ConfigEC OO_cka)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), eW B0 (cfg.injectFullE e) ≤ 4 * eW B0 e + C_inj)
    {W_o W_s W_r W_cm W_rv : ℕ}
    (hhk : CostWEngine.HooksCostWBounded B0 sC qC hk W_o W_s W_r W_cm W_rv)
    {Γ'} (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool ckaHdrCtT)) :
    cW B0 sC qC (injectEC hk L (2 + 1) qep cfg es arg) ≤
      eW B0 es + eW B0 arg + W_o + W_r + W_cm + 700 * L + bits qep + C_inj + 8000 := by
  have hbq1 := bits_succ_le qep
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, CryptoGames.SM.Engine.vRecvC, cTrivialE,
      CryptoGames.SM.Engine.commitEC]
    using [hbq1, hcfg, cka! CostWEngine.cInTransitE_costW_le B0 L,
      CostWEngine.vRecvC_costW_le hk hhk, cka! CostWEngine.cTrivialE3_costW_le B0 L,
      CostWEngine.commitEC_costW_le hk L hhk]

private theorem deliverForgeEC_cfg_costW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (L qep C_inj : ℕ) (cfg : ConfigEC OO_cka)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), eW B0 (cfg.injectFullE e) ≤ 4 * eW B0 e + C_inj)
    {W_o W_s W_r W_cm W_rv : ℕ}
    (hhk : CostWEngine.HooksCostWBounded B0 sC qC hk W_o W_s W_r W_cm W_rv)
    {Γ'} (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod ckaHdrCtT ckaHdrCtT))) :
    cW B0 sC qC (deliverForgeEC hk L (2 + 1) qep cfg es arg) ≤
      eW B0 es + eW B0 arg + W_o + W_r + W_cm + 900 * L + bits qep + C_inj + 10000 := by
  have hbq1 := bits_succ_le qep
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, hdrEqE, CryptoGames.SM.Engine.vRecvC,
      cTrivialE, CryptoGames.SM.Engine.cChallContainsE, CryptoGames.SM.Engine.commitEC]
    using [hbq1, hcfg, cka! CostWEngine.cInTransitE_costW_le B0 L, cka! hdrEqE_costW_le B0,
      CostWEngine.vRecvC_costW_le hk hhk, cka! CostWEngine.cTrivialE3_costW_le B0 L,
      cka! CostWEngine.cChallContainsE_costW_le B0 L, CostWEngine.commitEC_costW_le hk L hhk]

private theorem bucketFinish0C_costW_le {ι : Type} {Spec' : OracleSpec.{0, 0} ι}
    (I' : Iface S_cka Spec') (vpT hsT : Ty S_cka) (B0 : ℕ)
    (sC : I'.smp.Samp → ℕ) (qC : I'.Tag → ℕ) (L : ℕ) (tL : Option ℕ) :
    cW B0 sC qC (cka! bucketFinish0C I' vpT hsT L (2 + 1) tL) ≤ 160 * L + bits (tL.getD 0) + 320 := by
  rdsl_ub! keeping [cAuthOKE, optNatLit]
    using [cka! CostWEngine.cAuthOKE3_costW_le B0 L,
      CostWEngine.optNatLit_costW_le (O' := OO_cka) (ckaOpC B0) tL]

private theorem bucketFinish0C_sizeW_le {ι : Type} {Spec' : OracleSpec.{0, 0} ι}
    (I' : Iface S_cka Spec') (vpT hsT : Ty S_cka) (B0 : ℕ)
    (sS : I'.smp.Samp → ℕ) (qS : I'.Tag → ℕ) (L : ℕ) (tL : Option ℕ) :
    sW B0 sS qS (cka! bucketFinish0C I' vpT hsT L (2 + 1) tL) ≤
      10 * bits L + 4 * bits (tL.getD 0) + 700 := by
  rdsl_ub! keeping [optNatLit] using [optNatLit_sizeW_le (O' := OO_cka) (ckaOpS B0) tL]

private theorem bucket_ratchet_bits {q qep : ℕ} {tL : Option ℕ}
    (htL : tL.getD 0 ≤ qep + 2) (hqep : qep ≤ 4096 * q + 100000000) :
    let bR := bits (ratchetCostBudget q qep)
    bits (q + 1) ≤ bR ∧ bits qep ≤ bR ∧ bits maxForwardJumps ≤ bR ∧
    bits (tL.getD 0) ≤ bR ∧ bits (healEpoch tL) ≤ bR ∧
    bits ((q + 1) * (maxForwardJumps + 1)) ≤ bR :=
  ⟨bits_le_ratchetCostBudget_of_le_linear (by omega),
   bits_qep_le_ratchetCostBudget hqep,
   bits_le_ratchetCostBudget_of_le_linear (by unfold maxForwardJumps; omega),
   bits_le_ratchetCostBudget_of_le_linear (by omega),
   bits_le_ratchetCostBudget_of_le_linear (by
     cases tL <;> simp [healEpoch] at htL ⊢
     omega),
   bits_B0_le_ratchetCostBudget q qep⟩

private theorem bucketHandleC_costW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} (paper : Bool)
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (L qep maxSkip C_inj : ℕ)
    (cfg : ConfigEC OO_cka)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), eW B0 (cfg.injectFullE e) ≤ 4 * eW B0 e + C_inj)
    {W_o W_s W_r W_cm W_rv : ℕ}
    (hhk : CostWEngine.HooksCostWBounded B0 sC qC hk W_o W_s W_r W_cm W_rv) :
    cW B0 sC qC (bucketHandleC paper hk L (2 + 1) qep maxSkip cfg) ≤
      W_o + W_s + W_r + W_cm + W_rv + 7000 * L + 3 * bits qep + bits maxSkip + C_inj + 55000 := by
  have hrv := @hhk.reveal_le
  have h1 : ∀ a b c : ℕ, a + max b c = max (a + b) (a + c) := fun _ _ _ => by omega
  have h2 : ∀ a b c : ℕ, max a b + c = max (a + c) (b + c) := fun _ _ _ => by omega
  rdsl_ub_step! keeping [cEpMgmtE, vSendC, cRecordE, deliverEC, injectEC, corrAllowedChoiceE,
      cAfterCorrE, deliverForgeEC]
    using [cka! CostWEngine.cEpMgmtE3_costW_le B0 qep, CostWEngine.vSendC_costW_le hk hhk,
      cka! CostWEngine.cRecordE3_costW_le B0 L, deliverEC_cfg_costW_le hk L maxSkip cfg hhk,
      injectEC_cfg_costW_le hk L qep C_inj cfg hcfg hhk,
      cka! corrAllowedChoiceE_costW_le B0 paper L, cka! CostWEngine.cAfterCorrE_costW_le B0 L, hrv,
      deliverForgeEC_cfg_costW_le hk L qep C_inj cfg hcfg hhk]
  simp only [h1, h2, max_le_iff]
  repeat' constructor <;> omega

private theorem bucketHandleC_compCostW_le_fig8AtomicStepBound {ι : Type}
    {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cka (unifSpec + TSpec)} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} (paper : Bool)
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (q qep : ℕ) (tL : Option ℕ) (par : Bool)
    (htL : tL.getD 0 ≤ qep + 2) {W_o W_s W_r W_cm W_rv : ℕ}
    (hhk : CostWEngine.HooksCostWBounded ((q + 1) * (maxForwardJumps + 1)) ckaSampC qC hk
      W_o W_s W_r W_cm W_rv)
    (hSum : W_o + W_s + W_r + W_cm + W_rv ≤
      100 * ((q + 1) * (maxForwardJumps + 1)) + 100 * bits qep + 5000000) :
    cW ((q + 1) * (maxForwardJumps + 1)) ckaSampC qC
      (bucketHandleC paper hk (q + 1) (2 + 1) qep maxForwardJumps
        (CryptoGames.SM.Construction.bucketParPaperAuthCfgEC (3 + 1) tL par)) + 200000 ≤
      fig8AtomicStepBound q qep := by
  have htL_bits := bits_le_bits_qep_add (x := tL.getD 0) (qep := qep) (by omega)
  have hbm : bits maxForwardJumps = 15 := by decide
  have hW := bucketHandleC_costW_le paper hk (q + 1) qep maxForwardJumps
    (3 * bits (tL.getD 0) + 120)
    (CryptoGames.SM.Construction.bucketParPaperAuthCfgEC (3 + 1) tL par)
    (fun e => cka! validGuessBucketParPaperE_costW_le _ tL par e) hhk
  unfold fig8AtomicStepBound
  dsimp only
  generalize (q + 1) * (maxForwardJumps + 1) = Bv at hW hSum ⊢
  generalize (q + 1) * (3 * bits qep + 60) = Lbq at ⊢
  omega

private theorem bucketHandleC_sizeW_le_ratchet {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} (paper : Bool)
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (q qep : ℕ) (tL : Option ℕ) (par : Bool)
    (htL : tL.getD 0 ≤ qep + 2) (hqep : qep ≤ 4096 * q + 100000000)
    (hhk : HooksSizeBounded ((q + 1) * (maxForwardJumps + 1)) sS qS hk
      (30 * bits (ratchetCostBudget q qep) + 18000) 2000
      (5 * bits (ratchetCostBudget q qep) + 2000)) :
    sW ((q + 1) * (maxForwardJumps + 1)) sS qS
      (bucketHandleC paper hk (q + 1) (2 + 1) qep maxForwardJumps
        (CryptoGames.SM.Construction.bucketParPaperAuthCfgEC (3 + 1) tL par)) ≤
      500 * bits (ratchetCostBudget q qep) + 240000 := by
  obtain ⟨hbL, hbqep, hbm, hbtL, -, -⟩ := bucket_ratchet_bits htL hqep
  have hS := bucketHandleC_sizeW_le (B0 := (q + 1) * (maxForwardJumps + 1)) (sS := sS) (qS := qS)
    paper hk (30 * bits (ratchetCostBudget q qep) + 18000) 2000
    (5 * bits (ratchetCostBudget q qep) + 2000) (q + 1) (2 + 1) qep maxForwardJumps
    (4 * bits (tL.getD 0) + 150) (by omega)
    (CryptoGames.SM.Construction.bucketParPaperAuthCfgEC (3 + 1) tL par)
    (fun e => cka! validGuessBucketParPaperE_sizeW_le _ tL par e) hhk
  exact hS.trans (by omega)

private theorem hooksCKABucketParPaperC_costWBounded (B0 B : ℕ) (tL : Option ℕ) (par : Bool) :
    CostWEngine.HooksCostWBounded B0 ckaSampC ckaQueryC
      (ckas! CryptoGames.SM.Construction.hooksCKABucketParPaperC B 1 (3 + 1) tL par)
      (3 * bits (healEpoch tL) + 4 * bits (tL.getD 0) + 2000) 380500
      (20 * B0 + 3 * bits B + 2710500) (3 * bits (healEpoch tL) + 2000) 1500 where
  startSend_le _ _ _ _ _ _ _ := by
    dsimp only [CryptoGames.SM.Construction.hooksCKABucketParPaperC]
    have htH1 := bits_succ_le (healEpoch tL)
    rdsl_ub_step!
    dsimp only [CryptoGames.SM.Construction.Mode.tH]
    omega
  startRecv_le _ _ _ _ _ _ _ := by
    dsimp only [CryptoGames.SM.Construction.hooksCKABucketParPaperC]
    rdsl_ub! keeping [optNatLit] using [CostWEngine.optNatLit_costW_le (O' := OO_cka) (ckaOpC B0) tL]
  fsSend_le _ _ _ _ _ _ _ _ := by
    dsimp only [CryptoGames.SM.Construction.hooksCKABucketParPaperC]; rdsl_ub!
  fsRecv_le _ _ _ _ _ _ _ _ := by
    dsimp only [CryptoGames.SM.Construction.hooksCKABucketParPaperC]; rdsl_ub!
  commit_le _ _ _ _ _ := by
    dsimp only [CryptoGames.SM.Construction.hooksCKABucketParPaperC]
    have htH1 := bits_succ_le (healEpoch tL)
    rdsl_ub_step!
    dsimp only [CryptoGames.SM.Construction.Mode.tH]
    omega
  reveal_le _ _ _ _ := by
    dsimp only [CryptoGames.SM.Construction.hooksCKABucketParPaperC]; rdsl_ub!

private theorem hooksCKABucketParPaperC_sizeBounded (B0 B : ℕ) (tL : Option ℕ) (par : Bool) :
    HooksSizeBounded B0 ckaSampS ckaQueryS
      (ckas! CryptoGames.SM.Construction.hooksCKABucketParPaperC B 1 (3 + 1) tL par)
      (5 * bits (healEpoch tL) + 5 * bits (tL.getD 0) + 6000) 2000
      (3 * bits B0 + 2 * bits B + 2000) where
  startSend_le h ctx p t γv σ r :=
    ((ckas! hooksCKAC_sizeBounded B0 B ⟨true, tL, 0⟩).startSend_le h ctx p t γv σ r).trans
      (by dsimp [CryptoGames.SM.Construction.Mode.tH]; omega)
  startRecv_le _ _ _ _ _ _ _ := by
    dsimp only [CryptoGames.SM.Construction.hooksCKABucketParPaperC]
    rdsl_ub! keeping [optNatLit] using [optNatLit_sizeW_le (O' := OO_cka) (ckaOpS B0) tL]
  fsSend_le h ctx p t ss hdr m pair :=
    (ckas! hooksCKAC_sizeBounded B0 B ⟨true, tL, 0⟩).fsSend_le h ctx p t ss hdr m pair
  fsRecv_le h ctx p t rs hdr e rec_ :=
    (ckas! hooksCKAC_sizeBounded B0 B ⟨true, tL, 0⟩).fsRecv_le h ctx p t rs hdr e rec_
  commit_le h ctx p old new :=
    ((ckas! hooksCKAC_sizeBounded B0 B ⟨true, tL, 0⟩).commit_le h ctx p old new).trans
      (by dsimp [CryptoGames.SM.Construction.Mode.tH]; omega)
  reveal_le h ctx p vp :=
    ((ckas! hooksCKAC_sizeBounded B0 B ⟨true, tL, 0⟩).reveal_le h ctx p vp).trans
      (by dsimp [CryptoGames.SM.Construction.Mode.tH]; omega)

private theorem redCKAAuthDFBucketCommon_parts_le (paper : Bool) (B0 q qep : ℕ)
    (tL : Option ℕ) (par : Bool) (hB0 : B0 = (q + 1) * (maxForwardJumps + 1))
    (htL : tL.getD 0 ≤ qep + 2) :
    let initC := Comp.bind (Γ := [.unit])
      (ckas! CryptoGames.SM.Construction.initCKAEStateC ⟨true, tL, 0⟩ (.bool false))
      (Comp.ret (.pair .unit (.pair .v0 (.none (t := .nat)))))
    let hk := ckas! CryptoGames.SM.Construction.hooksCKABucketParPaperC B0 1 (3 + 1) tL par
    let finC := cka! bucketFinish0C
      (CryptoGames.CKA.ckaIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK)
      (@CryptoGames.SM.Construction.ckaVpTy KC Γ CCoins T I KR RSt K SS RS M E)
      (@CryptoGames.SM.Construction.ckaHsTy KC Γ CCoins T I KR RSt K SS RS M E) (q + 1) (2 + 1) tL
    compCostW (ckaOpC B0) ckaSampC ckaQueryC initC +
      compCostW (ckaOpC B0) ckaSampC ckaQueryC finC + 100000 ≤ fig8AtomicStepBound q qep ∧
    compCostW (ckaOpC B0) ckaSampC ckaQueryC
      (bucketHandleC paper hk (q + 1) (2 + 1) qep maxForwardJumps
        (CryptoGames.SM.Construction.bucketParPaperAuthCfgEC (3 + 1) tL par)) + 200000 ≤
      fig8AtomicStepBound q qep := by
  subst hB0
  intro initC hk finC
  have htL_bits := bits_le_bits_qep_add (x := tL.getD 0) (qep := qep) (by omega)
  have htH_bits := CostWEngine.bits_healEpoch_le_getD tL
  constructor
  · have hiC := ckas! Computational.Proofs.ReductionDsl.Fig8SourceCosts.initCKAEStateC_cost_le
      (Γ' := [.unit]) ⟨true, tL, 0⟩ (.bool false)
    have hiE := ckas! initCKAEStateC_excessUB_le ((q + 1) * (maxForwardJumps + 1))
      ⟨true, tL, 0⟩ (.bool (Γ := [.unit]) false)
    have hiW : compCostW (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC ckaQueryC initC ≤
        (ckas! CryptoGames.SM.Construction.initCKAEStateC (Γ' := [.unit]) ⟨true, tL, 0⟩
          (.bool false)).cost +
        compExcessUB (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC ckaQueryC
          (ckas! CryptoGames.SM.Construction.initCKAEStateC (Γ' := [.unit]) ⟨true, tL, 0⟩
            (.bool false)) + 10 :=
      (bind_ret_bucketInit_costW_le _).trans
        (Nat.add_le_add_right (compCostW_le_cost_add_excessUB (O := OO_cka)
          (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC ckaQueryC _) 10)
    have hfW := cka! bucketFinish0C_costW_le
      (CryptoGames.CKA.ckaIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK)
      (@CryptoGames.SM.Construction.ckaVpTy KC Γ CCoins T I KR RSt K SS RS M E)
      (@CryptoGames.SM.Construction.ckaHsTy KC Γ CCoins T I KR RSt K SS RS M E)
      ((q + 1) * (maxForwardJumps + 1)) ckaSampC ckaQueryC (q + 1) tL
    simp only [Expr.cost, exprExcessUB_bool, Nat.reduceAdd] at hiC hiE
    unfold fig8AtomicStepBound
    dsimp only [initC, finC] at hiC hiE hiW hfW ⊢
    omega
  · have hbB := bits_le_add_one ((q + 1) * (maxForwardJumps + 1))
    refine bucketHandleC_compCostW_le_fig8AtomicStepBound paper hk q qep tL par htL
      (ckas! hooksCKABucketParPaperC_costWBounded _ _ tL par) ?_
    generalize (q + 1) * (maxForwardJumps + 1) = Bv at hbB ⊢
    omega

private theorem redCKAAuthDFBucketCommon_size_le (paper : Bool) (B0 q qep : ℕ)
    (tL : Option ℕ) (par : Bool) (hB0 : B0 = (q + 1) * (maxForwardJumps + 1))
    (htL : tL.getD 0 ≤ qep + 2) (hqep : qep ≤ 4096 * q + 100000000) :
    let initC := Comp.bind (Γ := [.unit])
      (ckas! CryptoGames.SM.Construction.initCKAEStateC ⟨true, tL, 0⟩ (.bool false))
      (Comp.ret (.pair .unit (.pair .v0 (.none (t := .nat)))))
    let hk := ckas! CryptoGames.SM.Construction.hooksCKABucketParPaperC B0 1 (3 + 1) tL par
    let finC := cka! bucketFinish0C
      (CryptoGames.CKA.ckaIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK)
      (@CryptoGames.SM.Construction.ckaVpTy KC Γ CCoins T I KR RSt K SS RS M E)
      (@CryptoGames.SM.Construction.ckaHsTy KC Γ CCoins T I KR RSt K SS RS M E) (q + 1) (2 + 1) tL
    compSizeW (ckaOpS B0) ckaSampS ckaQueryS initC +
      compSizeW (ckaOpS B0) ckaSampS ckaQueryS
        (bucketHandleC paper hk (q + 1) (2 + 1) qep maxForwardJumps
          (CryptoGames.SM.Construction.bucketParPaperAuthCfgEC (3 + 1) tL par)) +
      compSizeW (ckaOpS B0) ckaSampS ckaQueryS finC + 520 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  subst hB0
  intro initC hk finC
  obtain ⟨hbL, -, -, hbtL, hbtH, hbB⟩ := bucket_ratchet_bits htL hqep
  have hi : sW ((q + 1) * (maxForwardJumps + 1)) ckaSampS ckaQueryS initC ≤ 9000 := by
    refine (bind_ret_bucketInit_sizeW_le _).trans ?_
    have h0 := ckas! initCKAEStateC_sizeW_le (Γ' := [.unit])
      ((q + 1) * (maxForwardJumps + 1)) ⟨true, tL, 0⟩ (.bool false)
    simp only [exprSizeW_bool] at h0
    omega
  have hh := bucketHandleC_sizeW_le_ratchet paper hk q qep tL par htL hqep
    ((ckas! hooksCKABucketParPaperC_sizeBounded _ _ tL par).mono (by omega) le_rfl (by omega))
  have hf := cka! bucketFinish0C_sizeW_le
    (CryptoGames.CKA.ckaIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK)
    (@CryptoGames.SM.Construction.ckaVpTy KC Γ CCoins T I KR RSt K SS RS M E)
    (@CryptoGames.SM.Construction.ckaHsTy KC Γ CCoins T I KR RSt K SS RS M E)
    ((q + 1) * (maxForwardJumps + 1)) ckaSampS ckaQueryS (q + 1) tL
  exact size_le_ratchetSizeBudget (C₀ := 300000) (C₁ := 1100) (by decide) (by decide)
    (by dsimp only [finC] at hf ⊢; omega)

theorem redCKAAuthDFPaperBucketProg_parts_le (B0 q qep : ℕ) (tL : Option ℕ) (par : Bool)
    (hB0 : B0 = (q + 1) * (maxForwardJumps + 1)) (htL : tL.getD 0 ≤ qep + 2) :
    let P := ckas! CryptoGames.SM.Construction.redCKAAuthDFPaperBucketProg
      (q + 1) B0 1 qep maxForwardJumps tL par
    compCostW (ckaOpC B0) ckaSampC ckaQueryC P.init +
      compCostW (ckaOpC B0) ckaSampC ckaQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
    compCostW (ckaOpC B0) ckaSampC ckaQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep :=
  redCKAAuthDFBucketCommon_parts_le true B0 q qep tL par hB0 htL

private theorem hooksPRNGBucketParPaperC_costWBounded (B0 L B qep : ℕ) (tL : Option ℕ)
    (par : Bool) (t : ℕ) :
    CostWEngine.HooksCostWBounded B0 ckaSampC prngQueryC
      (ckas! CryptoGames.SM.Construction.hooksPRNGBucketParPaperC L B (3 + 1) qep tL par t)
      (80 * L + 6 * bits (qep + 1) + 12 * bits (healEpoch tL) + 12 * bits (tL.getD 0) +
        6 * bits t + 25000)
      380500 (20 * B0 + 3 * bits B + 2710500) 200
      (8 * bits (healEpoch tL) + 8 * bits (tL.getD 0) + 20000) where
  startSend_le _ _ _ _ _ _ _ := by
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC]
    rdsl_ub! keeping [optNatLit] using [CostWEngine.optNatLit_costW_le (O' := OO_cka) (ckaOpC B0) tL]
  startRecv_le _ _ _ _ _ _ _ := by
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC]
    rdsl_ub! keeping [optNatLit] using [CostWEngine.optNatLit_costW_le (O' := OO_cka) (ckaOpC B0) tL]
  fsSend_le _ _ _ _ _ _ _ _ := by
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC]; rdsl_ub!
  fsRecv_le _ _ _ _ _ _ _ _ := by
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC]; rdsl_ub!
  commit_le _ _ _ _ _ := by
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC]; rdsl_ub!
  reveal_le _ _ _ _ := by
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC]
    rdsl_ub! keeping [optNatLit] using [CostWEngine.optNatLit_costW_le (O' := OO_cka) (ckaOpC B0) tL]

private theorem hooksPRNGBucketParPaperC_sizeBounded (B0 L B qep : ℕ) (tL : Option ℕ)
    (par : Bool) (t : ℕ) :
    HooksSizeBounded B0 ckaSampS ckaQueryS
      (ckas! CryptoGames.SM.Construction.hooksPRNGBucketParPaperC L B (3 + 1) qep tL par t)
      (bits L + 8 * bits (healEpoch tL) + 5 * bits t + 5 * bits (tL.getD 0) +
        2 * bits (qep + 1) + 17900) 2000 (3 * bits B0 + 2 * bits B + 2000) where
  startSend_le _ _ _ _ _ _ _ := by
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC]
    rdsl_ub! keeping [optNatLit] using [optNatLit_sizeW_le (O' := OO_cka) (ckaOpS B0) tL]
  startRecv_le _ _ _ _ _ _ _ := by
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC]
    rdsl_ub! keeping [optNatLit] using [optNatLit_sizeW_le (O' := OO_cka) (ckaOpS B0) tL]
  fsSend_le _ _ _ _ _ _ _ _ := by
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC]; rdsl_ub!
  fsRecv_le _ _ _ _ _ _ _ _ := by
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC]; rdsl_ub!
  commit_le _ _ _ _ _ := by
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC]; rdsl_ub!
  reveal_le _ _ _ _ := by
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC]
    rdsl_ub! keeping [optNatLit] using [optNatLit_sizeW_le (O' := OO_cka) (ckaOpS B0) tL]

private theorem initPRNGBucketHybridEStateC_costW_le (B0 L Δbucket : ℕ) (tL : Option ℕ)
    (par : Bool) (t : ℕ) {Γ'} (bE : Expr OO_cka Γ' .bool) :
    compCostW (ckaOpC B0) ckaSampC prngQueryC
      (ckas! CryptoGames.SM.Construction.initPRNGBucketHybridEStateC L Δbucket tL par t bE) ≤
      exprCostW (ckaOpC B0) bE + 40 * L + 2 * bits t + 3 * bits Δbucket +
        3 * bits (healEpoch tL) + 3 * bits (tL.getD 0) + 8000 := by
  rdsl_ub! keeping [optNatLit] using [CostWEngine.optNatLit_costW_le (O' := OO_cka) (ckaOpC B0) tL]

private theorem initPRNGBucketHybridEStateC_sizeW_le (B0 L Δbucket : ℕ) (tL : Option ℕ)
    (par : Bool) (t : ℕ) {Γ'} (bE : Expr OO_cka Γ' .bool) :
    compSizeW (ckaOpS B0) ckaSampS ckaQueryS
      (ckas! CryptoGames.SM.Construction.initPRNGBucketHybridEStateC L Δbucket tL par t bE) ≤
      exprSizeW (ckaOpS B0) bE + bits L + 5 * bits Δbucket + 5 * bits (healEpoch tL) +
        5 * bits (tL.getD 0) + 5 * bits t + 8000 := by
  rdsl_ub! keeping [optNatLit] using [optNatLit_sizeW_le (O' := OO_cka) (ckaOpS B0) tL]

private theorem prngBucketInit_costW_le (q : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    compCostW (ckaOpC B0) ckaSampC prngQueryC
      (Comp.bind (Γ := [.unit])
        (ckas! CryptoGames.SM.Construction.initPRNGBucketHybridEStateC (q + 1) (3 + 1) tL par t
          (.bool false))
        (Comp.ret (.pair .unit (.pair .v0 (.none (t := .nat)))))) ≤
      40 * (q + 1) + 2 * bits t + 3 * bits (healEpoch tL) + 3 * bits (tL.getD 0) + 8025 := by
  refine (bind_ret_bucketInit_costW_le _).trans ?_
  have h0 := ckas! initPRNGBucketHybridEStateC_costW_le ((q + 1) * (maxForwardJumps + 1))
    (q + 1) (3 + 1) tL par t (.bool (Γ := [.unit]) false)
  have hb4 : bits (3 + 1) = 3 := rfl
  simp only [rdsl_costW, hb4] at h0
  omega

private theorem prngBucketInit_sizeW_le (q qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (ht : t < qep + 2) (htL : tL.getD 0 ≤ qep + 2) (hqep : qep ≤ 4096 * q + 100000000) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    sW B0 ckaSampS ckaQueryS
      (Comp.bind (Γ := [.unit])
        (ckas! CryptoGames.SM.Construction.initPRNGBucketHybridEStateC (q + 1) (3 + 1) tL par t
          (.bool false))
        (Comp.ret (.pair .unit (.pair .v0 (.none (t := .nat)))))) ≤
      20 * bits (ratchetCostBudget q qep) + 9000 := by
  obtain ⟨hbL, -, -, hbtL, hbtH, -⟩ := bucket_ratchet_bits htL hqep
  have hbt := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := t) (by omega)
  refine (bind_ret_bucketInit_sizeW_le _).trans ?_
  have h0 := ckas! initPRNGBucketHybridEStateC_sizeW_le (Γ' := [.unit])
    ((q + 1) * (maxForwardJumps + 1)) (q + 1) (3 + 1) tL par t (.bool false)
  have hb4 : bits (3 + 1) = 3 := rfl
  simp only [exprSizeW_bool, hb4] at h0
  omega

private theorem redPRNGAuthDFBucketHybridProg_parts_le (B0 q qep : ℕ) (tL : Option ℕ) (par : Bool)
    (t : ℕ) (hB0 : B0 = (q + 1) * (maxForwardJumps + 1))
    (ht : t < qep + 2) (htL : tL.getD 0 ≤ qep + 2) :
    let P := ckas! CryptoGames.SM.Construction.redPRNGAuthDFBucketHybridProg
      (q + 1) B0 1 qep maxForwardJumps tL par t
    cW B0 ckaSampC prngQueryC P.init + cW B0 ckaSampC prngQueryC P.finish + 100000 ≤
        fig8AtomicStepBound q qep ∧
    cW B0 ckaSampC prngQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  subst hB0
  intro P
  have hqep1 := bits_succ_le qep
  have ht_bits := bits_le_bits_qep_add (x := t) (qep := qep) (by omega)
  have htL_bits := bits_le_bits_qep_add (x := tL.getD 0) (qep := qep) (by omega)
  have htH_bits := CostWEngine.bits_healEpoch_le_getD tL
  constructor
  · have hiW := ckas! prngBucketInit_costW_le q tL par t
    have hfW := cka! bucketFinish0C_costW_le
      (CryptoGames.PRFPRNG.prngIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK)
      (vpT' (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs))
      (@CryptoGames.SM.Construction.prngBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E)
      ((q + 1) * (maxForwardJumps + 1)) ckaSampC prngQueryC (q + 1) tL
    unfold fig8AtomicStepBound
    dsimp only [P, CryptoGames.SM.Construction.redPRNGAuthDFBucketHybridProg,
      CryptoGames.SM.Construction.redPRNGAuthDFBucketHybridProgGen, bucketFinish0C] at hiW hfW ⊢
    omega
  · have hbB := bits_le_add_one ((q + 1) * (maxForwardJumps + 1))
    refine bucketHandleC_compCostW_le_fig8AtomicStepBound false _ q qep tL par htL
      (ckas! hooksPRNGBucketParPaperC_costWBounded _ (q + 1) _ qep tL par t) ?_
    have hLB : 2 * (q + 1) ≤ (q + 1) * (maxForwardJumps + 1) := by unfold maxForwardJumps; omega
    generalize (q + 1) * (maxForwardJumps + 1) = Bv at hbB hLB ⊢
    omega

private theorem redPRNGAuthDFBucketHybridProg_size_le (B0 q qep : ℕ) (tL : Option ℕ) (par : Bool)
    (t : ℕ) (hB0 : B0 = (q + 1) * (maxForwardJumps + 1))
    (ht : t < qep + 2) (htL : tL.getD 0 ≤ qep + 2) (hqep : qep ≤ 4096 * q + 100000000) :
    let P := ckas! CryptoGames.SM.Construction.redPRNGAuthDFBucketHybridProg
      (q + 1) B0 1 qep maxForwardJumps tL par t
    sW B0 ckaSampS ckaQueryS P.init + sW B0 ckaSampS ckaQueryS P.handle +
      sW B0 ckaSampS ckaQueryS P.finish + 520 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  subst hB0
  intro P
  have hqep1 := bits_succ_le qep
  obtain ⟨hbL, hbqep, -, hbtL, hbtH, hbB⟩ := bucket_ratchet_bits htL hqep
  have hbt := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := t) (by omega)
  have hi := ckas! prngBucketInit_sizeW_le q qep tL par t ht htL hqep
  have hh : sW ((q + 1) * (maxForwardJumps + 1)) ckaSampS ckaQueryS P.handle ≤
      500 * bits (ratchetCostBudget q qep) + 240000 :=
    bucketHandleC_sizeW_le_ratchet false _ q qep tL par htL hqep
      ((ckas! hooksPRNGBucketParPaperC_sizeBounded ((q + 1) * (maxForwardJumps + 1)) (q + 1)
          ((q + 1) * (maxForwardJumps + 1)) qep tL par t).mono (by omega) le_rfl (by omega))
  have hf : sW ((q + 1) * (maxForwardJumps + 1)) ckaSampS ckaQueryS P.finish ≤
      10 * bits (q + 1) + 4 * bits (tL.getD 0) + 700 :=
    cka! bucketFinish0C_sizeW_le
      (CryptoGames.PRFPRNG.prngIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK)
      (vpT' (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs))
      (@CryptoGames.SM.Construction.prngBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E)
      ((q + 1) * (maxForwardJumps + 1)) ckaSampS ckaQueryS (q + 1) tL
  dsimp only [P, CryptoGames.SM.Construction.redPRNGAuthDFBucketHybridProg,
    CryptoGames.SM.Construction.redPRNGAuthDFBucketHybridProgGen] at hi hh hf ⊢
  exact size_le_ratchetSizeBudget (C₀ := 300000) (C₁ := 1100) (by decide) (by decide) (by omega)

section SplitBucketBounds

private theorem hooksPRNGBucketSplitPaperC_costWBounded (B0 L B qep : ℕ) (tL : Option ℕ)
    (par gMain : Bool) (t0 : ℕ) :
    CostWEngine.HooksCostWBounded B0 ckaSampC prngQueryC
      (ckas! CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC L B (3 + 1) qep tL par gMain t0)
      (80 * L + 6 * bits (qep + 1) + 12 * bits (healEpoch tL) + 12 * bits (tL.getD 0) +
        6 * bits t0 + 25000)
      380500 (20 * B0 + 3 * bits B + 2710500) 200
      (8 * bits (healEpoch tL) + 8 * bits (tL.getD 0) + 20000) where
  startSend_le := (ckas! hooksPRNGBucketParPaperC_costWBounded B0 L B qep tL par t0).startSend_le
  startRecv_le h ctx p tE γv σ tn := by
    cases gMain
    · exact (ckas! hooksPRNGBucketParPaperC_costWBounded B0 L B qep tL par t0).startRecv_le
        h ctx p tE γv σ tn
    · dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC,
        CryptoGames.SM.Construction.prngBucketStartRecvSplitC]
      rdsl_ub! keeping [optNatLit]
        using [CostWEngine.optNatLit_costW_le (O' := OO_cka) (ckaOpC B0) tL]
  fsSend_le := (ckas! hooksPRNGBucketParPaperC_costWBounded B0 L B qep tL par t0).fsSend_le
  fsRecv_le := (ckas! hooksPRNGBucketParPaperC_costWBounded B0 L B qep tL par t0).fsRecv_le
  commit_le := (ckas! hooksPRNGBucketParPaperC_costWBounded B0 L B qep tL par t0).commit_le
  reveal_le h ctx p vp := by
    cases gMain
    · dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC,
        CryptoGames.SM.Construction.prngBucketRevealSplitC]
      rdsl_ub! keeping [optNatLit]
        using [CostWEngine.optNatLit_costW_le (O' := OO_cka) (ckaOpC B0) tL]
    · exact (ckas! hooksPRNGBucketParPaperC_costWBounded B0 L B qep tL par t0).reveal_le h ctx p vp

private theorem hooksPRNGBucketSplitPaperC_sizeBounded (B0 L B qep : ℕ) (tL : Option ℕ)
    (par gMain : Bool) (t0 : ℕ) :
    HooksSizeBounded B0 ckaSampS ckaQueryS
      (ckas! CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC L B (3 + 1) qep tL par gMain t0)
      (bits L + 8 * bits (healEpoch tL) + 5 * bits t0 + 5 * bits (tL.getD 0) +
        2 * bits (qep + 1) + 17900) 2000 (3 * bits B0 + 2 * bits B + 2000) where
  startSend_le := (ckas! hooksPRNGBucketParPaperC_sizeBounded B0 L B qep tL par t0).startSend_le
  startRecv_le h ctx p tE γv σ tn := by
    cases gMain
    · exact (ckas! hooksPRNGBucketParPaperC_sizeBounded B0 L B qep tL par t0).startRecv_le
        h ctx p tE γv σ tn
    · dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC,
        CryptoGames.SM.Construction.prngBucketStartRecvSplitC]
      rdsl_ub! keeping [optNatLit] using [optNatLit_sizeW_le (O' := OO_cka) (ckaOpS B0) tL]
  fsSend_le := (ckas! hooksPRNGBucketParPaperC_sizeBounded B0 L B qep tL par t0).fsSend_le
  fsRecv_le := (ckas! hooksPRNGBucketParPaperC_sizeBounded B0 L B qep tL par t0).fsRecv_le
  commit_le := (ckas! hooksPRNGBucketParPaperC_sizeBounded B0 L B qep tL par t0).commit_le
  reveal_le h ctx p vp := by
    cases gMain
    · dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC,
        CryptoGames.SM.Construction.prngBucketRevealSplitC]
      rdsl_ub! keeping [optNatLit] using [optNatLit_sizeW_le (O' := OO_cka) (ckaOpS B0) tL]
    · exact (ckas! hooksPRNGBucketParPaperC_sizeBounded B0 L B qep tL par t0).reveal_le h ctx p vp

private theorem redPRNGAuthDFPaperBucketSplitProg_parts_le (B0 q qep : ℕ) (tL : Option ℕ)
    (par gMain : Bool) (t0 : ℕ) (hB0 : B0 = (q + 1) * (maxForwardJumps + 1))
    (ht0 : t0 < qep + 2) (htL : tL.getD 0 ≤ qep + 2) :
    let P := ckas! CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg
      (q + 1) B0 1 qep maxForwardJumps tL par gMain t0
    cW B0 ckaSampC prngQueryC P.init + cW B0 ckaSampC prngQueryC P.finish + 100000 ≤
        fig8AtomicStepBound q qep ∧
    cW B0 ckaSampC prngQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  subst hB0
  intro P
  let Bv := (q + 1) * (maxForwardJumps + 1)
  have hqep1 := bits_succ_le qep
  have ht0_bits := bits_le_bits_qep_add (x := t0) (qep := qep) (by omega)
  have htL_bits := bits_le_bits_qep_add (x := tL.getD 0) (qep := qep) (by omega)
  have htH_bits := CostWEngine.bits_healEpoch_le_getD tL
  constructor
  · have hiW := ckas! prngBucketInit_costW_le q tL par t0
    have hfW : cW Bv ckaSampC prngQueryC P.finish ≤ 160 * (q + 1) + bits (tL.getD 0) + bits t0 + 400 := by
      dsimp only [P, CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg,
        CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProgGen]
      rdsl_ub! keeping [cAuthOKE, optNatLit]
        using [cka! CostWEngine.cAuthOKE3_costW_le Bv (q + 1),
          CostWEngine.optNatLit_costW_le (O' := OO_cka) (ckaOpC Bv) tL]
    unfold fig8AtomicStepBound
    dsimp only [P, Bv, CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg,
      CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProgGen] at hiW hfW ⊢
    omega
  · have hhk0 := ckas! hooksPRNGBucketSplitPaperC_costWBounded Bv (q + 1) Bv qep tL par gMain t0
    have hrv := @hhk0.reveal_le
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC] at hrv
    have hca : ∀ {Γ'} {vpT : Ty S_cka} (g : Expr OO_cka Γ' (cGsTy vpT)) (p : Expr OO_cka Γ' .bool),
        eW Bv (cCorrAllowedPaperE (q + 1) g p) ≤ eW Bv g + eW Bv p + 250 * (q + 1) + 100 :=
      fun g p => cka! corrAllowedChoiceE_costW_le Bv true (q + 1) g p
    have hcfg0 : ∀ {Γ'} (e : Expr OO_cka Γ' .nat),
        eW Bv ((CryptoGames.SM.Construction.bucketParPaperAuthCfgEC (3 + 1) tL par).injectFullE e) ≤
          4 * eW Bv e + (3 * bits (tL.getD 0) + 120) :=
      fun e => cka! validGuessBucketParPaperE_costW_le Bv tL par e
    have h1 : ∀ a b c : ℕ, a + max b c = max (a + b) (a + c) := fun _ _ _ => by omega
    have h2 : ∀ a b c : ℕ, max a b + c = max (a + c) (b + c) := fun _ _ _ => by omega
    have hhW : cW Bv ckaSampC prngQueryC P.handle ≤
        20 * Bv + 3 * bits Bv + 7100 * (q + 1) + 5 * bits qep + 6 * bits (qep + 1) +
        20 * bits (healEpoch tL) + 25 * bits (tL.getD 0) + 6 * bits t0 +
        bits maxForwardJumps + 2900000 := by
      dsimp only [P, Bv, CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg,
        CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProgGen] at hhk0 hrv hca hcfg0 ⊢
      rdsl_ub_step! keeping [cEpMgmtE, vSendC, cRecordE, deliverEC, injectEC, cCorrAllowedPaperE,
          cAfterCorrE, CryptoGames.SM.Construction.prngBucketRevealSplitC, deliverForgeEC]
        using [cka! CostWEngine.cEpMgmtE3_costW_le _ qep, CostWEngine.vSendC_costW_le _ hhk0,
          cka! CostWEngine.cRecordE3_costW_le _ (q + 1),
          deliverEC_cfg_costW_le _ (q + 1) maxForwardJumps _ hhk0,
          injectEC_cfg_costW_le _ (q + 1) qep _ _ hcfg0 hhk0, hca,
          cka! CostWEngine.cAfterCorrE_costW_le _ (q + 1), hrv,
          deliverForgeEC_cfg_costW_le _ (q + 1) qep _ _ hcfg0 hhk0]
      simp only [h1, h2, max_le_iff]
      repeat' constructor <;> omega
    have hbB := bits_le_add_one Bv
    have hbm : bits maxForwardJumps = 15 := by decide
    unfold fig8AtomicStepBound
    dsimp only [Bv] at hhW hbB ⊢
    generalize (q + 1) * (maxForwardJumps + 1) = B' at hhW hbB ⊢
    generalize (q + 1) * (3 * bits qep + 60) = Lbq at ⊢
    omega

private theorem redPRNGAuthDFPaperBucketSplitProg_size_le (B0 q qep : ℕ) (tL : Option ℕ)
    (par gMain : Bool) (t0 : ℕ) (hB0 : B0 = (q + 1) * (maxForwardJumps + 1))
    (ht0 : t0 < qep + 2) (htL : tL.getD 0 ≤ qep + 2) (hqep : qep ≤ 4096 * q + 100000000) :
    let P := ckas! CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg
      (q + 1) B0 1 qep maxForwardJumps tL par gMain t0
    sW B0 ckaSampS ckaQueryS P.init + sW B0 ckaSampS ckaQueryS P.handle +
      sW B0 ckaSampS ckaQueryS P.finish + 520 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  subst hB0
  intro P
  let Bv := (q + 1) * (maxForwardJumps + 1)
  have hqep1 := bits_succ_le qep
  obtain ⟨hbL, hbqep, hbm, hbtL, hbtH, hbB⟩ := bucket_ratchet_bits htL hqep
  have hbt0 := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := t0) (by omega)
  have hi := ckas! prngBucketInit_sizeW_le q qep tL par t0 ht0 htL hqep
  have hf : sW Bv ckaSampS ckaQueryS P.finish ≤ 18 * bits (ratchetCostBudget q qep) + 700 := by
    have h0 : sW Bv ckaSampS ckaQueryS P.finish ≤
        10 * bits (q + 1) + 4 * bits (tL.getD 0) + 2 * bits t0 + 650 := by
      dsimp only [P, CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg,
        CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProgGen]
      rdsl_ub! keeping [optNatLit] using [optNatLit_sizeW_le (O' := OO_cka) (ckaOpS Bv) tL]
    omega
  have hh : sW Bv ckaSampS ckaQueryS P.handle ≤ 500 * bits (ratchetCostBudget q qep) + 240000 := by
    have hhk : HooksSizeBounded Bv ckaSampS ckaQueryS
        (ckas! CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC (q + 1) Bv (3 + 1) qep tL par gMain t0)
        (30 * bits (ratchetCostBudget q qep) + 18000) 2000
        (5 * bits (ratchetCostBudget q qep) + 2000) :=
      (ckas! hooksPRNGBucketSplitPaperC_sizeBounded Bv (q + 1) Bv qep tL par gMain t0).mono
        (by omega) le_rfl (by dsimp [Bv]; omega)
    have hrv := @hhk.reveal_le
    dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC] at hrv
    have hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat),
        esW Bv ((CryptoGames.SM.Construction.bucketParPaperAuthCfgEC (3 + 1) tL par).injectFullE e) ≤
          4 * esW Bv e + (4 * bits (tL.getD 0) + 150) :=
      fun e => cka! validGuessBucketParPaperE_sizeW_le Bv tL par e
    have hca : ∀ {Γ'} {vpT : Ty S_cka} (g : Expr OO_cka Γ' (cGsTy vpT)) (p : Expr OO_cka Γ' .bool),
        esW Bv (cCorrAllowedPaperE (q + 1) g p) ≤ 2 * (esW Bv g + esW Bv p) + 4 * bits (q + 1) + 200 :=
      fun g p => cka! corrAllowedChoiceE_sizeW_le Bv true (q + 1) g p
    have hS : sW Bv ckaSampS ckaQueryS P.handle ≤
        10 * (30 * bits (ratchetCostBudget q qep) + 18000) + 2 * 2000 +
        4 * (5 * bits (ratchetCostBudget q qep) + 2000) +
        60 * bits (q + 1) + 20 * bits qep + 10 * bits maxForwardJumps +
        8 * (4 * bits (tL.getD 0) + 150) + 40000 := by
      dsimp only [P, Bv, CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg,
        CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProgGen] at hhk hrv hcfg hca ⊢
      rdsl_ub! keeping [cEpMgmtE, vSendC, cRecordE, deliverEC, injectEC, cCorrAllowedPaperE,
          cAfterCorrE, CryptoGames.SM.Construction.prngBucketRevealSplitC, deliverForgeEC]
        using [hqep1, cka! CostWEngine.cEpMgmtE3_sizeW_le _ qep, vSendC_sizeW_le _ _ _ _ hhk,
          cka! CostWEngine.cRecordE3_sizeW_le _ (q + 1),
          deliverEC_any_sizeW_le _ _ _ _ (q + 1) maxForwardJumps _ hhk,
          injectEC_anyCfg_sizeW_le _ _ _ _ (q + 1) (2 + 1) qep _ (by omega) _ hcfg hhk, hca,
          cka! CostWEngine.cAfterCorrE_sizeW_le _ (q + 1), hrv,
          deliverForgeEC_anyCfg_sizeW_le _ _ _ _ (q + 1) (2 + 1) qep _ (by omega) _ hcfg hhk]
    exact hS.trans (by omega)
  dsimp only [P, Bv, CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg,
    CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProgGen] at hi hh hf ⊢
  exact size_le_ratchetSizeBudget (C₀ := 300000) (C₁ := 1100) (by decide) (by decide) (by omega)

end SplitBucketBounds

end GenericEngineBounds

/-! ## 4. Concrete `[B8]` `(tL, par)`-Bucket Atomic Programs & `GRedBounded` Certificates -/

section BucketConcreteAtomicProgs

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
  (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)

local instance : Inhabited Pt := ⟨0⟩

local notation "Fig8SpecDF'" =>
  CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
    (BitVec 256) (Fig8C Pt)

@[expose] def redCKAAuthDFBucketAtomicProg (qep q : ℕ) (tL : Option ℕ) (par : Bool) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (ckaTargetIface ℓ Pt)
      Fig8SpecDF' (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  Bundles.compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
    (CryptoGames.SM.Construction.redCKAAuthDFBucketProg (q + 1) B0 1 qep maxForwardJumps tL par)

@[expose] def redCKAAuthDFPaperBucketAtomicProg (qep q : ℕ) (tL : Option ℕ) (par : Bool) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (ckaTargetIface ℓ Pt)
      Fig8SpecDF' (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  Bundles.compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
    (CryptoGames.SM.Construction.redCKAAuthDFPaperBucketProg
      (q + 1) B0 1 qep maxForwardJumps tL par)

@[expose] def redPRNGAuthDFBucketHybridAtomicProg (qep q : ℕ) (tL : Option ℕ) (par : Bool)
    (t : ℕ) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (prngTargetIface ℓ Pt)
      Fig8SpecDF' (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  Bundles.compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
    (CryptoGames.SM.Construction.redPRNGAuthDFBucketHybridProg
      (q + 1) B0 1 qep maxForwardJumps tL par t)

@[expose] def redPRNGAuthDFPaperBucketHybridAtomicProg (qep q : ℕ) (tL : Option ℕ) (par : Bool)
    (t : ℕ) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (prngTargetIface ℓ Pt)
      Fig8SpecDF' (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  let tH : ℕ := healEpoch tL
  if CryptoGames.SM.Construction.DeliverForge.isActiveBucketEpoch (3 + 1) tL par t then
    Bundles.compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
      (CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg
        (q + 1) B0 1 qep maxForwardJumps tL par false t)
  else if decide (tH < t) &&
      CryptoGames.SM.Construction.DeliverForge.isActiveBucketEpoch (3 + 1) tL par (t - 1) then
    Bundles.compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
      (CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg
        (q + 1) B0 1 qep maxForwardJumps tL par true (t - 1))
  else
    dummyPrngStage2AtomicProg Dh encPt C ℓ encT idOf lam

theorem redCKAAuthDFBucketAtomicProg_gRedBounded (qep q : ℕ) (tL : Option ℕ) (par : Bool)
    (htL : tL.getD 0 ≤ qep + 2 := by omega)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (redCKAAuthDFBucketAtomicProg Dh encPt C ℓ encT idOf lam qep q tL par)
      (fun _ => 1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q qep) := by
  dsimp only [redCKAAuthDFBucketAtomicProg]
  exact DFProgBoundsBase.compileCkaDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep
    (2 + 2 * q) (redCKAAuthDFBucketCommon_parts_le false _ q qep tL par rfl htL)
    (redCKAAuthDFBucketCommon_size_le false _ q qep tL par rfl htL hqep)
    (by rw [CryptoGames.SM.Construction.redCKAAuthDFBucketProg_totalQueries]; omega)

theorem redCKAAuthDFPaperBucketAtomicProg_gRedBounded (qep q : ℕ) (tL : Option ℕ) (par : Bool)
    (htL : tL.getD 0 ≤ qep + 2 := by omega)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (redCKAAuthDFPaperBucketAtomicProg Dh encPt C ℓ encT idOf lam qep q tL par)
      (fun _ => 1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q qep) := by
  dsimp only [redCKAAuthDFPaperBucketAtomicProg]
  exact DFProgBoundsBase.compileCkaDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep
    (2 + 2 * q) (redCKAAuthDFPaperBucketProg_parts_le _ q qep tL par rfl htL)
    (redCKAAuthDFBucketCommon_size_le true _ q qep tL par rfl htL hqep)
    (by rw [CryptoGames.SM.Construction.redCKAAuthDFPaperBucketProg_totalQueries]; omega)

theorem redPRNGAuthDFBucketHybridAtomicProg_gRedBounded (qep q : ℕ) (tL : Option ℕ) (par : Bool)
    (t : ℕ) (ht : t < qep + 2 := by omega) (htL : tL.getD 0 ≤ qep + 2 := by omega)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (redPRNGAuthDFBucketHybridAtomicProg Dh encPt C ℓ encT idOf lam qep q tL par t)
      (fun _ => 1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q qep) := by
  dsimp only [redPRNGAuthDFBucketHybridAtomicProg]
  exact DFProgBoundsBase.compilePrngDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep
    (2 + 2 * q) (redPRNGAuthDFBucketHybridProg_parts_le _ q qep tL par t rfl ht htL)
    (redPRNGAuthDFBucketHybridProg_size_le _ q qep tL par t rfl ht htL hqep)
    (by rw [CryptoGames.SM.Construction.redPRNGAuthDFBucketHybridProg_totalQueries]; omega)

private theorem redPRNGAuthDFPaperBucketSplit_gRedBounded (qep q : ℕ) (tL : Option ℕ)
    (par gMain : Bool) (t0 : ℕ) (ht0 : t0 < qep + 2) (htL : tL.getD 0 ≤ qep + 2)
    (hqep : qep ≤ 4096 * q + 100000000) :
    GRedBounded (Bundles.compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam
      ((q + 1) * (maxForwardJumps + 1))
      (CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg
        (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep maxForwardJumps tL par gMain t0))
      (fun _ => 1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q qep) :=
  DFProgBoundsBase.compilePrngDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep
    (2 + 2 * q) (redPRNGAuthDFPaperBucketSplitProg_parts_le _ q qep tL par gMain t0 rfl ht0 htL)
    (redPRNGAuthDFPaperBucketSplitProg_size_le _ q qep tL par gMain t0 rfl ht0 htL hqep)
    (by rw [CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg,
            CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProgGen_totalQueries]; omega)

theorem redPRNGAuthDFPaperBucketHybridAtomicProg_gRedBounded (qep q : ℕ) (tL : Option ℕ)
    (par : Bool) (t : ℕ) (ht : t < qep + 2 := by omega) (htL : tL.getD 0 ≤ qep + 2 := by omega)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (redPRNGAuthDFPaperBucketHybridAtomicProg Dh encPt C ℓ encT idOf lam qep q tL par t)
      (fun _ => 1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q qep) := by
  unfold redPRNGAuthDFPaperBucketHybridAtomicProg
  dsimp only
  split_ifs
  · exact redPRNGAuthDFPaperBucketSplit_gRedBounded Dh encPt C ℓ encT idOf lam qep q tL par false t
      ht htL hqep
  · exact redPRNGAuthDFPaperBucketSplit_gRedBounded Dh encPt C ℓ encT idOf lam qep q tL par true
      (t - 1) (by omega) htL hqep
  · exact dummyPrngStage2AtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam qep q (2 + 2 * q)

end BucketConcreteAtomicProgs

end -- public section

end Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
