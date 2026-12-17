/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import AnswersInSInvQ appears in exported answersInSInvQ_cntSim_sess
public import Computational.Proofs.WordRAM.Compile.ReSampDist  -- proof-setup: allow-public-import DEqS appears in exported deqS_simAdv_sess
public import Computational.Proofs.WordRAM.Form1.ModelRunSim  -- proof-setup: allow-public-import cntSim appears in exported fst_run_simulateQ_cntSim_sess and answersInSInvQ_cntSim_sess
public import Computational.Proofs.WordRAM.Session.AutoSessRestOps  -- proof-setup: allow-public-import exprOpCount and compOpSampCount are re-exported
public import Computational.Proofs.WordRAM.Session.ChainLink  -- proof-setup: allow-public-import v1SpkHaltedTier1 and v1SessionRedsHaltedClamped appear in exported RedOps/size/cost/query theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps  -- proof-setup: allow-public-import sessOkOpB, pureOkOpB, and sessSpqrExtCode appear in exported RedOps/RedGenOK1 theorems
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.E2E.Dsl.DrSessionSimSend
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog
import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier1Tight
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Prog
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step
import Computational.Proofs.Game.PromotedCostedReds.SessionCostExactDefs
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
import Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps
import Computational.Proofs.WordRAM.Session.SpkWidthCapOps
import Computational.Proofs.WordRAM.Session.WireBijIso
import Mathlib.Tactic.Linarith

/-!
# Operator Coverage, Size/Phase-Cost Bounds, and `wOpSamp` Query Bounds for SPK & OuterCoin (`Session/SpkOuterCoinRedOps`)

**Not trusted.** Discharges static AST obligations across all five `SessG ℓ` reductions in
`SpkOuterCoinSliceTier1` (`epoch0Red`, `uniformStartRed`, `spkLeakRed`, `hop2PrgRedK`, `hop2PrfRedK`):

1. **`reSamp_liftSessCoinBaseRed_redOps_spqrSplit` & unconditional `RedOps sessOkOpB` (§1)**.
2. **Exact `size`, `init.cost`, `handle.cost`, and `finish.cost` bounds under `RAMWordWindow` +
   `RAMWidthOK` (§2)**.
3. **Shared `cntSim`/`DEqS` bridge, generalized `exprOpCount`/`compOpSampCount` query bounds
   (reused by `SpkHop2WOpBound`), `compileSessBaseAdv_runAdv_of_wOpSamp`, and unconditional
   `spkHopBudgetN` bound on `spkLeakRed` (§3)**.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (boolEq isSomeE orE otherE pGet)
open CryptoVerification.E2E (Bytes spkHopBudgetN spkSwapHybridCount v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (PtPrfG SessPrimArgs advCls advWire runAdv sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec GameWireCodec RAMMacros RAMWidthOK RAMWordWindow ramLiftCoins)
open MainSecurity.RAMBound (unifBridge)
open ReductionDsl (AtomicUnifBase B BV256 Comp CostedReduction Expr GameCodec GhostStT Iface Ops
  Sig Ty Var atomicSamplers atomicSessionOps atomicSig bits bits_mono coinOnlyIface
  extractPtPrfBaseIface extractPtPrfIface isGameQuery)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps

open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC drSendC e2eSamIfNec512C)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (decEncCheckE e2eAfterCorrAllowedE
  e2eCorrAllowedE e2eCorrOKE e2eGsSt e2eGsTy e2eGsWin e2eInTransitE e2eInWindowE e2eSafeInjE
  parsePreKeyWireE ratchetKeyAdmissibleE smRCorrE smRRecvE wireInnerBytesE)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drReceiveC)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCurveOp e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (coinE2EIface
  coinE2ESamplers drReceiveAtomicC emptyE2EIface liftCompCoins liftCompEmpty liftCurveOpExpr
  liftExpr liftOpExpr liftPureOpExpr liftTy renComp renExpr sessCurveOp sessPureOp wk1Comp
  wk1Expr zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog (epoch0DistinguisherProgHalted
  epoch0DistinguisherProgHaltedReal epoch0DistinguisherProgHalted_size_raw_le
  initEpoch0GsTrackC_cost)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step (cost_epoch0HaltedFinishE_le
  epoch0OracleStepTrackC epoch0OracleStepTrackC_cost)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg (hop2GameTrackRed
  size_hop2StepTrackC spkHop2PrfProgHaltedReal spkHop2PrfProgHaltedTier1 spkHop2PrgProgHaltedReal
  spkHop2PrgProgHaltedTier1)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (hop2InitBodyTrackC
  hop2InitPrfTrackC hop2StepTrackC hstBase size_hop2InitBodyTrackC_le size_hop2InitPrfTrackC_le)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier1Tight (
  cost_hop2InitBodyTrackC_tight cost_hop2InitPrfTrackC_tight cost_hop2StepTrackC_tight)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg (spkLeakRedHaltedTier1
  spkLeakRedRInProgHaltedReal spkLeakRedRInProgHaltedReal_handle_cost
  spkLeakRedRInProgHaltedReal_handle_size spkLeakRedRInProgHaltedReal_init_cost
  spkLeakRedRInProgHaltedReal_init_size)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep (spkStepHaltedC
  spkStepHaltedC_cost_tier1)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub (sendGate1E2EE
  sendGate2E2EE sendPostE2EE sendPrepInE2EE spkDlArmHaltedC spkInitHaltedC
  spkInitHaltedC_cost_tier1 spkInitHaltedC_size_le spkSendOrChallHaltedC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Prog (
  cost_uniformStartHaltedFinishE_le size_uniformStartHaltedFinishE_le uniformStartRedHalted
  uniformStartRedHaltedReal)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step (r1OracleStepTrackC
  r1OracleStepTrackC_cost r1OracleStepTrackC_size_le)
open Computational.Proofs.Game.PromotedCostedReds.SessionCostExactDefs (exprAllOps)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (dummyBoolSessionRed)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (auxBad prfOracleMode
  prgCoinMode stAux)
open Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs (dlPostE2EE dlPreE2EE
  ijPostE2EE ijPreE2EE spkIjArmC)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed WireBij guardQ liftC liftE
  liftRed qFree simulateQ_liftRed_eval withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedHalt (mkSpkCostedRedsHalted_hop2PrfRedK_of_lt
  mkSpkCostedRedsHalted_hop2PrgRedK_of_lt mkSpkCostedRedsHalted_spkLeakRed qepClamp)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (e2eOps e2eSig)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompileSim (AnswersInSInvQ compileRedB
  compileRedB_eval_eqR_stateful_q)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono TblPostOps compOps_liftC)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn compOps_reSampC reSampI reSampR
  totalQueries_reSampR)
open Computational.Proofs.WordRAM.Compile.ReSampDist (DEqS eval_reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampR_deq)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (SimBound cntSim
  run_simulateQ_cntSim_query_bind simBound_of_isQueryBoundP simulateQ_capQ_eq_of_simBound)
open Computational.Proofs.WordRAM.Session.ChainLink (v1SpkHaltedTier1)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (atomicSessionOps_cost_pos
  liftC_queries_wOpSamp_le_cost wOpSamp wOpSamp_inl wOpSamp_inr_inl wOpSamp_inr_inr)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ compileJ_eval_wire)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (ansOK_sessPt_simAdv
  compileRedB_reSampR liftRed_totalQueries_wBaseQ_eq liftSessBaseRed liftSessBaseRed_eval
  liftSessBaseRed_totalQueries liftSessCoinBaseRed ptStbl ptStblC reSampEC sessBaseIface
  sessBaseReSampFn sessBaseReSampWireBij sessCoinBaseIface sessTblC wBaseQ withAtomicSmp)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq advCoin)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (pureOkOpB sessOkOpB)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseAdvSimHoles SessBaseRedParams
  compileSessBaseAdv)
open Computational.Proofs.WordRAM.Session.SpkExtCode (sessLiftOpPred
  sessionRAMTimeMax_fits_headroom v1SessionRedsHaltedClamped_epoch0Red
  v1SessionRedsHaltedClamped_uniformStartRed)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps (compOps_dropSamplePtC_coin_cap
  v1SessionRedsHaltedClamped_epoch0Red_capOps v1SessionRedsHaltedClamped_uniformStartRed_capOps
  v1SpkHaltedTier1_hop2PrfRedK_capOps v1SpkHaltedTier1_hop2PrgRedK_capOps
  v1SpkHaltedTier1_spkLeakRed_capOps)
open Computational.Proofs.WordRAM.Session.SpkWidthCapOps (spkCapOpB_imp_sessOkOpB)
open Computational.Proofs.WordRAM.Session.WireBijIso.WireIso (ofBij ofBij_bridge)

/-! ## §1. Post-Lift `RedOps` for `sessCoinBaseRed` & Five Unconditional `RedOps sessOkOpB` -/

section CoinLiftBridge

private theorem redOps_mono_local {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    {P Q : O.Op → Prop} (h : ∀ o, P o → Q o)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (hr : RedOps P R) : RedOps Q R :=
  ⟨CompOps.mono h _ hr.1, CompOps.mono h _ hr.2.1, CompOps.mono h _ hr.2.2⟩

/-- **`reSampR` + `liftSessCoinBaseRed` maps `RedOps sessOkOpB` to `sessLiftOpPred pureOkOpB`.** -/
theorem reSamp_liftSessCoinBaseRed_redOps_spqrSplit {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (f : SampFn (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => sessOkOpB o = true) R) :
    RedOps (sessLiftOpPred (fun o => pureOkOpB o = true))
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)) := by
  let P_pure : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Prop :=
    sessLiftOpPred (fun o => pureOkOpB o = true)
  have hPost : TblPostOps P_pure (sessTblC ℓ Pt C K Dh encPt encT decT lam) := by
    rintro ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o) ho
    · exact nomatch ho
    all_goals trivial
  have hOr : ∀ o, sessOkOpB o = true →
      (sessTblC ℓ Pt C K Dh encPt encT decT lam o).isSome = true ∨ P_pure o := by
    rintro ((((p | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | _) hQ
    · exact Or.inr hQ
    all_goals exact Or.inl rfl
  have hlift := fun {Γ t} (c : Comp _ (coinOnlyIface ℓ Pt) Γ t) hc =>
    compOps_liftC (I := coinOnlyIface ℓ Pt) (Emb := LiftCompileSessPt.coinEmb (sessPrimSpec ℓ Pt))
      (tbl := sessTblC ℓ Pt C K Dh encPt encT decT lam) (stbl := ptStblC ℓ Pt)
      hPost c (CompOps.mono hOr c hc)
  have hb : RedOps P_pure (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R) :=
    ⟨compOps_dropSamplePtC_coin_cap P_pure _ _ (hlift R.init h.1),
      compOps_dropSamplePtC_coin_cap P_pure _ _ (hlift R.handle h.2.1),
      compOps_dropSamplePtC_coin_cap P_pure _ _ (hlift R.finish h.2.2)⟩
  exact ⟨(compOps_reSampC f P_pure _).mpr hb.1, (compOps_reSampC f P_pure _).mpr hb.2.1,
    (compOps_reSampC f P_pure _).mpr hb.2.2⟩

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

theorem v1SessionRedsHaltedClamped_epoch0Red_redOps_spqrSplit
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => sessOkOpB o = true)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).epoch0Red :=
  redOps_mono_local spkCapOpB_imp_sessOkOpB _
    (v1SessionRedsHaltedClamped_epoch0Red_capOps C K idA idB Dh encPt encT decT lam qep q)

theorem v1SessionRedsHaltedClamped_uniformStartRed_redOps_spqrSplit
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => sessOkOpB o = true)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).uniformStartRed :=
  redOps_mono_local spkCapOpB_imp_sessOkOpB _
    (v1SessionRedsHaltedClamped_uniformStartRed_capOps C K idA idB Dh encPt encT decT lam qep q)

theorem v1SpkHaltedTier1_spkLeakRed_redOps_spqrSplit
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => sessOkOpB o = true)
      (v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).spkLeakRed :=
  redOps_mono_local spkCapOpB_imp_sessOkOpB _
    (v1SpkHaltedTier1_spkLeakRed_capOps C K idA idB Dh encPt encT decT lam qep q)

theorem v1SpkHaltedTier1_hop2PrgRedK_redOps_spqrSplit
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) {k : ℕ} (hk : k < spkSwapHybridCount) :
    RedOps (fun o => sessOkOpB o = true)
      ((v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).hop2PrgRedK k) :=
  redOps_mono_local spkCapOpB_imp_sessOkOpB _
    (v1SpkHaltedTier1_hop2PrgRedK_capOps C K idA idB Dh encPt encT decT lam qep q hk)

theorem v1SpkHaltedTier1_hop2PrfRedK_redOps_spqrSplit
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) {k : ℕ} (hk : k < spkSwapHybridCount) :
    RedOps (fun o => sessOkOpB o = true)
      ((v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).hop2PrfRedK k) :=
  redOps_mono_local spkCapOpB_imp_sessOkOpB _
    (v1SpkHaltedTier1_hop2PrfRedK_capOps C K idA idB Dh encPt encT decT lam qep q hk)

end CoinLiftBridge

/-! ## §2. Exact `size` and Phase-`cost` Bounds Under `RAMWordWindow` + `RAMWidthOK` -/

section SizeAndPhaseCostBounds

/-- Under `RAMWordWindow w` (`64 ≤ w ≤ 192`) and `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`,
`q + 5 < 2 ^ 75` and `bits q`, `bits (q + 1)`, `bits (qepClamp qep q)`,
`bits (qepClamp qep q + 1)` are all `≤ 76`. -/
theorem session_q_and_bits_bounds {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    q + 5 < 2 ^ 75 ∧
      bits q ≤ 76 ∧ bits (q + 1) ≤ 76 ∧
      bits (qepClamp qep q) ≤ 76 ∧ bits (qepClamp qep q + 1) ≤ 76 := by
  have hHead := sessionRAMTimeMax_fits_headroom hW
  have hPow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have hq5 : q + 5 < 2 ^ 75 := by
    by_cases hq2 : q + 5 < 2 ^ 75
    · exact hq2
    · exfalso
      have hge : 2 ^ 75 - 2 ≤ q + 3 := by omega
      have hbig : 2 ^ 43 * (2 ^ 75 - 2) ^ 2 ≤ 2 ^ 43 * (q + 3) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hge 2)
      have hlim : 2 ^ 192 ≤ 2 ^ 43 * (2 ^ 75 - 2) ^ 2 := by decide
      omega
  have hb75 : bits (2 ^ 75) = 76 := by decide
  have hclamp : qepClamp qep q ≤ q + 4 := Nat.min_le_right qep (q + 4)
  exact ⟨hq5, (bits_mono (by omega : q ≤ 2 ^ 75)).trans hb75.le,
    (bits_mono (by omega : q + 1 ≤ 2 ^ 75)).trans hb75.le,
    (bits_mono (by omega : qepClamp qep q ≤ 2 ^ 75)).trans hb75.le,
    (bits_mono (by omega : qepClamp qep q + 1 ≤ 2 ^ 75)).trans hb75.le⟩

variable {ℓ w n qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

theorem v1SessionRedsHaltedClamped_epoch0Red_size_and_costs
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let R := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
      C K idA idB Dh encPt encT decT lam qep q).epoch0Red
    R.size ≤ 2 ^ 25 ∧ R.init.cost ≤ 2 ^ 29 * (q + 1) ∧
      R.handle.cost ≤ 2 ^ 29 * (q + 1) ∧ R.finish.cost ≤ 2 ^ 22 * (q + 1) := by
  intro R
  have hR : R = epoch0DistinguisherProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA idB lam
      ℓ q (qepClamp qep q) := by
    dsimp only [R]
    rw [v1SessionRedsHaltedClamped_epoch0Red ℓ C K idA idB Dh encPt encT decT lam qep q]
    unfold epoch0DistinguisherProgHalted; simp only [hℓ, ↓reduceIte]
  obtain ⟨_, hbq, hbq1, hbc, hbc1⟩ := session_q_and_bits_bounds hWin hW
  have hsz_raw := epoch0DistinguisherProgHalted_size_raw_le (Pt := Pt)
    C K Dh encPt encT decT idA idB lam ℓ q (qepClamp qep q)
  have hsz_eq : (epoch0DistinguisherProgHalted (Pt := Pt) C K Dh encPt encT decT idA idB lam
      ℓ q (qepClamp qep q)).size =
      (epoch0DistinguisherProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA idB lam
        ℓ q (qepClamp qep q)).size := by
    unfold epoch0DistinguisherProgHalted; simp only [hℓ, ↓reduceIte]
  rw [hsz_eq] at hsz_raw; dsimp only [R] at hR ⊢; rw [hR]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h25 : 1840000 + 171 * 76 + 2 * 76 + 36 * 76 + 9 * 76 ≤ 2 ^ 25 := by decide
    omega
  · dsimp only [epoch0DistinguisherProgHaltedReal]
    have hi := initEpoch0GsTrackC_cost (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB
    have h29 : (3020000 : ℕ) ≤ 2 ^ 29 := by decide
    nlinarith
  · dsimp only [epoch0DistinguisherProgHaltedReal]
    have hs := epoch0OracleStepTrackC_cost (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q (2 + 1) (qepClamp qep q)
      (Γ := [Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step.epoch0HaltedStTy ℓ Pt,
        liftTy (Pt := Pt) CryptoVerification.E2E.Costed.smQT]) .v0 .v1
    conv at hs => rhs; simp only [Expr.v0, Expr.v1, Expr.cost]
    have hb3 : bits (2 + 1) = 2 := by decide
    have hdiv : ℓ / 32 + 1 ≤ 31251 := by omega
    have h29a : (175000000 : ℕ) ≤ 2 ^ 29 := by decide
    have h29b : (13440 : ℕ) ≤ 2 ^ 29 := by decide
    have hstep_le : (epoch0OracleStepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q (2 + 1) (qepClamp qep q)
        (Γ := [Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step.epoch0HaltedStTy ℓ Pt,
          liftTy (Pt := Pt) CryptoVerification.E2E.Costed.smQT]) .v0 .v1).cost ≤
        175000000 + 13440 * q := by omega
    exact hstep_le.trans (show 175000000 + 13440 * q ≤ 2 ^ 29 * (q + 1) by nlinarith)
  · dsimp only [epoch0DistinguisherProgHaltedReal, Comp.cost]
    have hf := cost_epoch0HaltedFinishE_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q
    have h22a : (5000 : ℕ) ≤ 2 ^ 22 := by decide
    have h22b : (400 : ℕ) ≤ 2 ^ 22 := by decide
    nlinarith

theorem v1SessionRedsHaltedClamped_uniformStartRed_size_and_costs
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let R := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
      C K idA idB Dh encPt encT decT lam qep q).uniformStartRed
    R.size ≤ 2 ^ 25 ∧ R.init.cost ≤ 2 ^ 29 * (q + 1) ∧
      R.handle.cost ≤ 2 ^ 29 * (q + 1) ∧ R.finish.cost ≤ 2 ^ 22 := by
  intro R
  have hR : R = uniformStartRedHaltedReal (Pt := Pt) C K Dh encPt encT decT idA idB lam
      ℓ q (qepClamp qep q) := by
    dsimp only [R]
    rw [v1SessionRedsHaltedClamped_uniformStartRed ℓ C K idA idB Dh encPt encT decT lam qep q]
    unfold uniformStartRedHalted; simp only [hℓ, ↓reduceIte]
  obtain ⟨_, hbq, hbq1, hbc, hbc1⟩ := session_q_and_bits_bounds hWin hW
  dsimp only [R] at hR ⊢; rw [hR]
  have hb3 : bits (2 + 1) = 2 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hi := Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init.initEpoch0GsTrackC_size_le
      (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB
    have hs := r1OracleStepTrackC_size_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q (2 + 1) (qepClamp qep q)
    have hf := size_uniformStartHaltedFinishE_le C K Dh encPt encT decT lam ℓ
    have h25 : (1700000 : ℕ) ≤ 2 ^ 25 := by decide
    dsimp only [uniformStartRedHaltedReal, CostedReduction.size, Comp.size]; omega
  · dsimp only [uniformStartRedHaltedReal]
    have hi := Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init.initEpoch0GsTrackC_cost
      (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB
    have h29 : (3100000 : ℕ) ≤ 2 ^ 29 := by decide
    nlinarith
  · dsimp only [uniformStartRedHaltedReal]
    have hs := r1OracleStepTrackC_cost (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q (2 + 1) (qepClamp qep q)
    have hdiv : ℓ / 32 + 1 ≤ 31251 := by omega
    have hstep_le : (r1OracleStepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        q (2 + 1) (qepClamp qep q)).cost ≤ 176000000 + 15000 * q := by omega
    have h29a : (176000000 : ℕ) ≤ 2 ^ 29 := by decide
    have h29b : (15000 : ℕ) ≤ 2 ^ 29 := by decide
    exact hstep_le.trans (show 176000000 + 15000 * q ≤ 2 ^ 29 * (q + 1) by nlinarith)
  · dsimp only [uniformStartRedHaltedReal, Comp.cost]
    have hf := cost_uniformStartHaltedFinishE_le C K Dh encPt encT decT lam ℓ
    have h22 : (1000 : ℕ) ≤ 2 ^ 22 := by decide
    omega

theorem v1SpkHaltedTier1_spkLeakRed_size_and_costs
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let R := (v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).spkLeakRed
    R.size ≤ 2 ^ 25 ∧ R.init.cost ≤ 2 ^ 29 * (q + 1) ∧
      R.handle.cost ≤ 2 ^ 29 * (q + 1) ∧ R.finish.cost ≤ 2 ^ 22 := by
  intro R
  have hR : R = spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA idB lam
      ℓ q (qepClamp qep q) := by
    dsimp only [R, v1SpkHaltedTier1]
    rw [mkSpkCostedRedsHalted_spkLeakRed _ _ _ _]
    unfold spkLeakRedHaltedTier1; simp only [hℓ, ↓reduceIte]
  obtain ⟨_, hbq, hbq1, hbc, hbc1⟩ := session_q_and_bits_bounds hWin hW
  dsimp only [R] at hR ⊢; rw [hR]
  let R₀ := spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA idB lam
    ℓ q (qepClamp qep q)
  have hfin_sz : R₀.finish.size ≤ 100 := by
    change (Comp.ret (orE (boolEq (.fst (.snd (.snd (.fst .v0)))) .v1)
      (.fst (.snd (.snd (.snd (.fst .v0))))) :
      Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ .bool)).size ≤ 100
    dsimp only [orE, boolEq, Comp.size, Expr.size, Expr.v0, Expr.v1]; decide
  have hfin_cost : R₀.finish.cost ≤ 100 := by
    change (Comp.ret (orE (boolEq (.fst (.snd (.snd (.fst .v0)))) .v1)
      (.fst (.snd (.snd (.snd (.fst .v0))))) :
      Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ .bool)).cost ≤ 100
    dsimp only [orE, boolEq, Comp.cost, Expr.cost, Expr.v0, Expr.v1]; decide
  refine ⟨?_, ?_, ?_, hfin_cost.trans (by decide : 100 ≤ 2 ^ 22)⟩
  · have hi_eq := spkLeakRedRInProgHaltedReal_init_size (Pt := Pt)
      C K Dh encPt encT decT idA idB lam ℓ q (qepClamp qep q)
    have hi := spkInitHaltedC_size_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam
    have hs_eq := spkLeakRedRInProgHaltedReal_handle_size (Pt := Pt)
      C K Dh encPt encT decT idA idB lam ℓ q (qepClamp qep q)
    have hs := Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep.spkStepHaltedC_size_le
      (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q (qepClamp qep q)
    have h25 : (1750000 : ℕ) ≤ 2 ^ 25 := by decide
    change R₀.init.size + R₀.handle.size + R₀.finish.size ≤ 2 ^ 25
    rw [hi_eq, hs_eq]
    generalize (spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam).size = si at hi ⊢
    generalize (spkStepHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q (qepClamp qep q)).size = sh at hs ⊢
    generalize R₀.finish.size = sf at hfin_sz ⊢
    omega
  · change R₀.init.cost ≤ 2 ^ 29 * (q + 1)
    rw [spkLeakRedRInProgHaltedReal_init_cost C K Dh encPt encT decT idA idB lam ℓ q (qepClamp qep q)]
    have hi := spkInitHaltedC_cost_tier1 (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam
    have h29 : (70000 : ℕ) ≤ 2 ^ 29 := by decide
    nlinarith
  · change R₀.handle.cost ≤ 2 ^ 29 * (q + 1)
    rw [spkLeakRedRInProgHaltedReal_handle_cost C K Dh encPt encT decT idA idB lam ℓ q (qepClamp qep q)]
    have hs := spkStepHaltedC_cost_tier1 (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q (qepClamp qep q)
    have hdiv : ℓ / 32 + 1 ≤ 31251 := by omega
    have hstep_le : (spkStepHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q
        (qepClamp qep q)).cost ≤ 5500000 + 680 * q := by
      generalize (spkStepHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q
        (qepClamp qep q)).cost = cs at hs ⊢
      omega
    have h29a : (5500000 : ℕ) ≤ 2 ^ 29 := by decide
    have h29b : (680 : ℕ) ≤ 2 ^ 29 := by decide
    exact hstep_le.trans (show 5500000 + 680 * q ≤ 2 ^ 29 * (q + 1) by nlinarith)

omit [SampleableType Pt] in
private theorem hop2_size_and_costs_core {k : ℕ}
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hk : k < spkSwapHybridCount)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I G Cd rIn aIn aOut out)
    (hInitSz : R.init.size ≤ 6100)
    (hStepSz : R.handle.size ≤
      7540000 + 450 * bits q + 2 * bits (q + 1) + 36 * bits (qepClamp qep q) +
        45 * bits (qepClamp qep q + 1) + 6 * bits k)
    (hFinSz : R.finish.size ≤ 20)
    (hInitC : R.init.cost ≤ 71000)
    (hStepC : R.handle.cost ≤
      5121000 + 14 * (ℓ / 32 + 1) + 1010 * q + 32 * bits (qepClamp qep q) +
        32 * bits (qepClamp qep q + 1) + 3 * bits k)
    (hFinC : R.finish.cost ≤ 2 ^ 22) :
    R.size ≤ 2 ^ 25 ∧ R.init.cost ≤ 2 ^ 29 * (q + 1) ∧
      R.handle.cost ≤ 2 ^ 29 * (q + 1) ∧ R.finish.cost ≤ 2 ^ 22 := by
  have hk16 : k < 16 := by unfold spkSwapHybridCount at hk; omega
  have hbk : bits k ≤ 4 := (bits_mono (by omega : k ≤ 15)).trans (by decide : bits 15 ≤ 4)
  obtain ⟨_, hbq, hbq1, hbc, hbc1⟩ := session_q_and_bits_bounds hWin hW
  have hSzE : R.size = R.init.size + R.handle.size + R.finish.size := rfl
  have h25 : 7550000 + 450 * 76 + 2 * 76 + 36 * 76 + 45 * 76 ≤ 2 ^ 25 := by decide
  have h29 : (71000 : ℕ) ≤ 2 ^ 29 := by decide
  have hdiv : ℓ / 32 + 1 ≤ 31251 := by omega
  have hstep_le : R.handle.cost ≤ 5600000 + 1010 * q := by omega
  have h29a : (5600000 : ℕ) ≤ 2 ^ 29 := by decide
  have h29b : (1010 : ℕ) ≤ 2 ^ 29 := by decide
  exact ⟨by omega, by nlinarith,
    hstep_le.trans (show 5600000 + 1010 * q ≤ 2 ^ 29 * (q + 1) by nlinarith), hFinC⟩

theorem v1SpkHaltedTier1_hop2PrgRedK_size_and_costs
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {k : ℕ} (hk : k < spkSwapHybridCount) :
    let R := (v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).hop2PrgRedK k
    R.size ≤ 2 ^ 25 ∧ R.init.cost ≤ 2 ^ 29 * (q + 1) ∧
      R.handle.cost ≤ 2 ^ 29 * (q + 1) ∧ R.finish.cost ≤ 2 ^ 22 := by
  intro R
  have hk16 : k < 16 := by unfold spkSwapHybridCount at hk; omega
  have hR : R = spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA idB lam
      ℓ q (qepClamp qep q) k := by
    dsimp only [R, v1SpkHaltedTier1]
    rw [mkSpkCostedRedsHalted_hop2PrgRedK_of_lt _ _ _ _ hk]
    unfold spkHop2PrgProgHaltedTier1; simp only [hℓ, hk16, and_self, ↓reduceIte]
  dsimp only [R] at hR ⊢; rw [hR]
  let R₀ := spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA idB lam
    ℓ q (qepClamp qep q) k
  have hI : R₀.init = prgCoinMode.embedCoin
      (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k) := rfl
  have hS : R₀.handle = hop2StepTrackC (ℓ := ℓ) (Pt := Pt)
      C K Dh encPt encT decT lam prgCoinMode q (qepClamp qep q) k := rfl
  exact hop2_size_and_costs_core hWin hW hℓ hk R₀
    (by rw [hI]; exact (size_hop2InitBodyTrackC_le C K Dh encPt encT decT idA idB lam k).trans (by decide))
    (by rw [hS]; exact size_hop2StepTrackC C K Dh encPt encT decT lam prgCoinMode q (qepClamp qep q) k)
    (by change (Comp.ret _).size ≤ 20
        dsimp only [auxBad, stAux, hstBase, Comp.size, Expr.size, Expr.v0]; decide)
    (by rw [hI]; exact (cost_hop2InitBodyTrackC_tight C K Dh encPt encT decT idA idB lam k).trans (by decide))
    (by rw [hS]; exact cost_hop2StepTrackC_tight C K Dh encPt encT decT lam prgCoinMode q (qepClamp qep q) k)
    (by change (Comp.ret _).cost ≤ 2 ^ 22
        dsimp only [auxBad, stAux, hstBase, Comp.cost, Expr.cost, Expr.v0]; decide)

theorem v1SpkHaltedTier1_hop2PrfRedK_size_and_costs
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {k : ℕ} (hk : k < spkSwapHybridCount) :
    let R := (v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).hop2PrfRedK k
    R.size ≤ 2 ^ 25 ∧ R.init.cost ≤ 2 ^ 29 * (q + 1) ∧
      R.handle.cost ≤ 2 ^ 29 * (q + 1) ∧ R.finish.cost ≤ 2 ^ 22 := by
  intro R
  have hk16 : k < 16 := by unfold spkSwapHybridCount at hk; omega
  have hR : R = spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA idB lam
      ℓ q (qepClamp qep q) k := by
    dsimp only [R, v1SpkHaltedTier1]
    rw [mkSpkCostedRedsHalted_hop2PrfRedK_of_lt _ _ _ _ hk]
    unfold spkHop2PrfProgHaltedTier1; simp only [hℓ, hk16, and_self, ↓reduceIte]
  dsimp only [R] at hR ⊢; rw [hR]
  let R₀ := spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA idB lam
    ℓ q (qepClamp qep q) k
  have hI : R₀.init =
      hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k := rfl
  have hS : R₀.handle = hop2StepTrackC (ℓ := ℓ) (Pt := Pt)
      C K Dh encPt encT decT lam prfOracleMode q (qepClamp qep q) k := rfl
  exact hop2_size_and_costs_core hWin hW hℓ hk R₀
    (by rw [hI]; exact size_hop2InitPrfTrackC_le C K Dh encPt encT decT idA idB lam k)
    (by rw [hS]; exact size_hop2StepTrackC C K Dh encPt encT decT lam prfOracleMode q (qepClamp qep q) k)
    (by change (Comp.ret _).size ≤ 20
        dsimp only [auxBad, stAux, hstBase, Comp.size, Expr.size, Expr.v0]; decide)
    (by rw [hI]; exact (cost_hop2InitPrfTrackC_tight C K Dh encPt encT decT idA idB lam k).trans (by decide))
    (by rw [hS]; exact cost_hop2StepTrackC_tight C K Dh encPt encT decT lam prfOracleMode q (qepClamp qep q) k)
    (by change (Comp.ret _).cost ≤ 2 ^ 22
        dsimp only [auxBad, stAux, hstBase, Comp.cost, Expr.cost, Expr.v0]; decide)

end SizeAndPhaseCostBounds

/-! ## §3. Shared `cntSim`/`DEqS` Bridge, Generalized `OpSampCount`, & `spkLeakRed` Query Bound -/

section WOpSampBounds
set_option linter.unusedSimpArgs false

theorem fst_run_simulateQ_cntSim_sess {ι ι' : Type} {spec : OracleSpec ι}
    {spec' : OracleSpec ι'} (ps : ι → Bool) (sim : QueryImpl spec (OracleComp spec')) {α : Type}
    (Y : OracleComp spec α) (s : ℕ) :
    Prod.fst <$> (simulateQ (cntSim ps sim) Y).run s = simulateQ sim Y := by
  induction Y using OracleComp.inductionOn generalizing s with
  | pure _ => simp
  | query_bind t k ih =>
    rw [run_simulateQ_cntSim_query_bind, map_bind]
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact bind_congr fun u => ih u _

theorem totalQueries_zero_sess {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {J : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O J G Cd rIn aIn aOut out) (qF : ℕ) :
    R.totalQueries (fun _ => 0) (fun _ => 0) qF ≤ 0 := by
  have hc : ∀ {Γ t} (c : Comp O J Γ t), c.queries (fun _ => 0) (fun _ => 0) = 0 := fun c => by
    induction c <;> simp [Comp.queries, *]
  simp [CostedReduction.totalQueries, hc]

theorem answersInSInvQ_cntSim_sess {S : Sig} {ι ι' : Type} {T : OracleSpec ι}
    {spec' : OracleSpec ι'} {J : Iface S T} (ps : ι → Bool)
    (impl : QueryImpl T (OracleComp spec'))
    (Q : ∀ g : J.Tag, (J.dom g).denote → Prop)
    (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred J)
    (himpl : ∀ g x, Q g x → ∀ u ∈ support (impl (J.enc g x)), A g x (J.dec g x u)) :
    AnswersInSInvQ (cntSim ps impl ∘ₛ Computational.Proofs.WordRAM.Compile.Interface.wireBridge J)
      Q (fun _ => 0) A (fun _ _ => True) := by
  refine ⟨fun _ _ _ _ _ _ => trivial, fun _ g x s _ hqx _ p hp => ⟨?_, trivial⟩⟩
  change p ∈ support ((simulateQ (cntSim ps impl)
    (J.dec g x <$> (liftM (T.query (J.enc g x)) : OracleComp T _))).run s) at hp
  have hp1 : p.1 ∈ support (Prod.fst <$> (simulateQ (cntSim ps impl)
      (J.dec g x <$> (liftM (T.query (J.enc g x)) : OracleComp T _))).run s) := by
    rw [support_map]; exact ⟨p, hp, rfl⟩
  rw [fst_run_simulateQ_cntSim_sess, simulateQ_map, simulateQ_spec_query, support_map] at hp1
  obtain ⟨u, hu, hup⟩ := hp1
  exact hup ▸ himpl g x hqx u hu

theorem deqS_simAdv_sess {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (P : SessPrimArgs ℓ Pt)
    {coin : QueryImpl unifSpec (OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)))}
    (hcoin : ∀ n, coin n = ramLiftCoins (sessPrimSpec ℓ Pt + W) n)
    {α : Type} {U V : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α}
    (hUV : DEqS coin U V) :
    AdvEq (simulateQ (P.simAdv W) U) (simulateQ (P.simAdv W) V) := by
  intro σ impl hc s
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  refine hUV σ (impl ∘ₛ P.simAdv W) (fun n s' => ?_) s
  rw [hcoin n, QueryImpl.simulateQ_compose]
  simpa [SessPrimArgs.simAdv, ramLiftCoins, advCoin] using hc n s'

/-- **`compileSessBaseAdv_runAdv` from direct `wOpSamp` query count**. -/
theorem compileSessBaseAdv_runAdv_of_wOpSamp {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (g : GameWireCodec G) (dIn : rIn.denote) {w : ℕ} (hw0 : 0 < w) (qF qOut c : ℕ)
    (AdvClass : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessBaseRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn .unit .bool .bool)
    (hwOp : (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R).totalQueries
      (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
      (fun _ => 0) qF ≤ c)
    (hqOut : R.totalQueries (fun _ => 1) (fun _ => 0) qF ≤ qOut)
    (hs : SessBaseAdvSimHoles hI g dIn hw0 qF AdvClass p R)
    (x : rIn.denote) (X : OracleComp (unifSpec + G) Bool) (hX : AdvClass X) :
    AdvEq
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) W g dIn () w qF qOut c
        (compileSessBaseAdv hI w p R) (fun _ => X) x)
      (R.eval (fun _ => X) x) := by
  let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
  let f := sessBaseReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
  let J_rs := reSampI J f
  let bij_rs := sessBaseReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
  let _ : BitCodec (Σ g : J_rs.Tag, (J_rs.dom g).denote) := bij_rs.domCodec
  let _ : BitCodec (Σ q : (Σ g : J_rs.Tag, (J_rs.dom g).denote),
      (Computational.Proofs.WordRAM.Compile.Interface.wireSpec J_rs).Range q) := bij_rs.pairCodec
  obtain ⟨enc, A, Q_in, Q, hRed, hQ, hG, himpl⟩ := hs.holes
  obtain ⟨InvN, Reach, hR, hQi, hQs, hQf⟩ := hRed x
  let Adv : Unit → OracleComp (unifSpec + G) Bool := fun _ => X
  have hQA : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qF := fun _ => hQ X hX
  have hGA : ∀ a, Computational.Proofs.WordRAM.Compile.CompileSim.AllGameQueries Q_in (Adv a) :=
    fun _ => hG X hX
  let R_base := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R
  let R_rs := reSampR f R_base
  let wt := advWire ℓ Pt W g dIn ()
  let T_ram := compileRedB p.B w p.E (reSampEC f p.EC) R_rs p.rc
  have hT_eq : compileSessBaseAdv hI w p R = T_ram :=
    (compileRedB_reSampR f p.B w p.E p.EC R_base p.rc).symm
  have hXwire : T_ram.eval w RAMMacros.none wt Adv x qF =
      T_ram.eval w RAMMacros.none (wt.withBridge (wireBridgeT J_rs)) Adv x qF :=
    compileJ_eval_wire R_rs p.rc (ofBij bij_rs) wt
      (ofBij_bridge bij_rs (unifBridge (sessPrimSpec ℓ Pt + W))
        (fun u => by
          show _ = simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU u)
          rw [hIU u]; simp [unifBridge, TEmbed.impl, TEmbed.mid])
        (fun _ => rfl)) Adv x qF
  have hcnt : ∀ i : Fin 2, (simulateQ (cntSim (advCls ℓ Pt ιW i) (P.simAdv W))
        (T_ram.eval w RAMMacros.none wt Adv x qF)).run 0 =
      (simulateQ (cntSim (advCls ℓ Pt ιW i) (P.simAdv W)) (R_rs.eval Adv x)).run 0 := fun i => by
    rw [hXwire, compileRedB_eval_eqR_stateful_q R_rs p.rc _ InvN Reach x qF 0 Q (fun _ => 0)
      (fun _ => 0) hR hs.hB hs.hw (wireBridgeT_toQueryImpl J_rs) hQi hQs hQf
      (totalQueries_zero_sess R_rs qF) Adv hQA hGA (cntSim (advCls ℓ Pt ιW i) (P.simAdv W))
      (fun _ _ => True) (answersInSInvQ_cntSim_sess (J := J_rs) _ (P.simAdv W) Q A himpl) 0 trivial]
  have hsim : simulateQ (P.simAdv W) (T_ram.eval w RAMMacros.none wt Adv x qF) =
      simulateQ (P.simAdv W) (R_rs.eval Adv x) := by
    have hfst := congrArg (Prod.fst <$> ·) (hcnt 1)
    rwa [fst_run_simulateQ_cntSim_sess, fst_run_simulateQ_cntSim_sess] at hfst
  have hA_game : ∀ a, (Adv a).IsQueryBoundP (isGameQuery (G := G)) qF := fun a =>
    (hQA a).of_imp fun q hq => by rcases q with _ | _ <;> simp [isGameQuery] at hq ⊢
  have hqb0 : IsQueryBoundP (R_rs.eval Adv x) (fun i => advCls ℓ Pt ιW 0 i = true) qOut := by
    let wTag0 := wBaseQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (fun _ => 1)
    have hqb := CostedReduction.queryBound_eval R_rs (fun i => advCls ℓ Pt ιW 0 i = true)
      wTag0 (fun _ => 0)
      (by rintro (⟨(((p₀ | ⟨⟩ | o) | o) | (⟨⟩ | (_ | _))) | o, h₀⟩ |
            (⟨_ | _ | (_ | _ | _ | _), hs₀⟩ | g₀)) x' hcls <;>
          first | exact Bool.noConfusion h₀ | exact Bool.noConfusion hs₀ |
            exact Bool.noConfusion hcls | exact le_rfl)
      (fun u => by
        change (simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU u)).IsQueryBoundP _ 0
        rw [hIU u]; simp [TEmbed.impl, TEmbed.mid, advCls]) Adv qF hA_game x
    exact hqb.mono ((totalQueries_reSampR f R_base wTag0 (fun _ => 0) qF).trans_le
      ((liftSessBaseRed_totalQueries wTag0 R qF).trans_le
        ((liftRed_totalQueries_wBaseQ_eq _ _ _ _ (fun _ => 1) R qF).trans_le hqOut)))
  have hqb1 : IsQueryBoundP (R_rs.eval Adv x) (fun i => advCls ℓ Pt ιW 1 i = true) c := by
    let wTag1 := wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
    have hqb := CostedReduction.queryBound_eval R_rs (fun i => advCls ℓ Pt ιW 1 i = true)
      wTag1 (fun _ => 0)
      (by rintro (g₀ | (s₀ | g₀)) x' hcls
          · exact le_rfl
          · exact le_rfl
          · change advCls ℓ Pt ιW 1 ((TEmbed.mid (sessPrimSpec ℓ Pt) W).emb (I.enc g₀ x')) = true at hcls
            cases henc : I.enc g₀ x' <;> simp [TEmbed.mid, henc, advCls] at hcls)
      (fun u => by
        change (simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU u)).IsQueryBoundP _ 0
        rw [hIU u]; simp [TEmbed.impl, TEmbed.mid, advCls]) Adv qF hA_game x
    exact hqb.mono ((totalQueries_reSampR f R_base wTag1 (fun _ => 0) qF).trans_le hwOp)
  have : ∀ t, Nonempty ((unifSpec + W).Range t) := by
    rintro (n | t); exact ⟨⟨0, Nat.succ_pos n⟩⟩; exact ⟨default⟩
  have hrun : runAdv P W g dIn () w qF qOut c (compileSessBaseAdv hI w p R) Adv x =
      simulateQ (P.simAdv W) (R_rs.eval Adv x) := by
    rw [hT_eq]; unfold runAdv
    rw [simulateQ_capQ_eq_of_simBound (advCls ℓ Pt ιW) _ (P.simAdv W) _ ![qOut, c]
      (Fin.forall_fin_two.2 ⟨fun z hz => by rw [hcnt 0] at hz; exact simBound_of_isQueryBoundP _ hqb0 z hz,
        fun z hz => by rw [hcnt 1] at hz; exact simBound_of_isQueryBoundP _ hqb1 z hz⟩), hsim]
  rw [hrun]
  refine (deqS_simAdv_sess P
    (fun n => by
      change simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU n) = _
      rw [hIU n]; simp [TEmbed.impl, TEmbed.mid, ramLiftCoins])
    (eval_reSampR f (atomicSampR_deq w hw0) R_base Adv x)).trans (AdvEq.of_eq ?_)
  rw [liftSessBaseRed_eval, simulateQ_liftRed_eval (ansOK_sessPt_simAdv P W I hIU)]

theorem spkHopBudgetN_ge (q qep ℓ : ℕ) : 12800000 * (q + 1) ≤ spkHopBudgetN q qep ℓ := by
  have hmfj : maxForwardJumps = 25000 := rfl
  unfold spkHopBudgetN; rw [hmfj]
  apply le_min
  · nlinarith
  · have h1 : 12800000 ≤ 64 * (ℓ + 512) + 64 * (Nat.log 2 (q + 1) + 1) +
        64 * (Nat.log 2 qep + 1) + 2 ^ 9 * 25000 := by omega
    have h2 := Nat.mul_le_mul_left (q + 1) h1
    omega

theorem liftE_queries_eq_zero_of_qFree {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (hq : qFree tbl e = true)
    (w : (withOpQ I Emb tbl stbl).Tag → ℕ) :
    (liftE I Emb tbl stbl e).queries w (fun _ => 0) = 0 := by
  cases e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a =>
    dsimp only [qFree] at hq; rw [Bool.and_eq_true, Bool.not_eq_true'] at hq
    have hfalse : ¬ (tbl o).isSome = true := by rw [hq.1]; decide
    simp [liftE, hfalse, guardQ, qFree, hq.2, Comp.queries]
  | _ => simp [liftE, guardQ, hq, Comp.queries]

export Computational.Proofs.WordRAM.Session.AutoSessRestOps (exprOpCount compOpSampCount)

theorem exprOpCount_eq_zero_of_qFree {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      qFree tbl e = true → exprOpCount tbl e = 0
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil =>
    fun _ => rfl
  | _, _, .op o a => fun h => by
    dsimp only [qFree] at h; rw [Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [AutoSessRestOps.exprOpCount, h.1, exprOpCount_eq_zero_of_qFree tbl a h.2]
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
    fun h => exprOpCount_eq_zero_of_qFree tbl a h
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => fun h => by
    dsimp only [qFree] at h; rw [Bool.and_eq_true] at h
    simp [AutoSessRestOps.exprOpCount, exprOpCount_eq_zero_of_qFree tbl a h.1,
      exprOpCount_eq_zero_of_qFree tbl b h.2]
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b
  | _, _, .foldrB _ c a b | _, _, .tset c a b => fun h => by
    dsimp only [qFree] at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
    simp [AutoSessRestOps.exprOpCount, exprOpCount_eq_zero_of_qFree tbl c h.1.1,
      exprOpCount_eq_zero_of_qFree tbl a h.1.2, exprOpCount_eq_zero_of_qFree tbl b h.2]

/-- Generalized `liftE` query bound over any filtered op-table `tbl'` and tag weight `wTag`. -/
theorem liftE_queries_le_exprOpCount_of {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl tbl' : OpQTbl O T') (stbl : SampQTbl I T')
    (wTag : (withOpQ I Emb tbl stbl).Tag → ℕ)
    (hwOp : ∀ o (ho : (tbl o).isSome = true),
      wTag (.inl ⟨o, ho⟩) ≤ if (tbl' o).isSome then 1 else 0)
    (hNone : ∀ o, (tbl o).isSome = false → (tbl' o).isSome = false)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    (liftE I Emb tbl stbl e).queries wTag (fun _ => 0) ≤ exprOpCount tbl' e := by
  induction e with
  | op o a iha =>
    by_cases h : (tbl o).isSome = true
    · have hw := hwOp o h
      simp only [liftE, h, ↓reduceDIte, Comp.queries, AutoSessRestOps.exprOpCount]; omega
    · have h' := hNone o (Bool.eq_false_iff.mpr h)
      simp only [liftE, guardQ, h, h', ↓reduceDIte, Bool.false_eq_true, AutoSessRestOps.exprOpCount]
      split_ifs <;> simp only [Comp.queries] <;> omega
  | findB K _ _ _ ihp | anyB K _ _ _ ihp | mapB K _ _ _ ihp =>
    have hm := Nat.mul_le_mul_left K ihp
    simp only [liftE, guardQ, AutoSessRestOps.exprOpCount]
    split_ifs <;> simp only [Comp.queries, Comp.renameM_queries] <;> omega
  | foldrB K _ _ _ _ _ ihf =>
    have hm := Nat.mul_le_mul_left K ihf
    simp only [liftE, guardQ, AutoSessRestOps.exprOpCount]
    split_ifs <;> simp only [Comp.queries, Comp.wk2, Comp.renameM_queries] <;> omega
  | ite _ _ _ _ iha ihb | caseOpt _ _ _ _ iha ihb | caseSum _ _ _ _ iha ihb =>
    have hmx := max_le_max iha ihb
    simp only [liftE, guardQ, AutoSessRestOps.exprOpCount]
    split_ifs <;> simp only [Comp.queries, Comp.wk1, Comp.renameM_queries] <;> omega
  | _ =>
    simp only [liftE, guardQ, AutoSessRestOps.exprOpCount]; try split_ifs
    all_goals simp only [Comp.queries, Comp.wk1, Comp.wk2, Comp.renameM_queries] at *
    all_goals omega

/-- Generalized `liftC` query bound over any filtered op-table `tbl'` and tag weight `wTag`. -/
theorem liftC_queries_le_compOpSampCount_of {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl tbl' : OpQTbl O T') (stbl : SampQTbl I T')
    (wTag : (withOpQ I Emb tbl stbl).Tag → ℕ)
    (hwOp : ∀ o (ho : (tbl o).isSome = true),
      wTag (.inl ⟨o, ho⟩) ≤ if (tbl' o).isSome then 1 else 0)
    (hNone : ∀ o, (tbl o).isSome = false → (tbl' o).isSome = false)
    (hwSmp : ∀ s (hs : (stbl s).isSome = true), wTag (.inr (.inl ⟨s, hs⟩)) ≤ 1)
    (hwBase : ∀ g, wTag (.inr (.inr g)) = 0)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    (liftC I Emb tbl stbl c).queries wTag (fun _ => 0) ≤ compOpSampCount tbl' stbl c := by
  have hE := fun {Γ' t'} (e : Expr O Γ' t') =>
    liftE_queries_le_exprOpCount_of I Emb tbl tbl' stbl wTag hwOp hNone e
  induction c with
  | ret e => exact hE e
  | bind _ _ _ _ => simp only [liftC, Comp.queries, AutoSessRestOps.compOpSampCount]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    have hb := hE b; have hmx := max_le_max ihc ihd
    simp only [liftC, AutoSessRestOps.compOpSampCount]
    split_ifs <;> simp only [Comp.queries, Comp.wk1, Comp.renameM_queries] <;> omega
  | sample s e =>
    have he := hE e
    simp only [liftC, AutoSessRestOps.compOpSampCount]
    by_cases hs : (stbl s).isSome = true
    · have hws := hwSmp s hs
      rw [dite_eq_left_of_eq_true (eq_true hs)]; simp only [hs, ↓reduceIte]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries] <;> omega
    · rw [dite_eq_right_of_eq_false (eq_false hs)]
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries] <;> omega
  | query g e =>
    have he := hE e; have hwb := hwBase g
    simp only [liftC, AutoSessRestOps.compOpSampCount]
    by_cases hq : qFree tbl e = true <;>
      simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries, hwb] <;> omega
  | iter n e _ ih | findM n e _ ih | anyM n e _ ih | mapM n e _ ih =>
    have he := hE e; have hm := Nat.mul_le_mul_left n ih
    simp only [liftC, AutoSessRestOps.compOpSampCount]
    split_ifs <;> simp only [Comp.queries, Comp.renameM_queries, Nat.add_zero, Nat.zero_add] <;> omega
  | consumeFirstM K l p mk ih =>
    have hl := hE l; have hmk := hE mk
    have hmul := Nat.mul_le_mul_left K
      (show (liftE I Emb tbl stbl mk).queries wTag (fun _ => 0) +
          (liftC I Emb tbl stbl p).queries wTag (fun _ => 0) ≤
          compOpSampCount tbl' stbl p + exprOpCount tbl' mk by omega)
    rw [Nat.mul_add] at hmul
    have hm0 := Nat.mul_le_mul_left K
      (show (liftC I Emb tbl stbl p).queries wTag (fun _ => 0) ≤
          compOpSampCount tbl' stbl p + exprOpCount tbl' mk by omega)
    simp only [liftC, AutoSessRestOps.compOpSampCount]
    split_ifs <;> simp only [Comp.queries, Comp.renameM_queries, Nat.add_zero, Nat.zero_add] <;> omega
  | foldM K l z _ ih =>
    have hl := hE l; have hz := hE z; have hm := Nat.mul_le_mul_left K ih
    simp only [liftC, AutoSessRestOps.compOpSampCount]
    split_ifs <;> simp only [Comp.queries, Comp.wk1, Comp.renameM_queries] <;> omega

theorem liftE_queries_wOpSamp_le_exprOpCount {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    (liftE I Emb tbl stbl e).queries (wOpSamp I Emb tbl stbl) (fun _ => 0) ≤ exprOpCount tbl e :=
  liftE_queries_le_exprOpCount_of I Emb tbl tbl stbl _
    (fun o ho => by simp only [wOpSamp_inl, ho, ↓reduceIte]; exact le_rfl) (fun _ h => h) e

theorem liftC_queries_wOpSamp_le_compOpSampCount {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    (liftC I Emb tbl stbl c).queries (wOpSamp I Emb tbl stbl) (fun _ => 0) ≤
      compOpSampCount tbl stbl c :=
  liftC_queries_le_compOpSampCount_of I Emb tbl tbl stbl _
    (fun o ho => by simp only [wOpSamp_inl, ho, ↓reduceIte]; exact le_rfl) (fun _ h => h)
    (fun _ _ => by simp only [wOpSamp_inr_inl]; exact le_rfl) (fun g => wOpSamp_inr_inr g) c

@[simp] theorem exprOpCount_renExpr {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {Γ₁ Γ₂ : List (Ty S)} {t : Ty S}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O Γ₁ t) :
    exprOpCount tbl (renExpr f e) = exprOpCount tbl e := by
  induction e generalizing Γ₂ <;> simp [renExpr, AutoSessRestOps.exprOpCount, *]

@[simp] theorem exprOpCount_wk1Expr {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {a b : Ty S} {Γ : List (Ty S)} (e : Expr O [a] b) :
    exprOpCount tbl (wk1Expr (Γ := Γ) e) = exprOpCount tbl e :=
  exprOpCount_renExpr tbl _ e

@[simp] theorem compOpSampCount_renComp {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S T}
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') {Γ₁ Γ₂ : List (Ty S)} {t : Ty S}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t) :
    compOpSampCount tbl stbl (renComp f c) = compOpSampCount tbl stbl c := by
  induction c generalizing Γ₂ <;>
    simp [renComp, AutoSessRestOps.compOpSampCount, exprOpCount_renExpr, *]

@[simp] theorem compOpSampCount_wk1Comp {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S T}
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') {a b : Ty S} {Γ : List (Ty S)}
    (c : Comp O I [a] b) :
    compOpSampCount tbl stbl (wk1Comp (Γ := Γ) c) = compOpSampCount tbl stbl c :=
  compOpSampCount_renComp tbl stbl _ c

theorem exprOpCount_eq_of_isSome_eq {S : Sig} {O : Ops S} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {tbl₁ : OpQTbl O T₁} {tbl₂ : OpQTbl O T₂}
    (hEq : ∀ o, (tbl₁ o).isSome = (tbl₂ o).isSome) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) : exprOpCount tbl₁ e = exprOpCount tbl₂ e := by
  induction e with
  | op o _ ih => simp only [AutoSessRestOps.exprOpCount, hEq, ih]
  | _ => simp only [AutoSessRestOps.exprOpCount, *]

theorem exprOpCount_le_cost_of {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (hPos : ∀ o, 1 ≤ O.cost o) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) : exprOpCount tbl e ≤ e.cost := by
  induction e with
  | op o _ iha =>
    have hc := hPos o; dsimp only [AutoSessRestOps.exprOpCount, Expr.cost]; split_ifs <;> omega
  | findB K _ p _ ihp | anyB K _ p _ ihp | mapB K _ p _ ihp =>
    have hm : K * exprOpCount tbl p ≤ K * (p.cost + 1) := Nat.mul_le_mul_left K (by omega)
    dsimp only [AutoSessRestOps.exprOpCount, Expr.cost]; omega
  | foldrB K _ _ f _ _ ihf =>
    have hm : K * exprOpCount tbl f ≤ K * (f.cost + 1) := Nat.mul_le_mul_left K (by omega)
    dsimp only [AutoSessRestOps.exprOpCount, Expr.cost]; omega
  | ite _ _ _ _ ha hb | caseOpt _ _ _ _ ha hb | caseSum _ _ _ _ ha hb =>
    have hmx := max_le_max ha hb; dsimp only [AutoSessRestOps.exprOpCount, Expr.cost]; omega
  | _ => dsimp only [AutoSessRestOps.exprOpCount, Expr.cost]; omega

theorem compOpSampCount_le_cost_of {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S T}
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') (hPos : ∀ o, 1 ≤ O.cost o)
    (hSmp : ∀ s, (if (stbl s).isSome then 1 else 0) ≤ I.smp.sCost s)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compOpSampCount tbl stbl c ≤ c.cost := by
  have hE := fun {Γ' t'} (e : Expr O Γ' t') => exprOpCount_le_cost_of tbl hPos e
  induction c with
  | ret e => exact Nat.le_succ_of_le (hE e)
  | bind _ _ _ _ => dsimp only [AutoSessRestOps.compOpSampCount, Comp.cost]; omega
  | ite b _ _ hc hd | caseOpt b _ _ hc hd | caseSum b _ _ hc hd =>
    have hb := hE b; have hmx := max_le_max hc hd
    dsimp only [AutoSessRestOps.compOpSampCount, Comp.cost]; omega
  | sample s e =>
    have he := hE e; have hs := hSmp s
    dsimp only [AutoSessRestOps.compOpSampCount, Comp.cost]; omega
  | query _ e =>
    have he := hE e; dsimp only [AutoSessRestOps.compOpSampCount, Comp.cost]; omega
  | iter n e body ih | findM n e body ih | anyM n e body ih | mapM n e body ih =>
    have he := hE e
    have hm := Nat.mul_le_mul_left n (show compOpSampCount tbl stbl body ≤ body.cost + 1 by omega)
    dsimp only [AutoSessRestOps.compOpSampCount, Comp.cost]; omega
  | consumeFirstM K l p mk ih =>
    have hl := hE l; have hmk := hE mk
    have hm := Nat.mul_le_mul_left K
      (show compOpSampCount tbl stbl p + exprOpCount tbl mk ≤ p.cost + mk.cost + 1 by omega)
    dsimp only [AutoSessRestOps.compOpSampCount, Comp.cost]; omega
  | foldM K l z f ih =>
    have hl := hE l; have hz := hE z
    have hm := Nat.mul_le_mul_left K (show compOpSampCount tbl stbl f ≤ f.cost + 1 by omega)
    dsimp only [AutoSessRestOps.compOpSampCount, Comp.cost]; omega

@[expose] def isSessPureOp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Bool
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl _))) => true
  | _ => false

@[expose] def isE2EPureOp {ℓ : ℕ} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (e2eOps ℓ P C K decT encT).Op → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

theorem qFree_of_pure_of {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι' : Type} {T' : OracleSpec ι'}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T')
    (hPure : ∀ p, (tbl (.inl (.inl (.inl (.inl p))))).isSome = false)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (hp : exprAllOps isSessPureOp e = true) :
    qFree tbl e = true := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ iha =>
    dsimp only [exprAllOps] at hp; rw [Bool.and_eq_true] at hp
    rcases o with ((((p | (_ | _)) | _) | (_ | (_ | _))) | _)
    · dsimp only [qFree]; rw [hPure p, iha hp.2]; rfl
    all_goals exact nomatch hp.1
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih hp
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb
  | letE _ _ iha ihb =>
    dsimp only [exprAllOps] at hp; rw [Bool.and_eq_true] at hp
    dsimp only [qFree]; rw [iha hp.1, ihb hp.2]; rfl
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | foldrB _ _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
    dsimp only [exprAllOps] at hp; rw [Bool.and_eq_true, Bool.and_eq_true] at hp
    dsimp only [qFree]; rw [ihc hp.1.1, iha hp.1.2, ihb hp.2]; rfl

theorem liftExpr_pure_of_e2ePure {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} (lam : Pt) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (e : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t),
      exprAllOps isE2EPureOp e = true →
        exprAllOps isSessPureOp
          (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) e) = true
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil =>
    fun _ => rfl
  | _, _, .op (Sum.inl p) a => fun h => by
    dsimp only [exprAllOps] at h; rw [Bool.and_eq_true] at h
    have ha := liftExpr_pure_of_e2ePure Dh encPt lam a h.2
    cases p <;> dsimp only [liftExpr, liftOpExpr, liftPureOpExpr, sessPureOp, exprAllOps] <;>
      exact ha
  | _, _, .op (Sum.inr _) _ => fun h => by dsimp only [exprAllOps] at h; exact nomatch h
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
    fun h => liftExpr_pure_of_e2ePure Dh encPt lam a h
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => fun h => by
    dsimp only [exprAllOps] at h; rw [Bool.and_eq_true] at h
    dsimp only [liftExpr, exprAllOps]
    rw [liftExpr_pure_of_e2ePure Dh encPt lam a h.1,
      liftExpr_pure_of_e2ePure Dh encPt lam b h.2]; rfl
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b
  | _, _, .foldrB _ c a b | _, _, .tset c a b => fun h => by
    dsimp only [exprAllOps] at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
    dsimp only [liftExpr, exprAllOps]
    rw [liftExpr_pure_of_e2ePure Dh encPt lam c h.1.1,
      liftExpr_pure_of_e2ePure Dh encPt lam a h.1.2,
      liftExpr_pure_of_e2ePure Dh encPt lam b h.2]; rfl

theorem exprOpCount_liftExpr_pure_eq_zero_of {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι' : Type} {T' : OracleSpec ι'}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T')
    (hPure : ∀ p, (tbl (.inl (.inl (.inl (.inl p))))).isSome = false)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t)
    (hp : exprAllOps isE2EPureOp e = true) :
    exprOpCount tbl (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) e) = 0 :=
  exprOpCount_eq_zero_of_qFree tbl _
    (qFree_of_pure_of tbl hPure _ (liftExpr_pure_of_e2ePure Dh encPt lam e hp))

theorem drCrArmC_opSampCount_eq_zero_of {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I' : Iface (atomicSig ℓ Pt) T} (hSmp : I'.smp = atomicSamplers ℓ Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T')
    (stbl : SampQTbl I' T')
    (hPure : ∀ p, (tbl (.inl (.inl (.inl (.inl p))))).isSome = false) (q : ℕ) :
    compOpSampCount tbl stbl
      (liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I' := I') hSmp
        (drCrArmC q (.fst .v0) (.snd .v0) :
          Comp (e2eOps ℓ zeroPqxdhPrims C K decT encT) (coinE2EIface I')
            [.prod (e2eGsTy ℓ) .bool] _)) = 0 := by
  let tCr : List (Ty (e2eSig ℓ)) := [.prod (e2eGsTy ℓ) .bool, .prod (e2eGsTy ℓ) .bool]
  have hCondZ := exprOpCount_liftExpr_pure_eq_zero_of tbl hPure
    (orE (e2eGsWin (.fst .v0))
      (orE (.not (e2eCorrAllowedE (ℓ := ℓ) (O' := e2eOps ℓ zeroPqxdhPrims C K decT encT) q (.fst .v0) (.snd .v0)))
        (orE (e2eInWindowE (ℓ := ℓ) (O' := e2eOps ℓ zeroPqxdhPrims C K decT encT) (.fst .v0) (.snd .v0))
          (.not (e2eCorrOKE (ℓ := ℓ) (O' := e2eOps ℓ zeroPqxdhPrims C K decT encT) (.fst .v0) (.snd .v0))))) :
      Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) tCr .bool) rfl
  have hBr2Z := exprOpCount_liftExpr_pure_eq_zero_of tbl hPure
    (.pair (smRCorrE (.some (pGet (e2eGsSt (.fst .v0)) (.snd .v0))))
      (e2eAfterCorrAllowedE (ℓ := ℓ) (O' := e2eOps ℓ zeroPqxdhPrims C K decT encT) (.fst .v0) (.snd .v0)) :
      Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) tCr _) rfl
  dsimp only [drCrArmC, liftCompCoins, AutoSessRestOps.compOpSampCount, AutoSessRestOps.exprOpCount]
  dsimp only [tCr] at hCondZ hBr2Z; rw [hCondZ, hBr2Z]
  simp [liftExpr, AutoSessRestOps.exprOpCount, Expr.v0, smRCorrE]

theorem drReceiveAtomicC_opSampCount_le_of {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {I' : Iface (atomicSig ℓ Pt) T}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T')
    (stbl : SampQTbl I' T')
    (hSmp : ∀ s, (if (stbl s).isSome then 1 else 0) ≤ I'.smp.sCost s)
    (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty (atomicSig ℓ Pt))}
    (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (.prod GhostStT (.prod (B 32) BV256))) :
    compOpSampCount tbl stbl
      (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) I' inpE) ≤ exprOpCount tbl inpE + 5360000 := by
  dsimp only [drReceiveAtomicC, AutoSessRestOps.compOpSampCount]; rw [compOpSampCount_wk1Comp]
  have h1 := compOpSampCount_le_cost_of tbl stbl atomicSessionOps_cost_pos hSmp
    (liftCompEmpty (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (I' := I')
      (drReceiveC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT) (emptyE2EIface I')
        (Γ := [.prod CryptoVerification.E2E.Costed.GhostStT
          (.prod (CryptoVerification.E2E.Costed.B 32) CryptoVerification.E2E.Costed.BV256)]) .v0))
  have h2 := Computational.Proofs.Game.PromotedCostedReds.SessionCostExactDefs.drReceiveAtomicC_cost_exact
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    I' (Γ := [.prod GhostStT (.prod (B 32) BV256)]) .v0
  dsimp only [drReceiveAtomicC, Comp.cost, Expr.v0, Expr.cost] at h2
  rw [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Comp_cost] at h2
  have hdiv : ℓ / 32 + 1 ≤ 31251 := by omega
  dsimp only [Expr.v0] at h1 ⊢; omega

section SpkLeakStepOpCount

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

omit [DecidableEq Pt] [Zero Pt] in
private theorem ptStbl_sCost_le {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :
    ∀ s, (if (ptStbl ℓ Pt W I s).isSome then 1 else 0) ≤ (withAtomicSmp I).smp.sCost s := by
  rintro (_ | _ | (_ | _ | _ | _)) <;>
    dsimp only [ptStbl, withAtomicSmp, atomicSamplers, ReductionDsl.unifSamplers,
      AtomicUnifBase.cost, Option.isSome] <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem spkSendOrChallHaltedC_opSampCount_le (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) :
    compOpSampCount (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
      (spkSendOrChallHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep) ≤ 410000 := by
  let tbl := sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
  let stbl := ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)
  have hPureNone : ∀ p, (tbl (.inl (.inl (.inl (.inl p))))).isSome = false := fun _ => rfl
  have hG1 := exprOpCount_liftExpr_pure_eq_zero_of tbl hPureNone
    (sendGate1E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)) rfl
  have hG2 := exprOpCount_liftExpr_pure_eq_zero_of tbl hPureNone
    (sendGate2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) qep) rfl
  have hPr := exprOpCount_liftExpr_pure_eq_zero_of tbl hPureNone
    (sendPrepInE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)) rfl
  have hPo := exprOpCount_liftExpr_pure_eq_zero_of tbl hPureNone
    (sendPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q) rfl
  have hDrSnd : compOpSampCount tbl stbl
      (liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I' := extractPtPrfIface ℓ Pt) rfl
        (drSendC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
          (coinE2EIface (extractPtPrfIface ℓ Pt)) (.v0 : Expr _ [_] _))) ≤ 400000 := by
    refine (compOpSampCount_le_cost_of tbl stbl atomicSessionOps_cost_pos
      (ptStbl_sCost_le (extractPtPrfBaseIface ℓ Pt)) _).trans ?_
    have hdiv : ℓ / 32 + 1 ≤ 31251 := by omega
    have h1 := Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.liftCompCoins_cost_exact
      (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (I' := extractPtPrfIface ℓ Pt) rfl
      (drSendC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
        (coinE2EIface (extractPtPrfIface ℓ Pt)) (.v0 : Expr _ [_] _))
      (by dsimp only [drSendC, spqrDslHooks,
            Computational.Proofs.E2E.Dsl.DrSessionSimSend.drSendPostE,
            Computational.Proofs.E2E.Dsl.DrSessionSimHooks.sendAddrsE]
          cases CryptoVerification.E2E.serializedPartyAddresses
            CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .B .A <;>
          cases CryptoVerification.E2E.serializedPartyAddresses
            CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B <;> rfl)
    have h2 := Computational.Proofs.E2E.Dsl.DrSessionSimSend.drSendC_cost
      (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
      (coinE2EIface (extractPtPrfIface ℓ Pt)) (.v0 : Expr _ [_] _)
    simp only [Expr.v0, Expr.cost] at h1 h2 ⊢; omega
  have hSam : compOpSampCount tbl stbl
      (liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I' := extractPtPrfIface ℓ Pt) rfl
        (e2eSamIfNec512C (coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT)
          (extractPtPrfIface ℓ Pt)) (.v0 : Expr _ [_] _))) ≤ 500 := by
    refine (compOpSampCount_le_cost_of tbl stbl atomicSessionOps_cost_pos
      (ptStbl_sCost_le (extractPtPrfBaseIface ℓ Pt)) _).trans ?_
    have h1 := Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCompCoins_cost
      (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (I' := extractPtPrfIface ℓ Pt) rfl
      (e2eSamIfNec512C (coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT)
        (extractPtPrfIface ℓ Pt)) (.v0 : Expr _ [_] _))
    have h2 := Computational.Proofs.E2E.Dsl.DrSessionSim.e2eSamIfNec512C_cost
      (coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT)
        (extractPtPrfIface ℓ Pt)) (.v0 : Expr _ [_] _)
    simp only [Expr.v0, Expr.cost] at h1 h2 ⊢; omega
  change compOpSampCount tbl stbl
    (spkSendOrChallHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep) ≤ 410000
  auto_op_count [exprOpCount_wk1Expr, exprOpCount_renExpr, compOpSampCount_wk1Comp,
    compOpSampCount_renComp, hPureNone, hG1, hG2, hPr, hPo, hDrSnd, hSam]

private theorem spkDlArmHaltedC_opSampCount_le (q : ℕ) (hℓ : ℓ < 10 ^ 6) :
    compOpSampCount (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
      (spkDlArmHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q) ≤ 5400000 := by
  let tbl := sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
  let stbl := ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)
  have hPureNone : ∀ p, (tbl (.inl (.inl (.inl (.inl p))))).isSome = false := fun _ => rfl
  have hDP := exprOpCount_liftExpr_pure_eq_zero_of tbl hPureNone
    (dlPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q) rfl
  have hDQ := exprOpCount_liftExpr_pure_eq_zero_of tbl hPureNone
    (dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q) rfl
  have hDrRecv := fun {Γ'} inpE => drReceiveAtomicC_opSampCount_le_of tbl stbl
    (ptStbl_sCost_le (extractPtPrfBaseIface ℓ Pt)) hℓ (Γ := Γ') inpE
  change compOpSampCount tbl stbl
    (spkDlArmHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q) ≤ 5400000
  auto_op_count [exprOpCount_wk1Expr, exprOpCount_renExpr, compOpSampCount_wk1Comp,
    compOpSampCount_renComp, hPureNone, hDP, hDQ, hDrRecv]

private theorem spkIjArmC_opSampCount_le (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) :
    compOpSampCount (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
      (spkIjArmC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep) ≤ 5400000 := by
  let tbl := sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
  let stbl := ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)
  have hPureNone : ∀ p, (tbl (.inl (.inl (.inl (.inl p))))).isSome = false := fun _ => rfl
  have hIP := exprOpCount_liftExpr_pure_eq_zero_of tbl hPureNone
    (ijPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1) qep) rfl
  have hIjPre : exprOpCount tbl
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam)
        (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1))) ≤ 2 := by
    have hTrZ := exprOpCount_liftExpr_pure_eq_zero_of tbl hPureNone
      (e2eInTransitE (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT) q
        (Γ := [.prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))])
        (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))) rfl
    have hSafeZ := exprOpCount_liftExpr_pure_eq_zero_of tbl hPureNone
      (e2eSafeInjE (ℓ := ℓ) (O' := e2eOps ℓ zeroPqxdhPrims C K decT encT) (2 + 1)
        (Γ := [.prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))]) (.fst .v0)) rfl
    have hCurveSome : ∀ o, (tbl (.inl (.inr (.inr o)))).isSome = true := by rintro (_ | _) <;> rfl
    have hRka : exprOpCount tbl
        (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam)
          (ratchetKeyAdmissibleE (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K)
            (decT := decT) (encT := encT)
            (Γ := [.prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))])
            (.snd (.snd .v0)))) ≤ 2 := by
      dsimp only [ratchetKeyAdmissibleE, wireInnerBytesE, parsePreKeyWireE, decEncCheckE,
        e2ePureOp, e2eCurveOp, liftExpr, liftOpExpr, liftPureOpExpr, liftCurveOpExpr,
        sessPureOp, sessCurveOp, AutoSessRestOps.exprOpCount, Expr.v0]
      simp [AutoSessRestOps.exprOpCount, hPureNone, hCurveSome]
    dsimp only [ijPreE2EE, orE, isSomeE, otherE, pGet, e2eGsSt, e2eGsWin, smRRecvE]
    dsimp only [liftExpr, AutoSessRestOps.exprOpCount, Expr.v0, otherE] at hTrZ hSafeZ hRka ⊢
    omega
  have hDrRecv := fun {Γ'} inpE => drReceiveAtomicC_opSampCount_le_of tbl stbl
    (ptStbl_sCost_le (extractPtPrfBaseIface ℓ Pt)) hℓ (Γ := Γ') inpE
  change compOpSampCount tbl stbl
    (spkIjArmC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep) ≤ 5400000
  auto_op_count [exprOpCount_wk1Expr, exprOpCount_renExpr, compOpSampCount_wk1Comp,
    compOpSampCount_renComp, hPureNone, hIP, hIjPre, hDrRecv]

private theorem spkStepHaltedC_opSampCount_le (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) :
    compOpSampCount (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
      (spkStepHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep) ≤ 5500000 := by
  let tbl := sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
  let stbl := ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)
  have hSend := spkSendOrChallHaltedC_opSampCount_le (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) qep q hℓ
  have hDl := spkDlArmHaltedC_opSampCount_le (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q hℓ
  have hIj := spkIjArmC_opSampCount_le (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) qep q hℓ
  have hCr := drCrArmC_opSampCount_eq_zero_of (I' := withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) rfl
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    tbl stbl (fun _ => rfl) q
  change compOpSampCount tbl stbl
    (spkStepHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep) ≤ 5500000
  dsimp only [spkStepHaltedC, AutoSessRestOps.compOpSampCount, AutoSessRestOps.exprOpCount,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v5]
  dsimp only [Expr.v0] at hCr
  rw [compOpSampCount_wk1Comp, compOpSampCount_wk1Comp, compOpSampCount_wk1Comp,
    compOpSampCount_wk1Comp, hCr]
  dsimp only [tbl, stbl] at hSend hDl hIj ⊢
  omega

end SpkLeakStepOpCount

/-- **Unconditional `spkHopBudgetN q qep ℓ` bound on lifted `wOpSamp` primitive queries of
`(v1SpkHaltedTier1 …).spkLeakRed` across all `ℓ, q, qep : ℕ`.** -/
theorem v1SpkHaltedTier1_spkLeakRed_wOpSamp_le {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
      (v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).spkLeakRed).totalQueries
      (wOpSamp (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)))
      (fun _ => 0) q ≤ spkHopBudgetN q qep ℓ := by
  let I := extractPtPrfBaseIface ℓ Pt; let PrfI := extractPtPrfIface ℓ Pt
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)
  let tbl := sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
  let stbl := ptStbl ℓ Pt (PtPrfG Pt) I
  let wTag := wOpSamp (withAtomicSmp I) Emb tbl stbl
  have hBudGe := spkHopBudgetN_ge q qep ℓ
  rw [liftSessBaseRed_totalQueries]; dsimp only [v1SpkHaltedTier1]
  rw [mkSpkCostedRedsHalted_spkLeakRed]; unfold spkLeakRedHaltedTier1
  split_ifs with hℓ
  · dsimp only [spkLeakRedRInProgHaltedReal, liftRed, CostedReduction.totalQueries]
    have hInit : (liftC PrfI Emb tbl stbl
        (spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam)).queries
        wTag (fun _ => 0) ≤ 70000 :=
      ((liftC_queries_wOpSamp_le_compOpSampCount PrfI Emb tbl stbl _).trans
        (compOpSampCount_le_cost_of tbl stbl atomicSessionOps_cost_pos (ptStbl_sCost_le I) _)).trans
        (spkInitHaltedC_cost_tier1 C K Dh encPt encT decT idA idB lam)
    have hFin : (liftC PrfI Emb tbl stbl
        (Comp.ret (orE (boolEq (.fst (.snd (.snd (.fst .v0)))) .v1)
          (.fst (.snd (.snd (.snd (.fst .v0))))) :
          Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
            [Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub.spkHaltedStTy ℓ Pt,
              .bool] .bool))).queries wTag (fun _ => 0) = 0 :=
      liftE_queries_eq_zero_of_qFree PrfI Emb tbl stbl _ (qFree_of_pure_of tbl (fun _ => rfl) _ rfl) _
    have hStepQ : (liftC PrfI Emb tbl stbl
        (spkStepHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q (qepClamp qep q))).queries
        wTag (fun _ => 0) ≤ 5500000 :=
      (liftC_queries_wOpSamp_le_compOpSampCount PrfI Emb tbl stbl _).trans
        (spkStepHaltedC_opSampCount_le (qep := qepClamp qep q) (q := q) hℓ)
    have hMul : q * (liftC PrfI Emb tbl stbl
        (spkStepHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q (qepClamp qep q))).queries
        wTag (fun _ => 0) ≤ 5500000 * q := by
      rw [Nat.mul_comm 5500000]; exact Nat.mul_le_mul_left q hStepQ
    dsimp only [I, PrfI, Emb, tbl, stbl, wTag, withAtomicSmp, extractPtPrfBaseIface,
      extractPtPrfIface, ReductionDsl.atomicPrfIface] at hInit hFin hStepQ hMul ⊢
    omega
  · have hle := Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped.liftRed_totalQueries_wOpSamp_le_totalCost
      (I := withAtomicSmp I) (Emb := Emb) (tbl := tbl) (stbl := stbl)
      (fun o _ => atomicSessionOps_cost_pos o)
      (by rintro (_ | _ | (_ | _ | _ | _)) hs <;>
            first | exact Bool.noConfusion hs | simp [AtomicUnifBase.cost])
      (dummyBoolSessionRed PrfI BV256) q
    have hd : (dummyBoolSessionRed (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        PrfI BV256).totalCost q = 6 + q * 24 := by
      simp [dummyBoolSessionRed, CostedReduction.totalCost, PrfI, extractPtPrfIface,
        ReductionDsl.atomicPrfIface, ReductionDsl.e2eSessionCodec, Comp.cost, Expr.cost]; omega
    dsimp only [I, PrfI, Emb, tbl, stbl] at hle hd ⊢
    omega

end WOpSampBounds

end Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
