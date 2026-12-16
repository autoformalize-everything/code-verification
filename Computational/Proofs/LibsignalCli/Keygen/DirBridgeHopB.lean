/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.StatementPqKeygen
public import Computational.Specifications.LibsignalCli.KeygenBudgets
-- proof-setup: allow-public-import (cliE2EExpWithKiCoinLogged in exported theorem statement)
public import Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs
-- proof-setup: allow-public-import (L_bh in exported theorem statement)
public import Computational.Proofs.SpecLemmas.Game.BhShallowHelpers
-- proof-setup: allow-public-import (wkgAdv in exported theorem statement)
public import Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase
-- proof-setup: allow-public-import (cliDslBA_hop1Keygen in exported theorem statement)
public import Computational.Proofs.LibsignalCli.Keygen.Hop1FixA
public import VCVio.EvalDist.EvalDistEq
import Computational.Proofs.E2E.BhAdapterIjHelpersV1Core
import Computational.Proofs.E2E.Dsl.ClampsLossless
import Computational.Proofs.E2E.Dsl.CliAdapterCosted
import Computational.Proofs.E2E.Dsl.SmReachInv
import Computational.Proofs.E2E.Dsl.SmReachInvParty
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Hop B Coupling: `L_bh ∘ wkgAdv` equals `cliDslBA_hop1Keygen` in `cliE2EExpWithKiCoinLogged`

Direct state-coupled induction over `A.run : OracleComp (cliGameSpec S ℓ (BitVec 512)) Bool`
running inside the send-coin-logged model driver `cliE2EDrvImplWithCoinLogged` (`logDrvImpl`),
coupling `(w : WkgState S, sL : CliAdapterState S)` on the LHS (`L_bh` applied to `wkgAdv`) with
`sR : (cliAdapterKeygenStateTy S ℓ).denote` on the RHS (`cliAdapterHop1KeygenProg`), together with
the driver invariants (`MirrorKiInv`, `DrvSmReachInv`, `DrvWirePartyInv`).
Every query arm matches identically except post-accept Bob `.dl` on a partnered `PreKeySignalMessage`
whose inner payload also decodes as a `PreKeySignalMessage`, where LHS discards one uniform
`BitVec 256` draw while RHS sees `inTransit = none` — discharged in `EvalDistEq` (`=ᵈ`).
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopB

open MeasureTheory (Measure)
open OracleComp OracleSpec
open _root_.ReductionDsl (Comp Env Expr Ty Var handlerImpl)
open _root_.SignalPqxdh (
  CryptoWellFormedPrimitivesδ HandshakeHdr KeyIndQuery KeyIndResponse KeyIndState
  PreKeyBundleInput Primitives QueryBudget SessionId Setup pqxdhKeyIndImpl1KeyReal
)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.HMAC (keyToBytes32)
open _root_.CryptoGames.LibsignalSession (
  Crypto GhostState IdentityKey PublicKey SignalMessage
)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open _root_.CryptoGames.SM (GameState RecvResult)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.SignalSession (realPEParams realPEParamsWithKeygen stdinCapBytes)
open CryptoVerification.E2E (
  BHAdapterInstMeta BHDRCtlQuery BHE2EDrvState BHE2ESmResp BHModelInst BinState Bytes
  CliAdapterState CliGameAdversary CliGameAdversaryPerInstanceBounded L_bh ModelDriverBase
  ModelDriverInstanceMeta PreKeyMessageFields RecordExtras SetupMatchesKeygen
  allTestedSessionsFresh bhAlicePreKeyMsgE bhBaseMirror bhBaseOpkOk bhBinStateOfParty
  bhDecodePreKeyMsgE bhDecodePreKeyMsgERaw bhDrvKiQueryOk bhDrvSessionInitPrin?
  bhE2EDrvInstClean bhE2EDrvWon bhE2EFinishStartSpk bhE2EGuard bhE2EInstIkACorr bhE2EMirror
  bhE2EStepLocalSm bhExpectedPreKeyMsg bhFwdU bhGameSpec bhHdrOfPreKeyMsg bhInitRegId
  bhInstExtrasA bhInstExtrasB bhIsBobAcceptSMResp bhIsBobRecvSMQuery bhKiRefusedByInstMeta bhLiftP
  bhModelSmDefault bhNoOpkRespPromoted bhPackSmResp bhParseDjbKeyField bhParseInnerMsgFieldWithRest
  bhParseKyberCtField bhParseOptPreKeyId bhParseUint32Field bhPartneredInnerBytes
  bhReadProstVarint bhShallowAdapterGameStep bhShallowAdapterImpl bhShallowAliceUpdate
  bhShallowBobUpdate bhShallowParsePreKey bhShallowQueryTarget bhShallowSplitWhisper
  bhShallowStepMirrorGuard bhShallowUpdateInstMeta bhShallowWrapWhisper bhTargetGameSpec
  bhUnpackSmResp bhWrapSendOut binStateOfUnderExtras cliAdapterInitState
  cliGameAdversaryReassoc cliGameSpec compositionLocalStart configRefuseEarlyBobCorr
  encStateUnderExtras encodeRecordUnderExtras modelPrimsWithKeygen oracleImplRM
  paramsIdsWithSpqr sessionSchemeFixedSpk shortCiphertext smSchemeCoinLogged wirePrekey
  wireWhisper
)
open CryptoVerification.E2E.Abstract (realMathOracles)
open CryptoVerification.E2E.BhAdapterIjHelpersV1 (
  injectPost injectR_run params_receive_nil params_receive_wirePrekey_cons
  params_receive_wireWhisper_cons ratchetKeyOnCurve_wireWhisper_cons
)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (
  B BV256 BV512 E2EAdapterTag E2EPureOp E2EUnifBase FinT PB PU32 PlainT U32 boolToParty
  bundleOfV bundleT bundleV e2eAdapterCodec e2eAdapterIface e2eAdapterOps e2eEncodeSessionRecord
  e2ePartneredInnerBytes e2ePureOps e2eRecordExtras e2eSig hdrOfV hdrT hdrV keyIndQdec keyIndQenc
  keyIndQT keyIndRdec keyIndRenc keyIndRT partyToBool recvResultDec recvResultEnc recvResultT sidOfV
  sidT sidV smQenc smQT smRdec
)
open Computational.Proofs.E2E.Dsl.ClampsLossless (
  aesCbcEncrypt_length_eq e2ePartneredInnerBytes_lossless
  e2ePureOps_eval_parsePreKeyWire_lossless e2ePureOps_eval_wrapPreKeyWire_lossless
  e2ePureOps_eval_wrapWhisperWire_lossless encodeRecordUnderExtras_length_le_708531
  signalMsgNew_serialized_length_le
)
open Computational.Proofs.E2E.Dsl.CliAdapterCosted (
  KiFreshKeys eval_initRegIdExpr eval_sidEqExpr kiFreshKeys_pqxdhKeyIndImpl1KeyReal
  sendEntryToV sidEqExpr
)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (
  bhCtlUnStart byte1ToNatE capOkBytesExpr cliQuery e2eBhAdapterCodec e2eBhAdapterIface
  initRegIdExpr isEmptyBytesExpr
)
open Computational.Proofs.E2E.Dsl.CliAdapterTblByKind (isRoQueryExpr)
open Computational.Proofs.E2E.Dsl.SmReachInv (
  DrvSmReachInv GameReachInv drvSmReachInv_bhE2EStepLocalSm
  drvSmReachInv_compositionLocalStart drvSmReachInv_empty drvSmReachInv_mirror
)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (
  PartyReachInv serializedPartyAddresses_length_le_128 spqrV1Send_pqMsg_length_le_96
)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (
  e2eDecodePreKeyMsg_eq e2eExpectedPreKeyMsg_eq e2eHdrOfPreKeyMsg_eq
)
open Computational.Proofs.E2E.Dsl.TablesHonest (
  adapterCrArm adapterInstMetaT adapterNoneSmRespExpr adapterPureOp boolToParty_partyToBool
  bundleOfV_bundleV bundleV_bundleOfV eval_adapterPureOp hdrOfV_hdrV hdrV_hdrOfV
  keyIndQdec_keyIndQenc keyIndRdec_keyIndRenc recvResultDec_recvResultEnc sidOfV_sidV
)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (
  M_id_on M_on M_opk_on M_send_on M_spk_on
)
open Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs (
  CoinLogM bhE2EStepLocalSmCoinLogged cliE2EDrvImplWithCoinLogged cliE2EExpWithKiCoinLogged
  forgetCoinW forgetCoinW_bhE2EStepLocalSmCoinLogged
)
open Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase (
  WkgInstMeta WkgState bv256LowU32 clampScalar25519_32 guardPromoteWkg keygenExtrasA
  keygenExtrasB rewrapSessionRecord rewrapSessionRecord_encodeRecordUnderExtras
  shiftBundleDown shiftBundleUp shiftHdrDown shiftHdrUp stepWkgMirrorNonInit
  translateKeyIndQDown translateKeyIndRUp wkgAdv wkgHandle wkgLiftUnif wkgWithInst
)
open Computational.Proofs.LibsignalCli.Keygen.Hop1FixA (
  bv256LowU32Expr byteAt32ToNatExpr clampScalar25519Expr cliAdapterChArmKeygen
  cliAdapterDlArmKeygen cliAdapterHop1KeygenAtomic cliAdapterHop1KeygenAtomic_eval_eq
  cliAdapterHop1KeygenHandle cliAdapterHop1KeygenProg cliAdapterIjArmKeygen
  cliAdapterKeygenStateTy cliAdapterKiOrCtlArmHop1Keygen cliAdapterSmDispatchKeygen
  cliAdapterTrArmKeygen cliAliceUpdateStateKeygenExpr cliBobUpdateStateKeygenExpr
  cliDslBA_hop1Keygen drvMirrorKeygenTy eval_clampScalar25519Expr guardPromoteKeygenExpr
  isUninitGenOpkExpr shiftBundleDownExpr shiftBundleUpExpr shiftHdrDownExpr shiftHdrUpExpr
  shiftPu32DownExpr shiftPu32UpExpr sidInitPrinExpr stepBaseMirrorKeygenNonInitExpr
  translateKeyIndQDownExpr translateKeyIndRUpExpr
)

/-- Bundled static parameters for the Hop B coupling proofs. -/
private structure HopBCtx where
  S : Setup
  ℓ : ℕ
  Pt : Type
  P : Primitives
  ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp)
  C : Crypto
  K : MlKem
  qep : ℕ
  decT : PublicKey → Option Pt
  encT : Pt → PublicKey

private abbrev LogDrvState (S : Setup) (ℓ : ℕ) : Type :=
  BHE2EDrvState S ℓ × List (BitVec 512)

/-! ## 1. `EvalDistEq`, coin-logged driver, and query-fusion plumbing -/

section Plumbing


private theorem evalDistEq_bind_const_prob {α β : Type} (mx : ProbComp α) (my : ProbComp β) :
    (mx >>= fun _ => my) =ᵈ my :=
  EvalDistEq.of_forall_prEvent_eq fun p => by rw [map_bind, OracleComp.prEvent_bind_const]

private theorem evalDistEq_bind_support {α β : Type} (mx : ProbComp α)
    {f g : α → ProbComp β} (h : ∀ a ∈ support mx, f a =ᵈ g a) :
    (mx >>= f) =ᵈ (mx >>= g) := by
  let _ : MeasurableSpace β := ⊤
  exact EvalDistEq.of_evalDist_eq
    (OracleComp.evalDist_bind_congr_of_support mx f g fun a ha => (h a ha).evalDist_eq)

private theorem mem_support_map_hopB {α β : Type} {f : α → β} {oa : ProbComp α} {y : β} :
    y ∈ support (f <$> oa) ↔ ∃ x ∈ support oa, f x = y := by
  simp only [map_eq_bind_pure_comp, Function.comp_def, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff, eq_comm]

private def logDrvImpl (ctx : HopBCtx) :
    QueryImpl (unifSpec + bhTargetGameSpec ctx.S ctx.ℓ (BitVec 512))
      (StateT (LogDrvState ctx.S ctx.ℓ) ProbComp) := fun q =>
  StateT.mk fun s =>
    (fun x => (x.1.1, (x.1.2, s.2 ++ x.2))) <$>
      WriterT.run
        ((cliE2EDrvImplWithCoinLogged ctx.P ctx.ki ctx.C ctx.K ctx.qep ctx.decT ctx.encT q).run s.1)

private theorem run_liftM_prob_hopB {α : Type} (c : ProbComp α) :
    WriterT.run (liftM c : CoinLogM α) = (fun a => (a, ([] : List (BitVec 512)))) <$> c := rfl

private theorem run_coinLogged_eq_logDrvImpl {ctx : HopBCtx} {α : Type}
    (oa : OracleComp (unifSpec + bhTargetGameSpec ctx.S ctx.ℓ (BitVec 512)) α)
    (σ : BHE2EDrvState ctx.S ctx.ℓ) (log : List (BitVec 512)) :
    (fun x => (x.1.1, (x.1.2, log ++ x.2))) <$>
        WriterT.run
          ((simulateQ
            (cliE2EDrvImplWithCoinLogged ctx.P ctx.ki ctx.C ctx.K ctx.qep ctx.decT ctx.encT)
            oa).run σ) =
      (simulateQ (logDrvImpl ctx) oa).run (σ, log) := by
  induction oa using OracleComp.inductionOn generalizing σ log with
  | pure _ => simp [StateT.run_pure, List.empty_eq]
  | query_bind q k ih =>
    have hqRun : (logDrvImpl ctx q).run (σ, log) =
        (fun x => (x.1.1, (x.1.2, log ++ x.2))) <$>
          WriterT.run
            ((cliE2EDrvImplWithCoinLogged ctx.P ctx.ki ctx.C ctx.K ctx.qep ctx.decT ctx.encT q).run
              σ) := by
      simp [logDrvImpl, StateT.run_mk, map_eq_bind_pure_comp]
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
      monadLift_self, StateT.run_bind, WriterT.run_bind, hqRun, map_eq_bind_pure_comp,
      Function.comp_def, id_eq, bind_assoc, pure_bind]
    refine bind_congr fun a => ?_
    simpa only [map_eq_bind_pure_comp, Function.comp_def, List.append_assoc] using
      ih a.1.1 a.1.2 (log ++ a.2)

private theorem logDrvImpl_unif {ctx : HopBCtx} (u : ℕ) (σ : BHE2EDrvState ctx.S ctx.ℓ) (log : List (BitVec 512)) :
    (logDrvImpl ctx (.inl u)).run (σ, log) =
      ((query (spec := unifSpec) u : ProbComp (Fin (u + 1))) >>= fun r => pure (r, (σ, log))) := by
  unfold logDrvImpl cliE2EDrvImplWithCoinLogged
  change (fun x => (x.1.1, (x.1.2, log ++ x.2))) <$>
      WriterT.run
        ((StateT.lift (liftM (query (spec := unifSpec) u : ProbComp (Fin (u + 1))))).run σ) = _
  simp only [StateT.run_lift, WriterT.run_bind, WriterT.run_pure, run_liftM_prob_hopB,
    map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, List.empty_eq, List.append_nil]

private theorem logDrvImpl_ki {ctx : HopBCtx} (kq : KeyIndQuery ctx.S)
    (σ : BHE2EDrvState ctx.S ctx.ℓ) (log : List (BitVec 512)) :
    (logDrvImpl ctx (.inr (.inl (.inl kq)))).run (σ, log) =
      if !bhDrvKiQueryOk ctx.P σ.toModelDriverBase kq then
        pure (.noneResp, (σ, log))
      else if bhKiRefusedByInstMeta σ.instMeta kq then
        pure (.noneResp, (σ, log))
      else
        (fun p => (p.1, (bhE2EMirror { σ with st := p.2 } kq p.1, log))) <$>
          ((ctx.ki kq).run σ.st) := by
  unfold logDrvImpl cliE2EDrvImplWithCoinLogged
  dsimp only [StateT.run_mk]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases h1 : (!bhDrvKiQueryOk ctx.P σ.toModelDriverBase kq)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : bhKiRefusedByInstMeta σ.instMeta kq = true
    · simp only [h2, ↓reduceIte, StateT.run_pure, WriterT.run_pure, map_pure, List.empty_eq,
        List.append_nil]
    · simp only [Bool.not_eq_true] at h2
      simp only [h2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
        StateT.run_set, StateT.run_pure, WriterT.run_bind, WriterT.run_pure, run_liftM_prob_hopB,
        map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, List.empty_eq,
        List.append_nil]
  · simp only [↓reduceIte, StateT.run_pure, WriterT.run_pure, map_pure, List.empty_eq,
      List.append_nil]

private theorem logDrvImpl_ctl {ctx : HopBCtx} (sid : SessionId ctx.S)
    (σ : BHE2EDrvState ctx.S ctx.ℓ) (log : List (BitVec 512)) :
    (logDrvImpl ctx (.inr (.inl (.inr (.startDR sid))))).run (σ, log) =
      (fun p => (p.1, (p.2, log))) <$> compositionLocalStart ctx.ki ctx.C ctx.K (some σ.b) σ sid := by
  unfold logDrvImpl cliE2EDrvImplWithCoinLogged
  dsimp only [StateT.run_mk]
  simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure,
    WriterT.run_bind, WriterT.run_pure, run_liftM_prob_hopB, map_eq_bind_pure_comp,
    Function.comp_def, bind_assoc, pure_bind, List.empty_eq, List.append_nil]

private theorem logDrvImpl_sm {ctx : HopBCtx} (i : ℕ)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ctx.ℓ) (BitVec 512) Bytes).Domain)
    (σ : BHE2EDrvState ctx.S ctx.ℓ) (log : List (BitVec 512)) :
    (logDrvImpl ctx (.inr (.inr ⟨i, sq⟩))).run (σ, log) =
      (fun x => (bhUnpackSmResp sq x.1.1, (x.1.2, log ++ x.2))) <$>
        WriterT.run (bhE2EStepLocalSmCoinLogged ctx.C ctx.K ctx.qep ctx.decT ctx.encT σ i sq) := by
  unfold logDrvImpl cliE2EDrvImplWithCoinLogged
  dsimp only [StateT.run_mk]
  simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure,
    WriterT.run_bind, WriterT.run_pure, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
    pure_bind, List.empty_eq, List.append_nil]

private theorem logDrvImpl_sm_unclean {ctx : HopBCtx} {σ : BHE2EDrvState ctx.S ctx.ℓ} {log : List (BitVec 512)}
    {idx : ℕ} (hUnclean : bhE2EDrvInstClean σ idx = false)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ctx.ℓ) (BitVec 512) Bytes).Domain) :
    (logDrvImpl ctx (.inr (.inr ⟨idx, sq⟩))).run (σ, log) =
      pure (bhUnpackSmResp sq (none, none, none), (σ, log)) := by
  rw [logDrvImpl_sm]
  simp [bhE2EStepLocalSmCoinLogged, hUnclean, List.empty_eq]

private theorem logDrvImpl_sm_none {ctx : HopBCtx} {σ : BHE2EDrvState ctx.S ctx.ℓ} (log : List (BitVec 512))
    {i : ℕ} (hNone : σ.insts[i]? = none)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ctx.ℓ) (BitVec 512) Bytes).Domain) :
    (logDrvImpl ctx (.inr (.inr ⟨i, sq⟩))).run (σ, log) = pure (bhModelSmDefault sq, (σ, log)) := by
  rw [logDrvImpl_sm]
  unfold bhE2EStepLocalSmCoinLogged
  by_cases hcl : (!bhE2EDrvInstClean σ i) = true
  · simp only [hcl, ↓reduceIte, WriterT.run_pure, map_pure, List.empty_eq, List.append_nil]
    rcases sq with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _ <;> rfl
  · simp only [hcl, Bool.false_eq_true, ↓reduceIte, hNone, WriterT.run_pure, map_pure,
      List.empty_eq, List.append_nil]
    rcases sq with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _ <;> rfl

private theorem simulateQ_query_hopB {ι : Type} {spec : OracleSpec ι} {m : Type → Type}
    [Monad m] [LawfulMonad m] (impl : QueryImpl spec m) (q : spec.Domain) :
    simulateQ impl (query (spec := spec) q) = impl q := by
  change simulateQ impl (liftM (OracleSpec.query (spec := spec) q)) = impl q
  rw [simulateQ_query]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]

private def reassocImpl {S : Setup} {ℓ : ℕ} :
    QueryImpl (cliGameSpec S ℓ (BitVec 512))
      (OracleComp (unifSpec + bhGameSpec S ℓ (BitVec 512)))
  | .inl (.inl (.inl n)) => query (spec := unifSpec + bhGameSpec S ℓ (BitVec 512)) (.inl n)
  | .inl (.inl (.inr kq)) =>
      query (spec := unifSpec + bhGameSpec S ℓ (BitVec 512)) (.inr (.inl (.inl kq)))
  | .inl (.inr cq) => query (spec := unifSpec + bhGameSpec S ℓ (BitVec 512)) (.inr (.inl (.inr cq)))
  | .inr dq => query (spec := unifSpec + bhGameSpec S ℓ (BitVec 512)) (.inr (.inr dq))

private theorem logDrvImpl_simulateQ_bhLiftP {ctx : HopBCtx} {α : Type}
    (c : ProbComp α) (σ : BHE2EDrvState ctx.S ctx.ℓ) (log : List (BitVec 512)) :
    (simulateQ (logDrvImpl ctx)
      (bhLiftP (G := bhTargetGameSpec ctx.S ctx.ℓ (BitVec 512)) c)).run (σ, log) =
      (fun x => (x, (σ, log))) <$> c := by
  induction c using OracleComp.inductionOn with
  | pure a => simp [bhLiftP, simulateQ_pure, StateT.run_pure]
  | query_bind u k ih =>
    unfold bhLiftP
    rw [simulateQ_query_bind, simulateQ_bind, StateT.run_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, monadLift_self, bhFwdU]
    rw [simulateQ_query_hopB, logDrvImpl_unif]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, id_eq]
    congr 1
    funext r
    simpa only [bhLiftP, map_eq_bind_pure_comp, Function.comp_def] using ih r

private theorem logDrvImpl_simulateQ_wkgLiftUnif {ctx : HopBCtx} {α : Type}
    (c : ProbComp α) (sL : CliAdapterState ctx.S)
    (σ : BHE2EDrvState ctx.S ctx.ℓ) (log : List (BitVec 512)) :
    (simulateQ (logDrvImpl ctx)
      ((simulateQ (bhShallowAdapterImpl ctx.S ctx.ℓ (BitVec 512))
        (simulateQ reassocImpl (wkgLiftUnif (S := ctx.S) (ℓ := ctx.ℓ) c))).run sL)).run (σ, log) =
      (fun x => ((x, sL), (σ, log))) <$> c := by
  induction c using OracleComp.inductionOn with
  | pure a => simp [wkgLiftUnif, simulateQ_pure, StateT.run_pure]
  | query_bind u k ih =>
    unfold wkgLiftUnif
    rw [simulateQ_query_bind, simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind,
      StateT.run_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, monadLift_self]
    rw [simulateQ_query_hopB]
    dsimp only [reassocImpl]
    rw [simulateQ_query_hopB]
    dsimp only [bhShallowAdapterImpl, bhFwdU]
    rw [StateT.run_mk, simulateQ_bind, StateT.run_bind, simulateQ_query_hopB, logDrvImpl_unif]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, id_eq,
      simulateQ_pure, StateT.run_pure]
    congr 1
    funext r
    simpa only [wkgLiftUnif, map_eq_bind_pure_comp, Function.comp_def] using ih r

end Plumbing

/-! ## 2. Pure-expression evaluation and canonical tag-3 `PreKeySignalMessage` lemmas -/

section PureEvalAndPreKey

variable {S : Setup} {ℓ : ℕ} {Pt : Type}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
  {Γ : List (Ty (e2eSig ℓ))}

private theorem env_get_zero {Sg : _root_.ReductionDsl.Sig} {Δ : List (Ty Sg)} {t : Ty Sg}
    (x : t.denote) (ρ : Env Δ) : (Env.cons x ρ).get .zero = x := rfl

private theorem env_get_succ {Sg : _root_.ReductionDsl.Sig} {Δ : List (Ty Sg)} {t u : Ty Sg}
    (x : u.denote) (ρ : Env Δ) (v : Var Δ t) : (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

private theorem msgPreamble_byte_1_0_hopB (b : BitVec 8) :
    (match CryptoVerification.LibsignalSpqrV1.msgPreamble [b, 1#8, 0#8] with
      | .ok p => some (p.version, (p.epoch, (p.index, p.remaining.take [b, 1#8, 0#8].length)))
      | .error _ => none) = some (b, (1#64, (0, []))) := by
  revert b
  decide

private theorem eval_byte1ToNatE_hopB
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ (B 1)) (ρ : Env Γ) (b : BitVec 8)
    (he : e.eval ρ = [b]) : (byte1ToNatE e).eval ρ = b.toNat := by
  have h1 : (adapterPureOp (decT := decT) (encT := encT) (.bytesLit 2 [1#8, 0#8])
      (Γ := Γ) .unit).eval ρ = [1#8, 0#8] := eval_adapterPureOp _ _ _
  have h2 : (adapterPureOp (decT := decT) (encT := encT) (.bytesCat 1 2)
      (.pair e (adapterPureOp (.bytesLit 2 [1#8, 0#8]) .unit))).eval ρ = [b, 1#8, 0#8] := by
    refine (eval_adapterPureOp _ _ _).trans ?_
    change e.eval ρ ++ _ = _
    rw [he, h1]
    rfl
  have h3 : (adapterPureOp (decT := decT) (encT := encT) (.bytesWiden 3 29)
      (adapterPureOp (.bytesCat 1 2)
        (.pair e (adapterPureOp (.bytesLit 2 [1#8, 0#8]) .unit)))).eval ρ = [b, 1#8, 0#8] :=
    (eval_adapterPureOp _ _ _).trans h2
  have h4 : (adapterPureOp (decT := decT) (encT := encT) .spqrParsePreamble
      (adapterPureOp (.bytesWiden 3 29)
        (adapterPureOp (.bytesCat 1 2)
          (.pair e (adapterPureOp (.bytesLit 2 [1#8, 0#8]) .unit))))).eval ρ =
      some (b, (1#64, (0, []))) :=
    (eval_adapterPureOp _ _ _).trans
      ((congrArg (E2EPureOp.eval ℓ .spqrParsePreamble) h3).trans (msgPreamble_byte_1_0_hopB b))
  unfold byte1ToNatE
  rw [Expr.eval, h4]
  rfl

private theorem eval_byteAt32ToNatExpr_hopB
    (bs : Expr (e2eAdapterOps ℓ decT encT) Γ (B 32)) (ρ : Env Γ)
    (v : List (BitVec 8)) (hv : bs.eval ρ = v) (k : ℕ) (hk : k < v.length) :
    (byteAt32ToNatExpr bs k).eval ρ = (v[k]'hk).toNat := by
  unfold byteAt32ToNatExpr
  refine eval_byte1ToNatE_hopB _ ρ (v[k]'hk) ?_
  rw [eval_adapterPureOp, eval_adapterPureOp]
  change ((bs.eval ρ).drop k).take 1 = [v[k]'hk]
  rw [hv, List.take_one_drop_eq_of_lt_length hk, List.get_eq_getElem]

private theorem eval_bv256LowU32Expr
    (r : Expr (e2eAdapterOps ℓ decT encT) Γ BV256) (ρ : Env Γ) :
    (bv256LowU32Expr r).eval ρ = bv256LowU32 (r.eval ρ) := by
  let bs := keyToBytes32 (r.eval ρ)
  have hlen : bs.length = 32 := by simp [bs, keyToBytes32]
  have h0 : 0 < bs.length := by omega
  have h1 : 1 < bs.length := by omega
  have h2 : 2 < bs.length := by omega
  have h3 : 3 < bs.length := by omega
  let ρ' : Env (B 32 :: Γ) := .cons bs ρ
  have hb0 := eval_byteAt32ToNatExpr_hopB (decT := decT) (encT := encT) .v0 ρ' bs rfl 0 h0
  have hb1 := eval_byteAt32ToNatExpr_hopB (decT := decT) (encT := encT) .v0 ρ' bs rfl 1 h1
  have hb2 := eval_byteAt32ToNatExpr_hopB (decT := decT) (encT := encT) .v0 ρ' bs rfl 2 h2
  have hb3 := eval_byteAt32ToNatExpr_hopB (decT := decT) (encT := encT) .v0 ρ' bs rfl 3 h3
  unfold bv256LowU32Expr bv256LowU32
  dsimp only [Expr.eval]
  have htoB : (adapterPureOp (decT := decT) (encT := encT) .bv256ToBytes32 r).eval ρ = bs :=
    eval_adapterPureOp _ _ _
  rw [htoB]
  change (adapterPureOp (decT := decT) (encT := encT) .u32OfNat _).eval ρ' = _
  rw [eval_adapterPureOp]
  dsimp only [E2EPureOp.eval, Expr.eval]
  rw [hb0, hb1, hb2, hb3]
  change BitVec.ofNat 32 _ = BitVec.ofNat 32
    ((bs.getD 0 0#8).toNat + 256 * ((bs.getD 1 0#8).toNat +
      256 * ((bs.getD 2 0#8).toNat + 256 * (bs.getD 3 0#8).toNat)))
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3, Option.getD_some]

private theorem eval_clampScalar25519Expr_any
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ (PB 32)) (ρ : Env Γ) :
    (clampScalar25519Expr e).eval ρ = clampScalar25519_32 (e.eval ρ) := by
  unfold clampScalar25519_32
  by_cases hlen : (e.eval ρ).length = 32
  · simp only [hlen, beq_self_eq_true, ↓reduceIte]
    exact eval_clampScalar25519Expr e ρ hlen
  · have hbeq : ((e.eval ρ).length == 32) = false := beq_eq_false_iff_ne.mpr hlen
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    let ρ' : Env (B 32 :: PB 32 :: Γ) :=
      .cons (CryptoVerification.E2E.ofU8 (e.eval ρ)) (.cons (e.eval ρ) ρ)
    have hCond : (Expr.eqN (adapterPureOp (decT := decT) (encT := encT) (.bytesLen 32)
        (Expr.v0 (Γ := PB 32 :: Γ))) (.nat 32)).eval ρ' = false := by
      change decide ((adapterPureOp (decT := decT) (encT := encT) (.bytesLen 32)
        (Expr.v0 (Γ := PB 32 :: Γ))).eval ρ' = 32) = false
      rw [eval_adapterPureOp]
      exact decide_eq_false
        (by simpa [E2EPureOp.eval, ρ', Expr.eval, Expr.v0, env_get_zero, CryptoVerification.E2E.ofU8] using hlen)
    unfold clampScalar25519Expr
    rw [Expr.eval, Expr.eval]
    change (Expr.ite _ _ _).eval ρ' = e.eval ρ
    rw [Expr.eval, hCond]
    rfl

private theorem eval_shiftPu32UpExpr (e : Expr (e2eAdapterOps ℓ decT encT) Γ PU32) (ρ : Env Γ) :
    (shiftPu32UpExpr e).eval ρ = e.eval ρ + 1 := by
  unfold shiftPu32UpExpr
  rw [eval_adapterPureOp, eval_adapterPureOp]
  dsimp only [Expr.eval, E2EPureOp.eval]
  rw [eval_adapterPureOp, eval_adapterPureOp]
  rfl

private theorem eval_shiftPu32DownExpr (e : Expr (e2eAdapterOps ℓ decT encT) Γ PU32) (ρ : Env Γ) :
    (shiftPu32DownExpr e).eval ρ = e.eval ρ - 1 := by
  unfold shiftPu32DownExpr
  rw [eval_adapterPureOp, eval_adapterPureOp]
  dsimp only [Expr.eval, E2EPureOp.eval]
  rw [eval_adapterPureOp, eval_adapterPureOp]
  rfl

private theorem eval_shiftBundleUpExpr (e : Expr (e2eAdapterOps ℓ decT encT) Γ bundleT) (ρ : Env Γ) :
    (shiftBundleUpExpr e).eval ρ =
      bundleV (ℓ := ℓ) (shiftBundleUp (bundleOfV (ℓ := ℓ) (e.eval ρ))) := by
  unfold shiftBundleUpExpr
  rcases he : e.eval ρ with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩ <;>
    simp only [Expr.eval, he, Expr.v0, env_get_zero, eval_shiftPu32UpExpr, bundleOfV,
      shiftBundleUp, bundleV, Option.map]

private theorem eval_shiftBundleDownExpr
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ bundleT) (ρ : Env Γ) :
    (shiftBundleDownExpr e).eval ρ =
      bundleV (ℓ := ℓ) (shiftBundleDown (bundleOfV (ℓ := ℓ) (e.eval ρ))) := by
  unfold shiftBundleDownExpr
  rcases he : e.eval ρ with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩ <;>
    simp only [Expr.eval, he, Expr.v0, env_get_zero, eval_shiftPu32DownExpr, bundleOfV,
      shiftBundleDown, bundleV, Option.map]

private theorem eval_shiftHdrUpExpr (e : Expr (e2eAdapterOps ℓ decT encT) Γ hdrT) (ρ : Env Γ) :
    (shiftHdrUpExpr e).eval ρ = hdrV (ℓ := ℓ) (shiftHdrUp (hdrOfV (ℓ := ℓ) (e.eval ρ))) := by
  unfold shiftHdrUpExpr
  rcases he : e.eval ρ with ⟨_, _, _, _ | _, _, _⟩ <;>
    simp only [Expr.eval, he, Expr.v0, env_get_zero, eval_shiftPu32UpExpr, hdrOfV,
      shiftHdrUp, hdrV, Option.map]

private theorem eval_shiftHdrDownExpr (e : Expr (e2eAdapterOps ℓ decT encT) Γ hdrT) (ρ : Env Γ) :
    (shiftHdrDownExpr e).eval ρ = hdrV (ℓ := ℓ) (shiftHdrDown (hdrOfV (ℓ := ℓ) (e.eval ρ))) := by
  unfold shiftHdrDownExpr
  rcases he : e.eval ρ with ⟨_, _, _, _ | _, _, _⟩ <;>
    simp only [Expr.eval, he, Expr.v0, env_get_zero, eval_shiftPu32DownExpr, hdrOfV,
      shiftHdrDown, hdrV, Option.map]

private theorem eval_translateKeyIndQDownExpr
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ (keyIndQT S)) (ρ : Env Γ) (kq : KeyIndQuery S)
    (he : e.eval ρ = keyIndQenc (ℓ := ℓ) kq) :
    (translateKeyIndQDownExpr e).eval ρ = keyIndQenc (ℓ := ℓ) (translateKeyIndQDown kq) := by
  unfold translateKeyIndQDownExpr
  cases kq <;> simp only [he, keyIndQenc, translateKeyIndQDown, Expr.eval, Expr.v0, env_get_zero,
    eval_shiftBundleDownExpr, eval_shiftHdrDownExpr, bundleOfV_bundleV, hdrOfV_hdrV]

private theorem eval_translateKeyIndRUpExpr
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ keyIndRT) (ρ : Env Γ) (kr : KeyIndResponse)
    (he : e.eval ρ = keyIndRenc (ℓ := ℓ) kr) :
    (translateKeyIndRUpExpr e).eval ρ = keyIndRenc (ℓ := ℓ) (translateKeyIndRUp kr) := by
  unfold translateKeyIndRUpExpr
  cases kr <;> simp only [he, keyIndRenc, translateKeyIndRUp, Expr.eval, Expr.v0, env_get_zero,
    eval_clampScalar25519Expr_any, eval_shiftBundleUpExpr, eval_shiftHdrUpExpr,
    bundleOfV_bundleV, hdrOfV_hdrV]

private theorem eval_sidInitPrinExpr
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ (sidT S)) (ρ : Env Γ) (sid : SessionId S)
    (he : e.eval ρ = sidV (ℓ := ℓ) sid) :
    (sidInitPrinExpr e).eval ρ = bhDrvSessionInitPrin? sid := by
  unfold sidInitPrinExpr
  cases sid <;> simp [he, sidV, bhDrvSessionInitPrin?, Expr.eval, Expr.v0]

private theorem eval_isUninitGenOpkExpr_v0 (b : QueryBudget)
    (drv : Expr (e2eAdapterOps ℓ decT encT) (keyIndQT S :: Γ) (drvMirrorKeygenTy S ℓ))
    (kq : KeyIndQuery S) (ρ : Env Γ)
    (hLen : (drv.eval (.cons (keyIndQenc (ℓ := ℓ) kq) ρ)).1.length ≤ M_id_on S b) :
    (isUninitGenOpkExpr S b drv .v0).eval (.cons (keyIndQenc (ℓ := ℓ) kq) ρ) =
      match kq with
      | .genOPK u _ _ =>
          !(drv.eval (.cons (keyIndQenc (ℓ := ℓ) kq) ρ)).1.any (fun (u', _, _) => u' == u)
      | _ => false := by
  unfold isUninitGenOpkExpr
  cases kq with
  | genOPK u j o =>
    dsimp only [keyIndQenc] at hLen
    simp only [keyIndQenc, Expr.rename, Expr.eval, Expr.v0, Expr.v1, Expr.v4,
      env_get_zero, env_get_succ]
    rw [List.take_of_length_le hLen]
    congr 1
  | _ => rfl

private theorem eval_stepBaseMirrorKeygenNonInitExpr (b : QueryBudget)
    (drv : Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorKeygenTy S ℓ))
    (kqE : Expr (e2eAdapterOps ℓ decT encT) Γ (keyIndQT S))
    (krE : Expr (e2eAdapterOps ℓ decT encT) Γ keyIndRT)
    (ρ : Env Γ) (w : WkgState S) (origTbl : ℕ → Option (BitVec 32 × (hdrT (ℓ := ℓ)).denote))
    (kq : KeyIndQuery S) (kr : KeyIndResponse)
    (hdrv : drv.eval ρ =
      (w.prins, (w.bundles, (w.opks, (w.sends.map (sendEntryToV (ℓ := ℓ)), origTbl)))))
    (hkq : kqE.eval ρ = keyIndQenc (ℓ := ℓ) kq)
    (hkr : krE.eval ρ = keyIndRenc (ℓ := ℓ) kr)
    (hBnd : (stepWkgMirrorNonInit w kq kr).bundles.length ≤ M_spk_on S b ∧
      (stepWkgMirrorNonInit w kq kr).opks.length ≤ M_opk_on S b ∧
      (stepWkgMirrorNonInit w kq kr).sends.length ≤ M_send_on S b) :
    (stepBaseMirrorKeygenNonInitExpr S b drv kqE krE).eval ρ =
      let w' := stepWkgMirrorNonInit w kq kr
      (w'.prins, (w'.bundles, (w'.opks, (w'.sends.map (sendEntryToV (ℓ := ℓ)), origTbl)))) := by
  unfold stepBaseMirrorKeygenNonInitExpr
  simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
    env_get_zero, env_get_succ]
  rw [hdrv, hkq, hkr]
  cases kq with
  | genSPK u j =>
    cases kr with
    | bundleResp bnd =>
      simp only [keyIndQenc, keyIndRenc, bundleV, stepWkgMirrorNonInit] at hBnd ⊢
      rw [List.take_of_length_le hBnd.1]
    | _ => rfl
  | genOPK u j o =>
    cases kr with
    | pkResp pk =>
      simp only [keyIndQenc, keyIndRenc, stepWkgMirrorNonInit] at hBnd ⊢
      rw [List.take_of_length_le hBnd.2.1]
    | _ => rfl
  | initiateOPK u i bnd | initiateNoOPK u i bnd =>
    cases kr with
    | hdrResp hdr =>
      simp only [keyIndQenc, keyIndRenc, stepWkgMirrorNonInit, sendEntryToV, List.map_cons] at hBnd ⊢
      rw [List.take_of_length_le (by simpa [List.length_cons, List.length_map] using hBnd.2.2)]
      rfl
    | _ => rfl
  | _ => rfl

private def wkgMetaToR {ℓ : ℕ} (im : WkgInstMeta) : (adapterInstMetaT (ℓ := ℓ)).denote :=
  ((im.randRegIdA, (im.randRegIdB, (im.bobRemoteRegId, hdrV (ℓ := ℓ) im.hdr1))), im.bobAcc)

private def wkgMetaToOrig {ℓ : ℕ} (im : WkgInstMeta) : BitVec 32 × (hdrT (ℓ := ℓ)).denote :=
  (im.origRegIdA, hdrV (ℓ := ℓ) im.hdr0)

private theorem list_find?_map_eq {α β : Type} (f : α → β) (p : β → Bool) :
    ∀ l : List α, (l.map f).find? p = (l.find? (fun x => p (f x))).map f
  | [] => rfl
  | a :: as => by
    simp only [List.map_cons, List.find?_cons]
    cases p (f a)
    · exact list_find?_map_eq f p as
    · rfl

private theorem eval_guardPromoteKeygenExpr (b : QueryBudget)
    (drv : Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorKeygenTy S ℓ))
    (sidE : Expr (e2eAdapterOps ℓ decT encT) Γ (sidT S))
    (ρ : Env Γ) (w : WkgState S) (origTbl : ℕ → Option (BitVec 32 × (hdrT (ℓ := ℓ)).denote))
    (sid : SessionId S)
    (hdrv : drv.eval ρ =
      (w.prins, (w.bundles, (w.opks, (w.sends.map (sendEntryToV (ℓ := ℓ)), origTbl)))))
    (hsid : sidE.eval ρ = sidV (ℓ := ℓ) sid)
    (hBnd : w.prins.length ≤ M_id_on S b ∧ w.bundles.length ≤ M_spk_on S b ∧
      w.opks.length ≤ M_opk_on S b ∧ w.sends.length ≤ M_send_on S b) :
    (guardPromoteKeygenExpr S b drv sidE).eval ρ =
      (guardPromoteWkg w sid).map fun im =>
        (wkgMetaToR (ℓ := ℓ) im, wkgMetaToOrig (ℓ := ℓ) im) := by
  have hPair : (Expr.pair drv sidE).eval ρ =
      ((w.prins, (w.bundles, (w.opks, (w.sends.map (sendEntryToV (ℓ := ℓ)), origTbl)))),
        sidV (ℓ := ℓ) sid) := Prod.ext hdrv hsid
  unfold guardPromoteKeygenExpr guardPromoteWkg
  change (Expr.letE (Expr.pair drv sidE) _).eval ρ = _
  rw [Expr.eval, hPair]
  simp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.eval, env_get_zero, env_get_succ,
    bind, Option.bind]
  rw [List.take_of_length_le (by rw [List.length_map]; exact hBnd.2.2.2), list_find?_map_eq]
  have hFind : ∀ {α : Type} {l : List α} {p q : α → Bool}, (∀ x, p x = q x) → l.find? p = l.find? q :=
    fun h => congrArg (fun f => List.find? f _) (funext h)
  rw [hFind (q := fun x => x.1 == sid) fun ⟨s0, bnd0, hdr0⟩ => by
    rw [eval_sidEqExpr]; simp only [Expr.eval, env_get_zero, env_get_succ, sendEntryToV, sidOfV_sidV]]
  cases w.sends.find? (fun x => x.1 == sid) with
  | none => rfl
  | some sbh =>
    rcases sbh with ⟨s0, bnd0, hdr0⟩
    simp only [Option.map]
    rw [List.take_of_length_le hBnd.2.1]
    rw [hFind (q := fun x => x.2.1 == bnd0.spkB && x.2.2 == bnd0.pqspkB &&
        hdr0.spkId == UInt32.ofNat x.1.2.val && hdr0.pqspkId == UInt32.ofNat x.1.2.val)
      fun ⟨⟨u, j⟩, ⟨spkB, pqspkB⟩⟩ => by
        simp only [Expr.eval, env_get_zero, env_get_succ, sendEntryToV, bundleV, hdrV,
          eval_adapterPureOp, E2EPureOp.eval, Bool.and_assoc]]
    cases w.bundles.find? (fun x => x.2.1 == bnd0.spkB && x.2.2 == bnd0.pqspkB &&
        hdr0.spkId == UInt32.ofNat x.1.2.val && hdr0.pqspkId == UInt32.ofNat x.1.2.val) with
    | none => rfl
    | some ujB =>
      rcases ujB with ⟨⟨u_resp, j_resp⟩, ⟨spkB0, pqspkB0⟩⟩
      dsimp only
      rw [List.take_of_length_le hBnd.1]
      rw [hFind (q := fun x => x.1 == u_resp && x.2.1 == bnd0.ikB) fun ⟨u', pk', r'⟩ => by
        simp only [Expr.eval, env_get_zero, env_get_succ, sendEntryToV, bundleV,
          eval_adapterPureOp, E2EPureOp.eval]]
      cases w.prins.find? (fun x => x.1 == u_resp && x.2.1 == bnd0.ikB) with
      | none => rfl
      | some prinEntry =>
        rcases prinEntry with ⟨uP, pkP, randRegIdB⟩
        dsimp only
        have hOpkScr : (sendEntryToV (ℓ := ℓ) (s0, bnd0, hdr0)).2.1.2.2.2.2.1 = bnd0.opkB? := rfl
        rw [hOpkScr]
        have hCond : ∀ (b1 b2 : Bool)
            (x : (adapterInstMetaT (ℓ := ℓ)).denote × BitVec 32 × (hdrT (ℓ := ℓ)).denote)
            (im : WkgInstMeta), b1 = b2 →
            x = (wkgMetaToR (ℓ := ℓ) im, wkgMetaToOrig (ℓ := ℓ) im) →
            (if b1 = true then some x else none) =
              Option.map (fun im => (wkgMetaToR (ℓ := ℓ) im, wkgMetaToOrig (ℓ := ℓ) im))
                (if (!b2) = true then none else some im) := by
          rintro (_ | _) (_ | _) _ _ hb hx <;> simp_all [Option.map]
        refine hCond _ _ _ _ ?_ ?_
        · cases bnd0.opkB? with
          | none => rfl
          | some op =>
            rcases op with ⟨opkId, opkPk⟩
            dsimp only
            rw [List.take_of_length_le hBnd.2.2.1]
            congr 1
            funext ⟨⟨u', j', o⟩, pk⟩
            simp only [Expr.eval, env_get_zero, env_get_succ, eval_adapterPureOp, E2EPureOp.eval,
              Bool.and_assoc]
            by_cases h : o.val = opkId.toNat <;> simp [h]
        · dsimp only [Expr.eval, wkgMetaToR, wkgMetaToOrig]
          rw [eval_initRegIdExpr, eval_shiftHdrUpExpr]
          simp only [Expr.eval, env_get_zero, env_get_succ, sendEntryToV, sidOfV_sidV, hdrOfV_hdrV]
          rw [eval_sidInitPrinExpr _ _ sid rfl]
          cases bhDrvSessionInitPrin? sid with
          | none => simp only [Option.getD]
          | some uA =>
            dsimp only
            rw [hFind (q := fun x => x.1 == uA) fun ⟨u', pk', r'⟩ => by
              simp only [eval_adapterPureOp, E2EPureOp.eval, Expr.eval, env_get_zero, env_get_succ]]
            cases w.prins.find? (fun x => x.1 == uA) with
            | none =>
              simp only [Option.getD]
              cases sid <;> rfl
            | some _ => simp only [Option.getD]

/-! ### Canonical tag-3 `PreKeySignalMessage` roundtrip and prefix uniqueness -/

private theorem bhReadProstVarint_prostVarint (n : ℕ) (rest : List (BitVec 8)) :
    bhReadProstVarint (CryptoGames.LibsignalSessionApi.Prost.varint n ++ rest) = some (n, rest) := by
  induction n using Nat.strongRecOn generalizing rest with
  | ind n ih =>
    rw [CryptoGames.LibsignalSessionApi.Prost.varint.eq_1]
    split_ifs with hlt
    · simp [bhReadProstVarint, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 256), hlt]
    · have h8 : (BitVec.ofNat 8 (n % 128 + 128)).toNat = n % 128 + 128 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [List.cons_append, bhReadProstVarint, h8,
        show ¬ (n % 128 + 128 < 128) by omega, ↓reduceIte,
        ih (n / 128) (Nat.div_lt_self (by omega) (by omega)) rest, Option.map_some]
      congr 1
      congr 1
      omega

private theorem prost_key_lt128 (tag wt : ℕ) (h : 8 * tag + wt < 128) :
    CryptoGames.LibsignalSessionApi.Prost.key tag wt = [BitVec.ofNat 8 (8 * tag + wt)] := by
  unfold CryptoGames.LibsignalSessionApi.Prost.key
  rw [CryptoGames.LibsignalSessionApi.Prost.varint.eq_1]
  simp [h]

private theorem bhDecodePreKeyMsgERaw_wirePrekey_append (m : PreKeyMessageFields) (suf : Bytes) :
    bhDecodePreKeyMsgERaw ((wirePrekey :: m.bytes) ++ suf) = some m := by
  rcases m with ⟨regId, opkId, spkId, kpkId, ⟨kyberCtL, hct⟩, ⟨baseKeyL, hbk⟩, ⟨idPubL, hid⟩, inner⟩
  have hv33 : CryptoGames.LibsignalSessionApi.Prost.varint 33 = [0x21#8] := by
    rw [CryptoGames.LibsignalSessionApi.Prost.varint.eq_1]
    simp
  have hv1569 : CryptoGames.LibsignalSessionApi.Prost.varint 1569 = [0xa1#8, 0x0c#8] := by
    rw [CryptoGames.LibsignalSessionApi.Prost.varint.eq_1]
    simp only [show ¬ (1569 < 128) by omega, ↓reduceDIte]
    rw [CryptoGames.LibsignalSessionApi.Prost.varint.eq_1]
    simp only [show 1569 / 128 < 128 by omega, ↓reduceDIte]
  have hdjb : ∀ (t : ℕ) (ht : 8 * t + 2 < 128) (l : Bytes) (hl : l.length = 32),
      CryptoGames.LibsignalSessionApi.Prost.bytesField t
        (some (CryptoVerification.E2E.djbKey ⟨l, hl⟩)) =
      [BitVec.ofNat 8 (8 * t + 2), 0x21#8, 0x05#8] ++ l := fun t ht l hl => by
    unfold CryptoGames.LibsignalSessionApi.Prost.bytesField CryptoVerification.E2E.djbKey
    simp only [List.Vector.toList_mk, List.length_cons, hl, show 32 + 1 = 33 from rfl,
      prost_key_lt128 t 2 ht, hv33, List.cons_append, List.nil_append]
  have hf4 : CryptoGames.LibsignalSessionApi.Prost.bytesField 4 (some inner) =
      [0x22#8] ++ CryptoGames.LibsignalSessionApi.Prost.varint inner.length ++ inner := by
    unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
    rw [prost_key_lt128 4 2 (by omega)]
  have hfu : ∀ (t : ℕ) (ht : 8 * t < 128) (v : BitVec 32),
      CryptoGames.LibsignalSessionApi.Prost.uint32Field t (some v) =
      [BitVec.ofNat 8 (8 * t)] ++ CryptoGames.LibsignalSessionApi.Prost.varint v.toNat := fun t ht v => by
    unfold CryptoGames.LibsignalSessionApi.Prost.uint32Field
    rw [prost_key_lt128 t 0 ht]
    rfl
  have hf8 : CryptoGames.LibsignalSessionApi.Prost.bytesField 8
      (some (CryptoVerification.E2E.kyberKey ⟨kyberCtL, hct⟩)) =
      [0x42#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kyberCtL := by
    unfold CryptoGames.LibsignalSessionApi.Prost.bytesField CryptoVerification.E2E.kyberKey
    simp only [List.Vector.toList_mk, List.length_cons, hct, show 1568 + 1 = 1569 from rfl,
      show CryptoGames.LibsignalSessionApi.Prost.key 8 2 = [0x42#8] by rw [prost_key_lt128 8 2 (by omega)],
      hv1569, List.cons_append, List.nil_append]
  let tail8 : Bytes := 0x42#8 :: 0xa1#8 :: 0x0c#8 :: 0x08#8 :: (kyberCtL ++ suf)
  let tail7 : Bytes := 0x38#8 :: (CryptoGames.LibsignalSessionApi.Prost.varint kpkId.toNat ++ tail8)
  let tail6 : Bytes := 0x30#8 :: (CryptoGames.LibsignalSessionApi.Prost.varint spkId.toNat ++ tail7)
  let tail5 : Bytes := 0x28#8 :: (CryptoGames.LibsignalSessionApi.Prost.varint regId.toNat ++ tail6)
  let tail4 : Bytes := 0x22#8 :: (CryptoGames.LibsignalSessionApi.Prost.varint inner.length ++ (inner ++ tail5))
  let tail3 : Bytes := 0x1a#8 :: 0x21#8 :: 0x05#8 :: (idPubL ++ tail4)
  let tail2 : Bytes := 0x12#8 :: 0x21#8 :: 0x05#8 :: (baseKeyL ++ tail3)
  have hbytes :
      (wirePrekey :: (PreKeyMessageFields.mk regId opkId spkId kpkId
        ⟨kyberCtL, hct⟩ ⟨baseKeyL, hbk⟩ ⟨idPubL, hid⟩ inner).bytes) ++ suf =
      wirePrekey :: CryptoGames.LibsignalSession.versionByte CryptoGames.LibsignalSession.currentVersion ::
        (CryptoGames.LibsignalSessionApi.Prost.uint32Field 1 opkId ++ tail2) := by
    unfold PreKeyMessageFields.bytes CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage.encode
    rw [hdjb 2 (by omega) baseKeyL hbk, hdjb 3 (by omega) idPubL hid, hf4,
      hfu 5 (by omega) regId, hfu 6 (by omega) spkId, hfu 7 (by omega) kpkId, hf8]
    simp [tail2, tail3, tail4, tail5, tail6, tail7, tail8, List.append_assoc]
  have hopk : bhParseOptPreKeyId (CryptoGames.LibsignalSessionApi.Prost.uint32Field 1 opkId ++ tail2) =
      some (opkId.map (fun v => UInt32.ofNat v.toNat), tail2) := by
    cases opkId with
    | none =>
      simp [CryptoGames.LibsignalSessionApi.Prost.uint32Field, tail2, bhParseOptPreKeyId,
        show (0x12#8 == 0x08#8) = false by decide]
    | some v =>
      rw [hfu 1 (by omega) v]
      simp [bhParseOptPreKeyId, bhReadProstVarint_prostVarint]
  rw [hbytes]
  unfold bhDecodePreKeyMsgERaw
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hopk, Option.bind]
  have hbk_take : (baseKeyL ++ tail3).take 32 = baseKeyL := by
    rw [← hbk]
    exact List.take_left
  have hbk_drop : (baseKeyL ++ tail3).drop 32 = tail3 := by
    rw [← hbk]
    exact List.drop_left
  have hid_take : (idPubL ++ tail4).take 32 = idPubL := by
    rw [← hid]
    exact List.take_left
  have hid_drop : (idPubL ++ tail4).drop 32 = tail4 := by
    rw [← hid]
    exact List.drop_left
  have hct_take : (kyberCtL ++ suf).take 1568 = kyberCtL := by
    rw [← hct]
    exact List.take_left
  cases opkId <;>
    simp [tail2, tail3, tail4, tail5, tail6, tail7, tail8,
      bhParseDjbKeyField, bhParseInnerMsgFieldWithRest, bhReadProstVarint_prostVarint,
      bhParseUint32Field, bhParseKyberCtField, hbk_take, hbk_drop, hid_take, hid_drop,
      hct_take, hbk, hid, hct]

private theorem bhDecodePreKeyMsgE_wirePrekey (m : PreKeyMessageFields) :
    bhDecodePreKeyMsgE (wirePrekey :: m.bytes) = some m := by
  unfold bhDecodePreKeyMsgE
  have h := bhDecodePreKeyMsgERaw_wirePrekey_append m []
  rw [List.append_nil] at h
  rw [h]
  simp

private theorem bhDecodePreKeyMsgE_eq_bytes {c : Bytes} {m : PreKeyMessageFields}
    (h : bhDecodePreKeyMsgE c = some m) : c = wirePrekey :: m.bytes := by
  unfold bhDecodePreKeyMsgE at h
  cases hraw : bhDecodePreKeyMsgERaw c with
  | none =>
    rw [hraw] at h
    cases h
  | some m' =>
    rw [hraw] at h
    dsimp only at h
    split at h
    · next heq =>
        injection h with hm
        subst hm
        exact beq_iff_eq.mp heq
    · cases h

private theorem bhDecodePreKeyMsgE_take_eq {m m' : PreKeyMessageFields} {n : ℕ}
    (h : bhDecodePreKeyMsgE ((wirePrekey :: m.bytes).take n) = some m') : m' = m := by
  have happ : (wirePrekey :: m'.bytes) ++ (wirePrekey :: m.bytes).drop n = wirePrekey :: m.bytes := by
    rw [← bhDecodePreKeyMsgE_eq_bytes h, List.take_append_drop]
  have h1 := bhDecodePreKeyMsgERaw_wirePrekey_append m' ((wirePrekey :: m.bytes).drop n)
  rw [happ] at h1
  have h2 := bhDecodePreKeyMsgERaw_wirePrekey_append m []
  rw [List.append_nil] at h2
  exact Option.some.inj (h1.symm.trans h2)

private theorem bhDecodePreKeyMsgE_wireWhisper_cons (r : Bytes) :
    bhDecodePreKeyMsgE (wireWhisper :: r) = none := by
  unfold bhDecodePreKeyMsgE bhDecodePreKeyMsgERaw
  rcases r with _ | ⟨v, proto⟩
  · rfl
  · simp [show (wireWhisper == wirePrekey) = false by decide]

private theorem bhDecodePreKeyMsgE_nil : bhDecodePreKeyMsgE [] = none := rfl

private theorem e2ePartneredInnerBytes_eq_bh (bobAcc : Bool) (regIdA : BitVec 32)
    (hdr : HandshakeHdr) (c : Bytes) :
    e2ePartneredInnerBytes bobAcc regIdA hdr c = bhPartneredInnerBytes bobAcc regIdA hdr c := by
  rw [e2ePartneredInnerBytes_lossless]
  unfold bhPartneredInnerBytes
  cases bobAcc <;>
    (simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      e2eDecodePreKeyMsg_eq, e2eExpectedPreKeyMsg_eq, e2eHdrOfPreKeyMsg_eq]; rfl)

private theorem preKeyMsg_inner_len_lt {c : Bytes} {m : PreKeyMessageFields}
    (h : bhDecodePreKeyMsgE c = some m) : m.inner.length < c.length := by
  rw [bhDecodePreKeyMsgE_eq_bytes h]
  simp only [PreKeyMessageFields.bytes,
    CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage.encode,
    CryptoGames.LibsignalSessionApi.Prost.bytesField, List.length_cons, List.length_append]
  omega

private theorem vecU8_u8Vec_eq {n : ℕ} (bs : SignalPqxdh.Bytes) (hl : bs.length = n) :
    CryptoVerification.E2E.vecU8 (CryptoVerification.E2E.u8Vec n bs) = bs := by
  unfold CryptoVerification.E2E.vecU8 CryptoVerification.E2E.u8Vec CryptoVerification.E2E.fitVec
    CryptoVerification.E2E.toU8 CryptoVerification.E2E.ofU8
  have hof : (bs.map UInt8.toBitVec).length = n := by simp [hl]
  have htake : (bs.map UInt8.toBitVec ++ List.replicate n 0#8).take n = bs.map UInt8.toBitVec := by
    rw [List.take_append_of_le_length (Nat.le_of_eq hof.symm),
      List.take_of_length_le (Nat.le_of_eq hof)]
  simp only [List.Vector.toList_mk, htake, List.map_map]
  rw [show (UInt8.ofBitVec ∘ UInt8.toBitVec) = id from funext UInt8.ofBitVec_toBitVec, List.map_id]

private theorem bhHdrOfPreKeyMsg_expected_of_match (regId : BitVec 32)
    (hdr0 : HandshakeHdr) (m : PreKeyMessageFields) (inner : Bytes)
    (hMatch : bhHdrOfPreKeyMsg m = shiftHdrUp hdr0) :
    bhHdrOfPreKeyMsg (bhExpectedPreKeyMsg regId hdr0 inner) = hdr0 := by
  have hik : hdr0.ikAPk.length = 32 := by
    have h1 := congrArg HandshakeHdr.ikAPk hMatch.symm
    dsimp only [shiftHdrUp, bhHdrOfPreKeyMsg] at h1
    rw [h1]
    simp [CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8]
  have hek : hdr0.ekAPk.length = 32 := by
    have h1 := congrArg HandshakeHdr.ekAPk hMatch.symm
    dsimp only [shiftHdrUp, bhHdrOfPreKeyMsg] at h1
    rw [h1]
    simp [CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8]
  have hct : hdr0.kemCt.length = 1568 := by
    have h1 := congrArg HandshakeHdr.kemCt hMatch.symm
    dsimp only [shiftHdrUp, bhHdrOfPreKeyMsg] at h1
    rw [h1]
    simp [CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8]
  have hu : ∀ x : UInt32, CryptoVerification.E2E.u32 (BitVec.ofNat 32 x.toNat) = x := fun x => by
    cases x with | ofBitVec bv =>
    unfold CryptoVerification.E2E.u32
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp
  rcases hdr0 with ⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩
  unfold bhHdrOfPreKeyMsg bhExpectedPreKeyMsg
  dsimp only [SignalPqxdh.kyberCtLen] at hik hek hct ⊢
  rw [vecU8_u8Vec_eq ikAPk hik, vecU8_u8Vec_eq ekAPk hek,
    vecU8_u8Vec_eq (n := 1568) kemCt hct, hu, hu]
  congr 1
  cases opkId? with
  | none => rfl
  | some id =>
    dsimp only [Option.map]
    rw [hu]

end PureEvalAndPreKey

/-! ## 3. Driver invariants and `bhE2EStepLocalSmCoinLogged` step lemmas -/

section DriverInvariants

private def initSidToSum? {S : Setup} : SessionId S →
    Option ((Fin S.N_id × Fin S.N_send_opk) ⊕ (Fin S.N_id × Fin S.N_send_no_opk))
  | .sendOPK u i => some (.inl (u, i))
  | .sendNoOPK u i => some (.inr (u, i))
  | _ => none

private theorem initSidToSum?_inj {S : Setup} {s₁ s₂ : SessionId S}
    {x : (Fin S.N_id × Fin S.N_send_opk) ⊕ (Fin S.N_id × Fin S.N_send_no_opk)}
    (h₁ : initSidToSum? s₁ = some x) (h₂ : initSidToSum? s₂ = some x) : s₁ = s₂ := by
  cases s₁ <;> cases s₂ <;> simp [initSidToSum?] at h₁ h₂
  · rcases h₁ with rfl
    rcases h₂ with ⟨rfl, rfl⟩
    rfl
  · rcases h₁ with rfl
    cases h₂
  · rcases h₁ with rfl
    cases h₂
  · rcases h₁ with rfl
    rcases h₂ with ⟨rfl, rfl⟩
    rfl

private structure MirrorKiInv {S : Setup} (d : ModelDriverBase S) (st : KeyIndState S) : Prop where
  prins_nodup : (d.prins.map Prod.fst).Nodup
  prins_sub : ∀ u ∈ d.prins.map Prod.fst, u.val ∈ st.principals.map Prod.fst
  bundles_nodup : (d.bundles.map Prod.fst).Nodup
  bundles_sub : ∀ x ∈ d.bundles.map Prod.fst, (x.1.val, x.2.val) ∈ st.spkBundles.map Prod.fst
  opks_nodup : (d.opks.map Prod.fst).Nodup
  opks_sub : ∀ x ∈ d.opks.map Prod.fst,
    (x.1.val, x.2.1.val, x.2.2.val) ∈ st.opkEntries.map Prod.fst
  sends_nodup : (d.sends.filterMap (fun x => initSidToSum? x.1)).Nodup
  sends_sub : ∀ x ∈ d.sends,
    (initSidToSum? x.1).isSome = true ∧
      x.1 ∈ st.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid

private theorem mirrorKiInv_empty {S : Setup} (st : KeyIndState S) :
    MirrorKiInv ({} : ModelDriverBase S) st :=
  ⟨List.nodup_nil, (fun _ h => nomatch h), List.nodup_nil, (fun _ h => nomatch h),
    List.nodup_nil, (fun _ h => nomatch h), List.nodup_nil, (fun _ h => nomatch h)⟩

private theorem mirrorKiInv_mono {S : Setup} {d : ModelDriverBase S}
    {st st' : KeyIndState S} (h : MirrorKiInv d st)
    (hm : st.principals.map Prod.fst ⊆ st'.principals.map Prod.fst ∧
      st.spkBundles.map Prod.fst ⊆ st'.spkBundles.map Prod.fst ∧
      st.opkEntries.map Prod.fst ⊆ st'.opkEntries.map Prod.fst ∧
      st.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid ⊆
        st'.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid) :
    MirrorKiInv d st' :=
  ⟨h.prins_nodup, fun u hu => hm.1 (h.prins_sub u hu),
    h.bundles_nodup, fun x hx => hm.2.1 (h.bundles_sub x hx),
    h.opks_nodup, fun x hx => hm.2.2.1 (h.opks_sub x hx),
    h.sends_nodup, fun x hx => ⟨(h.sends_sub x hx).1, hm.2.2.2 (h.sends_sub x hx).2⟩⟩

private theorem mirrorKiInv_bhBaseMirror {S : Setup}
    {ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp)}
    (hKi : KiFreshKeys S ki) {d : ModelDriverBase S} {st st' : KeyIndState S}
    (hInv : MirrorKiInv d st) (kq : KeyIndQuery S) (kr : KeyIndResponse)
    (hStep : (kr, st') ∈ support ((ki kq).run st)) :
    MirrorKiInv (bhBaseMirror d kq kr) st' := by
  have hMono := mirrorKiInv_mono hInv (hKi.mono kq st kr st' hStep)
  rcases kq with u | u | ⟨u, j⟩ | ⟨u, j, o⟩ | ⟨u, i, bnd⟩ | ⟨u, i, bnd⟩ |
      ⟨k, j, o, hdr⟩ | ⟨k, j, l, hdr⟩ | sid | secrets | _ | sid | sk | ⟨u, j⟩
  · cases kr with
    | initPrinResp ikPk sPk =>
      obtain ⟨hNot, hIn⟩ := hKi.initPrin_fresh u st ikPk sPk st' hStep
      exact { hMono with
        prins_nodup := List.nodup_cons.mpr ⟨fun hu => hNot (hInv.prins_sub u hu), hInv.prins_nodup⟩
        prins_sub := fun u' hu' => by rcases List.mem_cons.mp hu' with rfl | hm <;> [exact hIn; exact hMono.prins_sub u' hm] }
    | _ => exact hMono
  · exact hMono
  · cases kr with
    | bundleResp bnd =>
      obtain ⟨hNot, hIn⟩ := hKi.genSPK_fresh u j st bnd st' hStep
      exact { hMono with
        bundles_nodup := List.nodup_cons.mpr ⟨fun hx => hNot (hInv.bundles_sub (u, j) hx), hInv.bundles_nodup⟩
        bundles_sub := fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hIn; exact hMono.bundles_sub x hm] }
    | _ => exact hMono
  · cases kr with
    | pkResp pk =>
      obtain ⟨hNot, hIn⟩ := hKi.genOPK_fresh u j o st pk st' hStep
      exact { hMono with
        opks_nodup := List.nodup_cons.mpr ⟨fun hx => hNot (hInv.opks_sub (u, j, o) hx), hInv.opks_nodup⟩
        opks_sub := fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hIn; exact hMono.opks_sub x hm] }
    | _ => exact hMono
  · cases kr with
    | hdrResp hdr =>
      obtain ⟨hNot, hIn⟩ := hKi.initiateOPK_fresh u i bnd st hdr st' hStep
      refine { hMono with sends_nodup := ?_, sends_sub := ?_ }
      · dsimp only [bhBaseMirror, List.filterMap_cons, initSidToSum?]
        refine List.nodup_cons.mpr ⟨fun hm => ?_, hInv.sends_nodup⟩
        rcases List.mem_filterMap.mp hm with ⟨x, hx, hsum⟩
        exact hNot (initSidToSum?_inj hsum (rfl : initSidToSum? (.sendOPK u i) = some (.inl (u, i))) ▸
          (hInv.sends_sub x hx).2)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hm <;> [exact ⟨rfl, hIn⟩; exact hMono.sends_sub x hm]
    | _ => exact hMono
  · cases kr with
    | hdrResp hdr =>
      obtain ⟨hNot, hIn⟩ := hKi.initiateNoOPK_fresh u i bnd st hdr st' hStep
      refine { hMono with sends_nodup := ?_, sends_sub := ?_ }
      · dsimp only [bhBaseMirror, List.filterMap_cons, initSidToSum?]
        refine List.nodup_cons.mpr ⟨fun hm => ?_, hInv.sends_nodup⟩
        rcases List.mem_filterMap.mp hm with ⟨x, hx, hsum⟩
        exact hNot (initSidToSum?_inj hsum (rfl : initSidToSum? (.sendNoOPK u i) = some (.inr (u, i))) ▸
          (hInv.sends_sub x hx).2)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hm <;> [exact ⟨rfl, hIn⟩; exact hMono.sends_sub x hm]
    | _ => exact hMono
  all_goals exact hMono

private theorem nodup_length_le_card {α : Type} [DecidableEq α] [Fintype α]
    {l : List α} (h : l.Nodup) : l.length ≤ Fintype.card α := by
  rw [← List.toFinset_card_of_nodup h]
  exact Finset.card_le_univ l.toFinset

private theorem length_filterMap_of_all_isSome {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, (f x).isSome = true) → (l.filterMap f).length = l.length
  | [], _ => rfl
  | a :: as, hall => by
    have ha := hall a List.mem_cons_self
    cases hf : f a with
    | none =>
      rw [hf] at ha
      cases ha
    | some _ =>
      simp only [List.filterMap_cons, hf, List.length_cons]
      exact congrArg Nat.succ (length_filterMap_of_all_isSome f as fun x hx =>
        hall x (List.mem_cons_of_mem a hx))

private theorem mirrorKiInv_lengths_le {S : Setup} {d : ModelDriverBase S} {st : KeyIndState S}
    (h : MirrorKiInv d st) :
    d.prins.length ≤ S.N_id ∧ d.bundles.length ≤ S.N_spk_tot ∧
      d.opks.length ≤ S.N_opk_tot ∧ d.sends.length ≤ S.N_send_tot := by
  refine ⟨by simpa using nodup_length_le_card h.prins_nodup,
    by simpa [Setup.N_spk_tot] using nodup_length_le_card h.bundles_nodup,
    by simpa [Setup.N_opk_tot, Setup.N_spk_tot, Nat.mul_assoc] using nodup_length_le_card h.opks_nodup, ?_⟩
  have hlen := nodup_length_le_card h.sends_nodup
  rw [length_filterMap_of_all_isSome _ d.sends (fun x hx => (h.sends_sub x hx).1)] at hlen
  simpa [Setup.N_send_tot, Setup.N_send_opk_tot, Setup.N_send_no_opk_tot] using hlen

private theorem bhBaseMirror_lengths_le {S : Setup} (d0 : ModelDriverBase S)
    (kq : KeyIndQuery S) (kr : KeyIndResponse) :
    (bhBaseMirror d0 kq kr).prins.length ≤ d0.prins.length + 1 ∧
    (bhBaseMirror d0 kq kr).bundles.length ≤ d0.bundles.length + 1 ∧
    (bhBaseMirror d0 kq kr).opks.length ≤ d0.opks.length + 1 ∧
    (bhBaseMirror d0 kq kr).sends.length ≤ d0.sends.length + 1 := by
  rcases kq with _ | _ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | _ | _ | _ | _ | _ | ⟨_, _⟩ <;>
    cases kr <;> simp [bhBaseMirror]

/-! ### Wire-format and party-tag invariants on `BHE2EDrvState` -/

private theorem versionByte_ne_wireWhisper (v : BitVec 8) :
    CryptoGames.LibsignalSession.versionByte v ≠ wireWhisper := by
      revert v
      decide

private theorem versionByte_ne_wirePrekey (v : BitVec 8) :
    CryptoGames.LibsignalSession.versionByte v ≠ wirePrekey := by
      revert v
      decide

private theorem mut_exec_bind {σ α β : Type} (m : CryptoGames.LibsignalSession.Mut σ α)
    (f : α → CryptoGames.LibsignalSession.Mut σ β) (s : σ) :
    (m >>= f).exec s = match m.exec s with
      | (.error e, s') => (.error e, s') | (.ok a, s') => (f a).exec s' := by
  unfold CryptoGames.LibsignalSession.Mut.exec
  rw [ExceptT.run_bind, StateT.run_bind]
  cases m.run.run s with | mk res _ => cases res <;> rfl

private theorem mut_exec_pure {σ α : Type} (a : α) (s : σ) :
    (pure a : CryptoGames.LibsignalSession.Mut σ α).exec s = (.ok a, s) := rfl
private theorem mut_exec_get {σ : Type} (s : σ) :
    (get : CryptoGames.LibsignalSession.Mut σ σ).exec s = (.ok s, s) := rfl
private theorem mut_exec_set {σ : Type} (s' s : σ) :
    (set s' : CryptoGames.LibsignalSession.Mut σ Unit).exec s = (.ok (), s') := rfl
private theorem mut_exec_throw {σ α : Type} (e : CryptoGames.LibsignalSession.SignalProtocolError)
    (s : σ) : (throw e : CryptoGames.LibsignalSession.Mut σ α).exec s = (.error e, s) := rfl
private theorem mut_exec_liftE {σ α : Type}
    (r : Except CryptoGames.LibsignalSession.SignalProtocolError α) (s : σ) :
    (CryptoGames.LibsignalSession.liftE r : CryptoGames.LibsignalSession.Mut σ α).exec s = (r, s) := by
  cases r <;> rfl

private theorem fixedSpk_send_wire_props (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (ℓ : ℕ) (s : BitVec 256)
    (g : GhostState Bytes) (pt : Plain ℓ) (r : BitVec 512) :
    let res := (sessionSchemeFixedSpk
        (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s).send g pt r
    res.1.party = g.party ∧
    res.2.length ≤ 32 * (ℓ / 32) + 450 ∧
    (res.2 ≠ [] →
      (∀ rest, res.2 ≠ wireWhisper :: rest) ∧ (∀ rest, res.2 ≠ wirePrekey :: rest)) := by
  dsimp only [sessionSchemeFixedSpk, CryptoGames.LibsignalSession.Params.send,
    CryptoGames.LibsignalSession.SessionState.messageEncrypt]
  rcases hfrom : CryptoGames.LibsignalSession.OutgoingTripleRatchet.fromSessionState.exec g.session with
    ⟨_ | o0, taken⟩
  · exact ⟨rfl, by simp, fun h => absurd rfl h⟩
  · dsimp only
    let P0 := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
    rcases henc : (CryptoGames.LibsignalSession.OutgoingTripleRatchet.encrypt P0.C P0.codec P0.spqr
      pt.toList (g.session.encryptAddresses (P0.sendAddrs g.party)) r).exec o0 with ⟨_ | msg, o1⟩
    · exact ⟨rfl, by simp, fun h => absurd rfl h⟩
    · dsimp only
      unfold CryptoGames.LibsignalSession.OutgoingTripleRatchet.encrypt at henc
      rw [mut_exec_bind, mut_exec_get] at henc
      dsimp only at henc
      cases hpan : P0.spqr.sendPanics o0.pqrState r
      · simp only [hpan, Bool.false_eq_true, ↓reduceIte] at henc
        rcases hsp : P0.spqr.send o0.pqrState r with _ | ⟨newPq, pqKey, pqMsg⟩
        · rw [hsp, mut_exec_throw] at henc
          cases henc
        · rw [hsp] at henc
          dsimp only at henc
          rw [mut_exec_bind, mut_exec_liftE] at henc
          rcases hnext : o0.senderChainKey.nextChainKey P0.C.F with _ | ckNext
          · rw [hnext] at henc
            cases henc
          · rw [hnext] at henc
            dsimp only at henc
            rw [mut_exec_bind, mut_exec_set] at henc
            dsimp only at henc
            rw [mut_exec_pure] at henc
            injection henc with hok _
            injection hok with hmsg
            rw [← hmsg]
            have hct : (CryptoGames.LibsignalSession.aesCbcEncrypt C.E
                ((o0.senderChainKey.messageKeys C.F).generateKeys C.F pqKey).cipherKey
                ((o0.senderChainKey.messageKeys C.F).generateKeys C.F pqKey).iv
                pt.toList).length ≤ 32 * (ℓ / 32 + 2) := by rw [aesCbcEncrypt_length_eq]; omega
            have haddr : ∀ a ∈ g.session.encryptAddresses (P0.sendAddrs g.party), a.length ≤ 128 := by
              intro a ha
              unfold CryptoGames.LibsignalSession.SessionState.encryptAddresses at ha
              cases hp : g.session.pendingPreKey with
              | false => simp [hp] at ha
              | true =>
                simp only [hp, ↓reduceIte] at ha
                cases hgP : g.party <;> (rw [hgP] at ha; exact serializedPartyAddresses_length_le_128 _ _ _ a ha)
            refine ⟨rfl, signalMsgNew_serialized_length_le C.F o0.sessionVersion _ _
              o0.senderRatchetKey.publicKey o0.senderChainKey.index o0.previousCounter _
              o0.localIdentityKey o0.remoteIdentityKey pqMsg hct
              (spqrV1Send_pqMsg_length_le_96 C.F K o0.pqrState r hsp) haddr, fun _ =>
              ⟨fun rest hcons => versionByte_ne_wireWhisper o0.sessionVersion (List.cons.inj hcons).1,
               fun rest hcons => versionByte_ne_wirePrekey o0.sessionVersion (List.cons.inj hcons).1⟩⟩
      · simp only [hpan, ↓reduceIte] at henc
        rw [mut_exec_bind, mut_exec_throw] at henc
        cases henc

private theorem fixedSpk_receive_party {C : Crypto} {K : MlKem}
    {idA idB : IdentityKey} {ℓ : ℕ} {s : BitVec 256}
    {g g' : GhostState Bytes} {c : Bytes} {rc : BitVec 256} {t idx : ℕ} {m : Plain ℓ}
    (h : (sessionSchemeFixedSpk
        (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s).receive g c rc =
      some (g', t, idx, m)) : g'.party = g.party := by
  dsimp only [sessionSchemeFixedSpk, CryptoGames.LibsignalSession.Params.receive] at h
  cases htf : SignalMessage.tryFrom _ c with
  | error _ =>
    rw [htf] at h
    cases h
  | ok msg =>
    rw [htf] at h
    dsimp only at h
    rcases hdec : CryptoGames.LibsignalSession.SessionState.tryDecryptFromRecord _ _ _ msg .whisper
      rc g.session with ⟨_ | pt, s'⟩
    · rw [hdec] at h
      cases h
    · rw [hdec] at h
      dsimp only at h
      split at h <;> (injection h with h1; exact (congrArg (fun x => x.1.party) h1).symm)

private def SendWireOk (ℓ : ℕ) (ct : Bytes) : Prop :=
  ct.length ≤ 32 * (ℓ / 32) + 450 ∧
  (ct ≠ [] → (∀ rest, ct ≠ wireWhisper :: rest) ∧ (∀ rest, ct ≠ wirePrekey :: rest))

private def GameWirePartyInv {ℓ : ℕ} (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes) : Prop :=
  (∀ rec_ ∈ gs.trans, SendWireOk ℓ rec_.ct) ∧ (∀ p : Party, (gs.st p).party = p)

private def DrvWirePartyInv {S : Setup} {ℓ : ℕ} (σ : BHE2EDrvState S ℓ) : Prop :=
  ∀ d ∈ σ.insts, ∀ gs ∈ d.gs, GameWirePartyInv gs

private theorem drvWirePartyInv_mirror {S : Setup} {ℓ : ℕ} {σ : BHE2EDrvState S ℓ}
    (h : DrvWirePartyInv σ) (kq : KeyIndQuery S) (kr : KeyIndResponse) :
    DrvWirePartyInv (bhE2EMirror σ kq kr) := h

private theorem gameWirePartyInv_initState (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (ℓ : ℕ) (spkCoins : BitVec 256)
    (kS : CryptoVerification.E2E.SampledSessionKey) (b : Bool) :
    GameWirePartyInv (CryptoGames.SM.initState
      (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB)
        ℓ spkCoins).sendPart kS b) := by
  unfold GameWirePartyInv
  refine ⟨(fun _ hr => nomatch hr), fun p => ?_⟩
  cases p
  · dsimp only [CryptoGames.SM.initState, CryptoGames.SMSchemeR.sendPart, sessionSchemeFixedSpk,
      CryptoGames.LibsignalSession.Params.initA]
    split <;> rfl
  · rfl

private theorem drvWirePartyInv_compositionLocalStart {S : Setup} {ℓ : ℕ}
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (bMode? : Option Bool)
    {σ : BHE2EDrvState S ℓ} (h : DrvWirePartyInv σ) (sid : SessionId S)
    {out : Option ℕ × BHE2EDrvState S ℓ}
    (hout : out ∈ support (compositionLocalStart ki C K bMode? σ sid)) :
    DrvWirePartyInv out.2 := by
  unfold compositionLocalStart at hout
  split at hout
  · simp only [support_pure, Set.mem_singleton_iff] at hout
    subst hout
    exact h
  · simp only [mem_support_bind_iff] at hout
    rcases hout with ⟨⟨kr1, st1⟩, -, hout⟩
    cases kr1 with
    | drKeyResp dk =>
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
      rcases hout with ⟨⟨kr2, st2⟩, -, ac, -, rfl⟩
      unfold bhE2EFinishStartSpk
      split
      · split_ifs
        · intro d hd gs hgs
          rcases List.mem_append.mp hd with hd0 | hd1
          · exact h d hd0 gs hgs
          · simp only [List.mem_singleton] at hd1
            subst hd1
            rcases Option.mem_map.mp hgs with ⟨b, -, rfl⟩
            exact gameWirePartyInv_initState C K _ _ ℓ _ _ b
        · exact h
      · exact h
    | _ =>
      simp only [support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact h

private theorem epMgmt_preserves_wireParty {ℓ : ℕ}
    {gs gs₁ : GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (h : GameWirePartyInv gs) (Δ qep : ℕ) (p : Party) (bad : Bool)
    (hep : gs.epMgmt Δ qep p bad = some gs₁) : GameWirePartyInv gs₁ := by
  unfold CryptoGames.SM.GameState.epMgmt at hep
  split_ifs at hep <;> cases hep <;>
    dsimp only [GameWirePartyInv, CryptoGames.SM.GameState.leak] at * <;> exact h

private theorem gameWirePartyInv_record {ℓ : ℕ}
    {s1 : GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (hs1 : GameWirePartyInv s1) (Δ : ℕ) (p : Party) (st' : GhostState Bytes)
    (r : CryptoGames.SM.Record (Plain ℓ) Bytes) (isChall : Bool)
    (hPty : st'.party = (s1.st p).party) (hWire : SendWireOk ℓ r.ct) :
    GameWirePartyInv (s1.record Δ p st' r isChall) := by
  refine ⟨fun rec_ hr => ?_, fun qP => ?_⟩
  · rcases List.mem_cons.mp hr with rfl | hr0
    · exact hWire
    · exact hs1.1 rec_ hr0
  · dsimp only [CryptoGames.SM.GameState.record]
    by_cases hqp : qP = p
    · subst hqp
      rw [Function.update_self]
      exact hPty.trans (hs1.2 qP)
    · rw [Function.update_of_ne hqp]
      exact hs1.2 qP

private theorem gameWirePartyInv_accept {ℓ : ℕ}
    {gs : GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (h : GameWirePartyInv gs) (p : Party) (st' : GhostState Bytes) (pos : CryptoGames.SM.Pos)
    (hPty : st'.party = (gs.st p).party) :
    GameWirePartyInv (gs.accept p st' pos) := by
  refine ⟨fun r_ hr => h.1 r_ (List.mem_of_mem_filter hr), fun qP => ?_⟩
  dsimp only [CryptoGames.SM.GameState.accept, CryptoGames.SM.GameState.delete]
  by_cases hqp : qP = p
  · subst hqp
    rw [Function.update_self]
    exact hPty.trans (h.2 qP)
  · rw [Function.update_of_ne hqp]
    exact h.2 qP

private theorem gameWirePartyInv_oracleImplR {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (spkCoins : BitVec 256)
    (Δ qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {gs : GameState (GhostState Bytes) (Plain ℓ) Bytes} (h : GameWirePartyInv gs)
    (q : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    {out : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range q ×
      GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (hout : out ∈ support ((CryptoGames.SM.oracleImplR
      (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB)
        ℓ spkCoins)
      Δ qep (configRefuseEarlyBobCorr decT encT) q).run gs)) :
    GameWirePartyInv out.2 := by
  let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB)
    ℓ spkCoins
  let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
  rcases q with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
  · change out ∈ support ((CryptoGames.SM.transmitR sch Δ qep cfg (p, m, r)).run gs) at hout
    unfold CryptoGames.SM.transmitR CryptoGames.SM.transmitImpl CryptoGames.SMSchemeR.sendPart at hout
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
    cases hok : cfg.sendOK gs p
    · simp only [hok, Bool.not_false, ↓reduceIte, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hout; subst hout; exact h
    · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
        StateT.run_get, pure_bind] at hout
      by_cases hw : gs.win = true
      · simp only [hw, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
        subst hout
        exact h
      · simp only [hw, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, bind_assoc, pure_bind, mem_support_bind_iff] at hout
        rcases hout with ⟨⟨coins, bad⟩, -, hcont⟩
        cases hep : gs.epMgmt Δ qep p bad with
        | none =>
          simp only [hep, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hcont
          subst hcont
          exact h
        | some s1 =>
          simp only [hep, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at hcont; subst hcont
          have hp := fixedSpk_send_wire_props C K idA idB ℓ spkCoins (s1.st p) m coins
          exact gameWirePartyInv_record (epMgmt_preserves_wireParty h Δ qep p bad hep) Δ p _ _ _ hp.1 ⟨hp.2.1, hp.2.2⟩
  · change out ∈ support ((CryptoGames.SM.challR sch Δ qep cfg (p, m0, m1, r)).run gs) at hout
    unfold CryptoGames.SM.challR CryptoGames.SM.challImpl CryptoGames.SMSchemeR.sendPart at hout
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
    cases hok : cfg.sendOK gs p
    · simp only [hok, Bool.not_false, ↓reduceIte, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hout; subst hout; exact h
    · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
        StateT.run_get, pure_bind] at hout
      by_cases hw : gs.win = true
      · simp only [hw, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
        subst hout
        exact h
      · simp only [hw, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, bind_assoc, pure_bind, mem_support_bind_iff] at hout
        rcases hout with ⟨⟨coins, bad⟩, -, hcont⟩
        cases hep : gs.epMgmt Δ qep p bad with
        | none =>
          simp only [hep, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hcont
          subst hcont
          exact h
        | some s1 =>
          simp only [hep] at hcont
          by_cases hsf : (!(s1.safeCh Δ p) || !(cfg.base.challAllowedIn (s1.epoch p))) = true
          · simp only [hsf, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hcont
            subst hcont
            exact h
          · simp only [hsf, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
              StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hcont; subst hcont
            have hp := fixedSpk_send_wire_props C K idA idB ℓ spkCoins (s1.st p)
              ((cfg.base.challMsg (s1.epoch p)).getD (if gs.b = true then m1 else m0)) coins
            exact gameWirePartyInv_record (epMgmt_preserves_wireParty h Δ qep p bad hep) Δ p _ _ _ hp.1 ⟨hp.2.1, hp.2.2⟩
  · change out ∈ support ((CryptoGames.SM.deliverR sch cfg (p, c)).run gs) at hout
    unfold CryptoGames.SM.deliverR at hout
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
    by_cases hw : gs.win = true
    · simp only [hw, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact h
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hout
      cases htr : gs.inTransit p.other c with
      | none =>
        simp only [htr, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
        subst hout
        exact h
      | some rec_ =>
        simp only [htr, StateT.run_bind, StateT.run_monadLift, monadLift_self,
          bind_assoc, pure_bind, mem_support_bind_iff] at hout
        rcases hout with ⟨rc, -, hcont⟩
        rcases hrc : sch.receive (gs.st p) c rc with _ | ⟨st', t', i', m'⟩
        · simp only [hrc] at hcont
          split_ifs at hcont <;>
            (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at hcont; subst hcont; exact h)
        · simp only [hrc] at hcont
          split_ifs at hcont <;>
            (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at hcont; subst hcont;
              exact gameWirePartyInv_accept h p st' rec_.pos (fixedSpk_receive_party hrc))
  · change out ∈ support ((CryptoGames.SM.injectR sch Δ qep cfg (p, c)).run gs) at hout
    rw [injectR_run] at hout
    split_ifs at hout
    · simp only [support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact h
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
      rcases hout with ⟨rc, -, rfl⟩
      unfold injectPost
      rcases hrc : sch.receive (gs.st p) c rc with _ | ⟨st', t', i', m'⟩
      · exact h
      · dsimp only
        split_ifs
        · exact h
        · exact gameWirePartyInv_accept h p st' _ (fixedSpk_receive_party hrc)
        · exact h
        · exact h
  · change out ∈ support ((CryptoGames.SM.corrR cfg p).run gs) at hout
    unfold CryptoGames.SM.corrR at hout
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
    split_ifs at hout <;>
      (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        support_pure, Set.mem_singleton_iff] at hout; subst hout; exact h)

private theorem mem_set_iff_or_hopB {α : Type} :
    ∀ (l : List α) (i : ℕ) (x y : α), y ∈ l.set i x → y = x ∨ y ∈ l
  | [], _, _, _, hy => nomatch hy
  | _ :: _, 0, _, _, hy => by
    rcases List.mem_cons.mp hy with rfl | hm
    exact Or.inl rfl
    exact Or.inr (List.mem_cons_of_mem _ hm)
  | a :: as, i + 1, x, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hm
    · exact Or.inr List.mem_cons_self
    · rcases mem_set_iff_or_hopB as i x y hm with rfl | hm'
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem a hm')

private theorem drvWirePartyInv_bhE2EStepLocalSm {S : Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {σ : BHE2EDrvState S ℓ} (h : DrvWirePartyInv σ) (i : ℕ)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    {out : BHE2ESmResp ℓ × BHE2EDrvState S ℓ}
    (hout : out ∈ support (bhE2EStepLocalSm C K qep decT encT σ i sq)) :
    DrvWirePartyInv out.2 := by
  unfold bhE2EStepLocalSm at hout
  by_cases hcl : !bhE2EDrvInstClean σ i
  · simp only [hcl, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hout
    subst hout
    exact h
  · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hout
    cases hd : σ.insts[i]? with
    | none =>
      simp only [hd, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact h
    | some d =>
      cases him : σ.instMeta[i]? with
      | none =>
        simp only [hd, him, support_pure, Set.mem_singleton_iff] at hout
        subst hout
        exact h
      | some im =>
        simp only [hd, him] at hout
        by_cases hcorr : (!im.bobAccepted && bhIsBobRecvSMQuery sq && bhE2EInstIkACorr σ d) = true
        · simp only [hcorr, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hout
          subst hout
          exact h
        · simp only [hcorr, Bool.false_eq_true, ↓reduceIte] at hout
          cases hgs : d.gs with
          | none =>
            simp only [hgs, support_pure, Set.mem_singleton_iff] at hout
            subst hout
            exact h
          | some gs =>
            simp only [hgs] at hout
            have hRun : ∀ q', out ∈ support (do
                let (r, gs') ← (CryptoGames.SM.oracleImplR
                  (sessionSchemeFixedSpk
                    (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) d.idA d.idB)
                    ℓ d.spkCoins) (2 + 1) qep (configRefuseEarlyBobCorr decT encT) q').run gs
                let accepted := bhIsBobAcceptSMResp q' r
                let im' := if !im.bobAccepted && accepted then
                    { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d } else im
                return (bhPackSmResp q' r, { σ with insts := σ.insts.set i { d with gs := some gs' },
                                                    instMeta := σ.instMeta.set i im' })) →
                DrvWirePartyInv out.2 := by
              intro q' hmem
              simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
              rcases hmem with ⟨⟨r, gs'⟩, hor, rfl⟩
              have hgs' := gameWirePartyInv_oracleImplR C K d.idA d.idB d.spkCoins (2 + 1) qep
                decT encT (h d (List.mem_of_getElem? hd) gs hgs) q' hor
              intro d' hd' gs0 hgs0
              rcases mem_set_iff_or_hopB σ.insts i { d with gs := some gs' } d' hd' with rfl | hdOld
              · simp only [Option.mem_def, Option.some.injEq] at hgs0
                subst hgs0
                exact hgs'
              · exact h d' hdOld gs0 hgs0
            rcases sq with (((_ | _) | ⟨p, c⟩) | ⟨p, c⟩) | _
            · exact hRun _ hout
            · exact hRun _ hout
            · cases p with
              | A =>
                dsimp only at hout
                split_ifs at hout <;>
                  first | exact hRun _ hout | (simp only [support_pure, Set.mem_singleton_iff] at hout; subst hout; exact h)
              | B =>
                dsimp only at hout
                split_ifs at hout <;>
                  (cases hdec : bhDecodePreKeyMsgE c <;> simp only [hdec] at hout <;>
                    try split_ifs at hout) <;>
                  first | exact hRun _ hout | (simp only [support_pure, Set.mem_singleton_iff] at hout; subst hout; exact h)
            · cases p with
              | A =>
                dsimp only at hout
                split_ifs at hout <;>
                  first | exact hRun _ hout | (simp only [support_pure, Set.mem_singleton_iff] at hout; subst hout; exact h)
              | B =>
                dsimp only at hout
                split_ifs at hout
                · simp only [support_pure, Set.mem_singleton_iff] at hout
                  subst hout
                  exact h
                · (cases hdec : bhDecodePreKeyMsgE c <;> simp only [hdec] at hout <;>
                    try split_ifs at hout) <;>
                  first | exact hRun _ hout | (simp only [support_pure, Set.mem_singleton_iff] at hout; subst hout; exact h)
            · exact hRun _ hout

private theorem mem_support_bhE2EStepLocalSm_of_coinLogged {ctx : HopBCtx}
    {σ : BHE2EDrvState ctx.S ctx.ℓ} {i : ℕ}
    {sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ctx.ℓ) (BitVec 512) Bytes).Domain}
    {out : BHE2ESmResp ctx.ℓ × BHE2EDrvState ctx.S ctx.ℓ} {wLog : List (BitVec 512)}
    (hout : (out, wLog) ∈ support
      (WriterT.run (bhE2EStepLocalSmCoinLogged ctx.C ctx.K ctx.qep ctx.decT ctx.encT σ i sq))) :
    out ∈ support (bhE2EStepLocalSm ctx.C ctx.K ctx.qep ctx.decT ctx.encT σ i sq) := by
  rw [← forgetCoinW_bhE2EStepLocalSmCoinLogged]
  exact mem_support_map_hopB.mpr ⟨(out, wLog), hout, rfl⟩

/-! ### `injectRM` and `deliverRM` wire-invariance lemmas under `DrvWirePartyInv` -/

private theorem injectRM_smSchemeCoinLogged_run {Key St Msg C : Type}
    [DecidableEq Msg] [DecidableEq C]
    (sch : CryptoGames.SMSchemeR Key St Msg (BitVec 512) (BitVec 256) C)
    (Δ qep : ℕ) (cfg : CryptoGames.SM.ConfigR St Msg C)
    (gs : GameState St Msg C) (p : Party) (c : C) :
    WriterT.run ((CryptoVerification.E2E.injectRM (smSchemeCoinLogged sch) Δ qep cfg (p, c)).run gs) =
      (fun x => (x, ([] : List (BitVec 512)))) <$> (CryptoGames.SM.injectR sch Δ qep cfg (p, c)).run gs := by
  unfold CryptoVerification.E2E.injectRM CryptoGames.SM.injectR
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (gs.win || (gs.inTransit p.other c).isSome || !(gs.safeInj Δ) || !(cfg.injOK c))
  · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
      StateT.run_monadLift, monadLift_self, WriterT.run_bind, run_liftM_prob_hopB,
      map_bind, bind_map_left, bind_assoc, pure_bind]
    congr 1
    funext rc
    simp only [smSchemeCoinLogged, WriterT.run_pure, pure_bind, List.empty_eq]
    rcases sch.receive (gs.st p) c rc with _ | ⟨st', t', i', m'⟩
    · simp [StateT.run_pure, WriterT.run_pure, List.empty_eq]
    · dsimp only
      split_ifs <;> simp [StateT.run_set, StateT.run_pure, WriterT.run_pure, List.empty_eq]
  · simp [StateT.run_pure, WriterT.run_pure, List.empty_eq]

private theorem deliverRM_smSchemeCoinLogged_run {Key St Msg C : Type}
    [DecidableEq Msg] [DecidableEq C]
    (sch : CryptoGames.SMSchemeR Key St Msg (BitVec 512) (BitVec 256) C)
    (cfg : CryptoGames.SM.ConfigR St Msg C)
    (gs : GameState St Msg C) (p : Party) (c : C) :
    WriterT.run ((CryptoVerification.E2E.deliverRM (smSchemeCoinLogged sch) cfg (p, c)).run gs) =
      (fun x => (x, ([] : List (BitVec 512)))) <$> (CryptoGames.SM.deliverR sch cfg (p, c)).run gs := by
  unfold CryptoVerification.E2E.deliverRM CryptoGames.SM.deliverR
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases gs.win
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases gs.inTransit p.other c with
    | none => simp [StateT.run_pure, WriterT.run_pure, List.empty_eq]
    | some r =>
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self,
        WriterT.run_bind, run_liftM_prob_hopB, map_bind, bind_map_left, bind_assoc, pure_bind]
      congr 1
      funext rc
      simp only [smSchemeCoinLogged, WriterT.run_pure, pure_bind, List.empty_eq]
      rcases sch.receive (gs.st p) c rc with _ | ⟨st', t', i', m'⟩ <;>
        (dsimp only; split_ifs <;> simp [StateT.run_set, StateT.run_pure, WriterT.run_pure, List.empty_eq])
  · simp [StateT.run_pure, WriterT.run_pure, List.empty_eq]

private theorem inTransit_eq_none_of_not_mem {ℓ : ℕ}
    {gs : GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (p : Party) (c : Bytes) (h : ∀ rec_ ∈ gs.trans, rec_.ct ≠ c) :
    gs.inTransit p c = none := by
  unfold CryptoGames.SM.GameState.inTransit
  cases hf : gs.trans.find? (fun x => x.pos.sender == p && decide (x.ct = c)) with
  | none => rfl
  | some rec_ =>
    have hp := List.find?_some hf
    exact absurd (of_decide_eq_true (Bool.and_eq_true_iff.mp hp).2) (h rec_ (List.mem_of_find?_eq_some hf))

private theorem injectR_wireWhisper_irrel {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (spkCoins : BitVec 256)
    (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {gs : GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (hInv : GameWirePartyInv gs) (p : Party) (r₁ r₂ : Bytes) :
    (CryptoGames.SM.injectR
      (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB)
        ℓ spkCoins) (2 + 1) qep (configRefuseEarlyBobCorr decT encT) (p, wireWhisper :: r₁)).run gs =
    (CryptoGames.SM.injectR
      (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB)
        ℓ spkCoins) (2 + 1) qep (configRefuseEarlyBobCorr decT encT) (p, wireWhisper :: r₂)).run gs := by
  rw [injectR_run, injectR_run]
  have htr : ∀ r, gs.inTransit p.other (wireWhisper :: r) = none := fun r =>
    inTransit_eq_none_of_not_mem p.other _ fun rec_ hm hEq =>
      (hInv.1 rec_ hm).2 (by rw [hEq]; simp) |>.1 r hEq
  have hok : ∀ r, (configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT).injOK
      (wireWhisper :: r) = true := fun r => ratchetKeyOnCurve_wireWhisper_cons _ decT encT r
  rw [htr r₁, htr r₂, hok r₁, hok r₂]
  cases (gs.win || (none : Option _).isSome || !gs.safeInj (2 + 1) || !true)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1
    funext rc
    dsimp only [injectPost, sessionSchemeFixedSpk]
    rw [params_receive_wireWhisper_cons, params_receive_wireWhisper_cons]
  · rfl

private theorem bhE2EStepLocalSmCoinLogged_ij_wireWhisper_irrel {ctx : HopBCtx}
    {σ : BHE2EDrvState ctx.S ctx.ℓ} (hInv : DrvWirePartyInv σ)
    (i : ℕ) (p : Party) (r₁ r₂ : Bytes) :
    WriterT.run (bhE2EStepLocalSmCoinLogged ctx.C ctx.K ctx.qep ctx.decT ctx.encT σ i
      (.inl (.inr (p, wireWhisper :: r₁)))) =
    WriterT.run (bhE2EStepLocalSmCoinLogged ctx.C ctx.K ctx.qep ctx.decT ctx.encT σ i
      (.inl (.inr (p, wireWhisper :: r₂)))) := by
  unfold bhE2EStepLocalSmCoinLogged
  by_cases hcl : !bhE2EDrvInstClean σ i
  · simp [hcl]
  · simp only [hcl, Bool.false_eq_true, ↓reduceIte]
    cases hd : σ.insts[i]? with
    | none => rfl
    | some d =>
      cases him : σ.instMeta[i]? with
      | none => rfl
      | some im =>
        have hBobEq : bhIsBobRecvSMQuery (ℓ := ctx.ℓ) (PQC := BitVec 512) (.inl (.inr (p, wireWhisper :: r₁))) =
            bhIsBobRecvSMQuery (ℓ := ctx.ℓ) (PQC := BitVec 512) (.inl (.inr (p, wireWhisper :: r₂))) := by
          cases p <;> rfl
        simp only [hBobEq]
        by_cases hbob : (!im.bobAccepted &&
            bhIsBobRecvSMQuery (ℓ := ctx.ℓ) (PQC := BitVec 512) (.inl (.inr (p, wireWhisper :: r₂))) &&
            bhE2EInstIkACorr σ d) = true
        · simp [hbob]
        · simp only [hbob, Bool.false_eq_true, ↓reduceIte]
          cases hgs : d.gs with
          | none => rfl
          | some gs =>
            have hRunEq :
                WriterT.run ((oracleImplRM (smSchemeCoinLogged
                  (sessionSchemeFixedSpk (paramsIdsWithSpqr ctx.C (spqrV1SessionUniformCoins ctx.C.F ctx.K)
                    d.idA d.idB) ctx.ℓ d.spkCoins)) (2 + 1) ctx.qep
                  (configRefuseEarlyBobCorr ctx.decT ctx.encT) (.inl (.inr (p, wireWhisper :: r₁)))).run gs) =
                WriterT.run ((oracleImplRM (smSchemeCoinLogged
                  (sessionSchemeFixedSpk (paramsIdsWithSpqr ctx.C (spqrV1SessionUniformCoins ctx.C.F ctx.K)
                    d.idA d.idB) ctx.ℓ d.spkCoins)) (2 + 1) ctx.qep
                  (configRefuseEarlyBobCorr ctx.decT ctx.encT) (.inl (.inr (p, wireWhisper :: r₂)))).run gs) := by
              let sch := sessionSchemeFixedSpk
                (paramsIdsWithSpqr ctx.C (spqrV1SessionUniformCoins ctx.C.F ctx.K) d.idA d.idB) ctx.ℓ d.spkCoins
              let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ctx.ℓ) ctx.decT ctx.encT
              change WriterT.run ((CryptoVerification.E2E.injectRM (smSchemeCoinLogged sch) (2 + 1) ctx.qep cfg (p,
                wireWhisper :: r₁)).run gs) =
                WriterT.run ((CryptoVerification.E2E.injectRM (smSchemeCoinLogged sch) (2 + 1) ctx.qep cfg (p,
                  wireWhisper :: r₂)).run gs)
              rw [injectRM_smSchemeCoinLogged_run, injectRM_smSchemeCoinLogged_run,
                injectR_wireWhisper_irrel ctx.C ctx.K d.idA d.idB d.spkCoins ctx.qep ctx.decT ctx.encT
                  (hInv d (List.mem_of_getElem? hd) gs hgs) p r₁ r₂]
            dsimp only [WriterT.run] at hRunEq
            cases p
            · simp only [bhDecodePreKeyMsgE_wireWhisper_cons, Option.isSome,
                Bool.false_eq_true, ↓reduceIte, WriterT.run_bind]
              rw [hRunEq]
              congr 1
            · dsimp only
              by_cases hba : (!im.bobAccepted) = true
              · simp [hba]
              · simp only [hba, Bool.false_eq_true, ↓reduceIte, bhDecodePreKeyMsgE_wireWhisper_cons,
                  WriterT.run_bind]
                rw [hRunEq]
                congr 1

private theorem bhE2EStepLocalSmCoinLogged_ij_wrapWhisperWire_eq {ctx : HopBCtx}
    {σ : BHE2EDrvState ctx.S ctx.ℓ} (hInv : DrvWirePartyInv σ) (i : ℕ) (p : Party) (y : Bytes) :
    WriterT.run (bhE2EStepLocalSmCoinLogged ctx.C ctx.K ctx.qep ctx.decT ctx.encT σ i
      (.inl (.inr (p, E2EPureOp.eval ctx.ℓ .wrapWhisperWire y)))) =
    WriterT.run (bhE2EStepLocalSmCoinLogged ctx.C ctx.K ctx.qep ctx.decT ctx.encT σ i
      (.inl (.inr (p, bhShallowWrapWhisper y)))) := by
  cases y with
  | nil => rfl
  | cons b bs =>
    simp only [E2EPureOp.eval, bhShallowWrapWhisper, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨m, hm⟩ : ∃ m, 32 * (2 * (ctx.ℓ / 32) + 26) = m + 1 :=
      ⟨32 * (2 * (ctx.ℓ / 32) + 26) - 1, by omega⟩
    rw [hm, List.take_succ_cons]
    exact bhE2EStepLocalSmCoinLogged_ij_wireWhisper_irrel hInv i p _ (b :: bs)

private theorem list_set_self_of_getElem? {α : Type} {l : List α} {i : ℕ} {a : α}
    (h : l[i]? = some a) : l.set i a = l := by
  induction l generalizing i with
  | nil => cases h
  | cons hd tl ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rfl
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set_cons_succ, ih h]

private theorem logDrvImpl_ij_bob_discard_evalDistEq {ctx : HopBCtx} {β : Type}
    {σ : BHE2EDrvState ctx.S ctx.ℓ} (log : List (BitVec 512)) (i : ℕ)
    {c : Bytes} (hc : c = [] ∨ ∃ r, c = wireWhisper :: r)
    (cont : LogDrvState ctx.S ctx.ℓ → ProbComp β) :
    ((logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inr (.B, c))⟩))).run (σ, log) >>= fun x => cont x.2) =ᵈ
    (let σ' :=
      if !bhE2EDrvInstClean σ i then σ
      else match σ.insts[i]?, σ.instMeta[i]? with
        | some d, some im =>
          if !im.bobAccepted && bhE2EInstIkACorr σ d then
            { σ with instMeta := σ.instMeta.set i { im with bobAccepted := true, ikACorrAtAccept := true } }
          else σ
        | _, _ => σ
     cont (σ', log)) := by
  rw [logDrvImpl_sm]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  have hDec : bhDecodePreKeyMsgE c = none := by
    rcases hc with rfl | ⟨r, rfl⟩
    rfl
    exact bhDecodePreKeyMsgE_wireWhisper_cons r
  unfold bhE2EStepLocalSmCoinLogged
  by_cases hcl : (!bhE2EDrvInstClean σ i) = true
  · simp [hcl, List.empty_eq]
  · simp only [hcl, Bool.false_eq_true, ↓reduceIte]
    cases hd : σ.insts[i]? with
    | none => simp [List.empty_eq]
    | some d =>
      cases him : σ.instMeta[i]? with
      | none => simp [List.empty_eq]
      | some im =>
        dsimp only [bhIsBobRecvSMQuery]
        simp only [Bool.and_true]
        by_cases hcorr : (!im.bobAccepted && bhE2EInstIkACorr σ d) = true
        · simp [hcorr, List.empty_eq]
        · simp only [hcorr, Bool.false_eq_true, ↓reduceIte]
          cases hgs : d.gs with
          | none => simp [List.empty_eq]
          | some gs =>
            dsimp only
            by_cases hba : (!im.bobAccepted) = true
            · simp [hba, List.empty_eq]
            · simp only [hba, Bool.false_eq_true, ↓reduceIte, hDec, WriterT.run_bind]
              let sch := sessionSchemeFixedSpk
                (paramsIdsWithSpqr ctx.C (spqrV1SessionUniformCoins ctx.C.F ctx.K) d.idA d.idB)
                ctx.ℓ d.spkCoins
              let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ctx.ℓ)
                ctx.decT ctx.encT
              have hInjRun : WriterT.run ((oracleImplRM (smSchemeCoinLogged sch) (2 + 1) ctx.qep cfg
                    (.inl (.inr (.B, c)))).run gs) =
                  (fun x => (x, ([] : List (BitVec 512)))) <$>
                    (CryptoGames.SM.injectR sch (2 + 1) ctx.qep cfg (.B, c)).run gs :=
                injectRM_smSchemeCoinLogged_run sch (2 + 1) ctx.qep cfg gs .B c
              have hsetD : σ.insts.set i { d with gs := some gs } = σ.insts := by
                have hd' : { d with gs := some gs } = d := by
                  cases d
                  cases hgs
                  rfl
                rw [hd', list_set_self_of_getElem? hd]
              have hsetM : σ.instMeta.set i im = σ.instMeta := list_set_self_of_getElem? him
              rw [hInjRun, injectR_run]
              split_ifs
              · simp [WriterT.run_pure, List.empty_eq, hsetD, hsetM]
              · simp only [map_bind, map_pure, bind_assoc, pure_bind, WriterT.run_pure,
                  List.empty_eq, List.append_nil]
                have hPost : ∀ rc, injectPost sch (2 + 1) ctx.qep cfg gs .B c rc =
                    (some .rejected, gs) := fun rc => by
                  unfold injectPost
                  have hRec : sch.receive (gs.st .B) c rc = none := by
                    dsimp only [sch, sessionSchemeFixedSpk]
                    rcases hc with rfl | ⟨r, rfl⟩
                    · rw [params_receive_nil]
                      rfl
                    · rw [params_receive_wireWhisper_cons]
                      rfl
                  rw [hRec]
                simp only [hPost, bhIsBobAcceptSMResp, Bool.and_false, Bool.false_eq_true,
                  ↓reduceIte, hsetD, hsetM]
                exact evalDistEq_bind_const_prob ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (cont (σ, log))

private theorem deliverRM_inTransit_none {ctx : HopBCtx}
    {σ : BHE2EDrvState ctx.S ctx.ℓ} {i : ℕ}
    {d : BHModelInst ctx.S ctx.ℓ} {im : ModelDriverInstanceMeta ctx.S}
    {gs : GameState (GhostState Bytes) (Plain ctx.ℓ) Bytes}
    (hd : σ.insts[i]? = some d) (him : σ.instMeta[i]? = some im) (hgs : d.gs = some gs)
    (c' : Bytes) (hc' : gs.inTransit .A c' = none) (updFlag : Bool) :
    let sch := sessionSchemeFixedSpk
      (paramsIdsWithSpqr ctx.C (spqrV1SessionUniformCoins ctx.C.F ctx.K) d.idA d.idB)
      ctx.ℓ d.spkCoins
    let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ctx.ℓ)
      ctx.decT ctx.encT
    WriterT.run ((do
      let (r, gs') ← (oracleImplRM (smSchemeCoinLogged sch) (2 + 1) ctx.qep cfg
        (.inl (.inl (.inr (.B, c'))))).run gs
      let im' := if updFlag && bhIsBobAcceptSMResp (.inl (.inl (.inr (.B, c')))) r then
          { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d } else im
      return (bhPackSmResp (.inl (.inl (.inr (.B, c')))) r,
        { σ with insts := σ.insts.set i { d with gs := some gs' },
                 instMeta := σ.instMeta.set i im' })) : CoinLogM _) =
      pure (((none, none, none), σ), ([] : List (BitVec 512))) := by
  intro sch cfg
  rw [WriterT.run_bind]
  change (WriterT.run ((CryptoVerification.E2E.deliverRM (smSchemeCoinLogged sch) cfg
    (.B, c')).run gs) >>= _) = _
  rw [deliverRM_smSchemeCoinLogged_run]
  have hDel : (CryptoGames.SM.deliverR sch cfg (.B, c')).run gs = pure (none, gs) := by
    unfold CryptoGames.SM.deliverR
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases gs.win <;> simp [hc', CryptoGames.Party.other, StateT.run_pure]
  rw [hDel, map_pure, pure_bind]
  dsimp only
  rw [WriterT.run_pure]
  have hsetD : σ.insts.set i { d with gs := some gs } = σ.insts := by
    have hd' : { d with gs := some gs } = d := by
      cases d
      cases hgs
      rfl
    rw [hd', list_set_self_of_getElem? hd]
  simp [bhIsBobAcceptSMResp, bhPackSmResp, hsetD, list_set_self_of_getElem? him, List.empty_eq]

private theorem logDrvImpl_dl_not_in_trans_none {ctx : HopBCtx}
    {σ : BHE2EDrvState ctx.S ctx.ℓ} (log : List (BitVec 512)) (i : ℕ)
    {d : BHModelInst ctx.S ctx.ℓ} {im : ModelDriverInstanceMeta ctx.S}
    {gs : GameState (GhostState Bytes) (Plain ctx.ℓ) Bytes}
    (hClean : bhE2EDrvInstClean σ i = true)
    (hd : σ.insts[i]? = some d) (him : σ.instMeta[i]? = some im) (hgs : d.gs = some gs)
    (hAcc : im.bobAccepted = true) (c : Bytes)
    (hNotIn : match bhDecodePreKeyMsgE c with
      | some m => bhHdrOfPreKeyMsg m == d.hdr → gs.inTransit .A m.inner = none
      | none => gs.inTransit .A c = none) :
    (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩))).run (σ, log) =
      pure (none, (σ, log)) := by
  rw [logDrvImpl_sm]
  unfold bhE2EStepLocalSmCoinLogged
  simp only [hClean, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd, him, hAcc, Bool.false_and, hgs]
  cases hdec : bhDecodePreKeyMsgE c with
  | none =>
    rw [hdec] at hNotIn
    dsimp only
    have hRun := deliverRM_inTransit_none (ctx := ctx) hd him hgs c hNotIn false
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hRun
    rw [hRun]
    simp [bhUnpackSmResp]
  | some m =>
    rw [hdec] at hNotIn
    dsimp only
    by_cases hhdr : (bhHdrOfPreKeyMsg m == d.hdr) = true
    · simp only [hhdr, ↓reduceIte]
      have hRun := deliverRM_inTransit_none (ctx := ctx) hd him hgs m.inner (hNotIn hhdr) false
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hRun
      rw [hRun]
      simp [bhUnpackSmResp]
    · simp only [hhdr, Bool.false_eq_true, ↓reduceIte, WriterT.run_pure, map_pure, bhUnpackSmResp,
        List.empty_eq, List.append_nil]

private theorem logDrvImpl_dl_bob_preacc_none {ctx : HopBCtx}
    {σ : BHE2EDrvState ctx.S ctx.ℓ} (log : List (BitVec 512)) (i : ℕ)
    {d : BHModelInst ctx.S ctx.ℓ} {im : ModelDriverInstanceMeta ctx.S}
    {gs : GameState (GhostState Bytes) (Plain ctx.ℓ) Bytes}
    (hClean : bhE2EDrvInstClean σ i = true)
    (hd : σ.insts[i]? = some d) (him : σ.instMeta[i]? = some im) (hgs : d.gs = some gs)
    (hAcc : im.bobAccepted = false) (hNoCorr : bhE2EInstIkACorr σ d = false) (c : Bytes)
    (hNotIn : ∀ m, bhDecodePreKeyMsgE c = some m → gs.inTransit .A m.inner = none) :
    (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩))).run (σ, log) =
      pure (none, (σ, log)) := by
  rw [logDrvImpl_sm]
  unfold bhE2EStepLocalSmCoinLogged
  simp only [hClean, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd, him, hAcc, hNoCorr,
    bhIsBobRecvSMQuery, Bool.not_false, Bool.and_true, Bool.and_false, hgs]
  cases hdec : bhDecodePreKeyMsgE c with
  | none => simp only [bhUnpackSmResp, WriterT.run_pure, map_pure, List.empty_eq, List.append_nil]
  | some m =>
    dsimp only
    by_cases hExp : (c == wirePrekey :: (bhExpectedPreKeyMsg (bhInitRegId d.sid) d.hdr m.inner).bytes) = true
    · simp only [hExp, ↓reduceIte, Bool.true_and]
      have hRun := deliverRM_inTransit_none (ctx := ctx) hd him hgs m.inner (hNotIn m hdec) true
      simp only [Bool.true_and, hNoCorr] at hRun
      rw [hRun]
      simp [bhUnpackSmResp]
    · simp only [hExp, Bool.false_eq_true, ↓reduceIte, bhUnpackSmResp, WriterT.run_pure, map_pure,
        List.empty_eq, List.append_nil]

private theorem logDrvImpl_sm_nonbob_oracle {ctx : HopBCtx}
    {σ σ₁ : BHE2EDrvState ctx.S ctx.ℓ} {log log₁ : List (BitVec 512)} {i : ℕ}
    {sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ctx.ℓ) (BitVec 512) Bytes).Domain}
    {r : (CryptoGames.SM.spec (GhostState Bytes) (Plain ctx.ℓ) (BitVec 512) Bytes).Range sq}
    (hNotBob : bhIsBobRecvSMQuery sq = false)
    (hNotPkA : match sq with
      | .inl (.inl (.inr (.A, c))) => bhDecodePreKeyMsgE c = none
      | .inl (.inr (.A, c)) => bhDecodePreKeyMsgE c = none
      | _ => True)
    (hm : (r, (σ₁, log₁)) ∈ support ((logDrvImpl ctx (.inr (.inr ⟨i, sq⟩))).run (σ, log))) :
    r = bhModelSmDefault sq ∨
      ∃ d gs gs', σ.insts[i]? = some d ∧ d.gs = some gs ∧
        (r, gs') ∈ support ((CryptoGames.SM.oracleImplR
          (sessionSchemeFixedSpk
            (paramsIdsWithSpqr ctx.C (spqrV1SessionUniformCoins ctx.C.F ctx.K) d.idA d.idB)
            ctx.ℓ d.spkCoins) (2 + 1) ctx.qep (configRefuseEarlyBobCorr ctx.decT ctx.encT) sq).run gs) := by
  rw [logDrvImpl_sm, mem_support_map_hopB] at hm
  rcases hm with ⟨⟨⟨sr, σ'⟩, wLog⟩, hStep, hEq⟩
  have hStep' := mem_support_bhE2EStepLocalSm_of_coinLogged hStep
  have hrEq : bhUnpackSmResp sq sr = r := (Prod.mk.inj hEq).1
  have hDef : sr = (none, none, none) → r = bhModelSmDefault sq := fun hsr => by
    rw [← hrEq, hsr]
    rcases sq with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _ <;> rfl
  unfold bhE2EStepLocalSm at hStep'
  by_cases hcl : !bhE2EDrvInstClean σ i
  · simp only [hcl, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hStep'
    exact Or.inl (hDef (Prod.mk.inj hStep').1)
  · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hStep'
    cases hd : σ.insts[i]? with
    | none =>
      simp only [hd, support_pure, Set.mem_singleton_iff] at hStep'
      exact Or.inl (hDef (Prod.mk.inj hStep').1)
    | some d =>
      cases him : σ.instMeta[i]? with
      | none =>
        simp only [hd, him, support_pure, Set.mem_singleton_iff] at hStep'
        exact Or.inl (hDef (Prod.mk.inj hStep').1)
      | some im =>
        simp only [hd, him, hNotBob, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hStep'
        cases hgs : d.gs with
        | none =>
          simp only [hgs, support_pure, Set.mem_singleton_iff] at hStep'
          exact Or.inl (hDef (Prod.mk.inj hStep').1)
        | some gs =>
          rw [← hd]
          have hFinish : ∀ hbind : (sr, σ') ∈ support (do
              let (r0, gs') ← (CryptoGames.SM.oracleImplR
                (sessionSchemeFixedSpk
                  (paramsIdsWithSpqr ctx.C (spqrV1SessionUniformCoins ctx.C.F ctx.K) d.idA d.idB)
                  ctx.ℓ d.spkCoins) (2 + 1) ctx.qep (configRefuseEarlyBobCorr ctx.decT ctx.encT) sq).run gs
              let accepted := bhIsBobAcceptSMResp sq r0
              let im' := if !im.bobAccepted && accepted then
                  { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d } else im
              return (bhPackSmResp sq r0, { σ with insts := σ.insts.set i { d with gs := some gs' },
                                                   instMeta := σ.instMeta.set i im' })),
              ∃ d gs gs', σ.insts[i]? = some d ∧ d.gs = some gs ∧
                (r, gs') ∈ support ((CryptoGames.SM.oracleImplR
                  (sessionSchemeFixedSpk
                    (paramsIdsWithSpqr ctx.C (spqrV1SessionUniformCoins ctx.C.F ctx.K) d.idA d.idB)
                    ctx.ℓ d.spkCoins) (2 + 1) ctx.qep (configRefuseEarlyBobCorr ctx.decT ctx.encT) sq).run gs) := by
            intro hbind
            simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hbind
            rcases hbind with ⟨⟨r0, gs'⟩, hor, hEq2⟩
            have hsr : sr = bhPackSmResp sq r0 := (Prod.mk.inj hEq2).1
            have hr0 : r = r0 := by
              rw [← hrEq, hsr]
              rcases sq with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _ <;> rfl
            exact ⟨d, gs, gs', hd, hgs, hr0 ▸ hor⟩
          rcases sq with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨p, c⟩) | ⟨p, c⟩) | _
          · simp only [hgs] at hStep'
            exact Or.inr (hFinish hStep')
          · simp only [hgs] at hStep'
            exact Or.inr (hFinish hStep')
          · cases p with
            | B => cases hNotBob
            | A =>
              simp only [hgs, hNotPkA, Option.isSome, Bool.false_eq_true, ↓reduceIte] at hStep'
              exact Or.inr (hFinish hStep')
          · cases p with
            | B => cases hNotBob
            | A =>
              simp only [hgs, hNotPkA, Option.isSome, Bool.false_eq_true, ↓reduceIte] at hStep'
              exact Or.inr (hFinish hStep')
          · simp only [hgs] at hStep'
            exact Or.inr (hFinish hStep')

private theorem logDrvImpl_dl_alice_nil_not_accepted {ctx : HopBCtx}
    {σ σ₁ : BHE2EDrvState ctx.S ctx.ℓ} {log log₁ : List (BitVec 512)} {i : ℕ}
    {optRr : Option (RecvResult (Plain ctx.ℓ))}
    (hm : (optRr, (σ₁, log₁)) ∈ support
      ((logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inl (.inr (.A, [])))⟩))).run (σ, log))) :
    ∀ t k m, optRr ≠ some (.accepted t k m) := by
  rcases logDrvImpl_sm_nonbob_oracle rfl rfl hm with
    rfl | ⟨d, gs, gs', _, _, hdel⟩
  · intro _ _ _ h
    cases h
  · unfold CryptoGames.SM.oracleImplR CryptoGames.SM.deliverR at hdel
    simp only [QueryImpl.add_apply, StateT.run_bind, StateT.run_get, pure_bind] at hdel
    cases hwin : gs.win
    · simp only [hwin, Bool.false_eq_true, ↓reduceIte] at hdel
      cases htr : gs.inTransit Party.A.other [] with
      | none =>
        simp only [htr, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hdel
        injection hdel with hr _
        subst hr
        intro _ _ _ h
        cases h
      | some rec_ =>
        simp only [htr, StateT.run_bind, StateT.run_monadLift, monadLift_self,
          bind_assoc, pure_bind, mem_support_bind_iff] at hdel
        rcases hdel with ⟨rc, -, hcont⟩
        dsimp only [sessionSchemeFixedSpk] at hcont
        rw [params_receive_nil] at hcont
        dsimp only [Option.map] at hcont
        split_ifs at hcont <;>
          (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at hcont;
           injection hcont with hr _; subst hr; intro _ _ _ h; cases h)
    · simp only [hwin, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hdel
      injection hdel with hr _
      subst hr
      intro _ _ _ h
      cases h

private theorem logDrvImpl_ij_alice_wireWhisper_not_accepted {ctx : HopBCtx}
    {σ σ₁ : BHE2EDrvState ctx.S ctx.ℓ} {log log₁ : List (BitVec 512)} {i : ℕ} (r : Bytes)
    {optRr : Option (RecvResult (Plain ctx.ℓ))}
    (hm : (optRr, (σ₁, log₁)) ∈ support
      ((logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inr (.A, wireWhisper :: r))⟩))).run (σ, log))) :
    ∀ t k m, optRr ≠ some (.accepted t k m) := by
  rcases logDrvImpl_sm_nonbob_oracle rfl (bhDecodePreKeyMsgE_wireWhisper_cons r) hm with
    rfl | ⟨d, gs, gs', _, _, hinj⟩
  · intro _ _ _ h
    cases h
  · dsimp only [CryptoGames.SM.oracleImplR, QueryImpl.add_apply] at hinj
    rw [injectR_run] at hinj
    split_ifs at hinj
    · simp only [support_pure, Set.mem_singleton_iff] at hinj
      injection hinj with hr _
      subst hr
      intro _ _ _ h
      cases h
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hinj
      rcases hinj with ⟨rc, -, hEq3⟩
      have hr := (Prod.mk.inj hEq3).1
      dsimp only [injectPost, sessionSchemeFixedSpk] at hr
      rw [params_receive_wireWhisper_cons] at hr
      rw [hr]
      intro _ _ _ h
      cases h

private theorem bhE2EStepLocalSm_cr_partyReachInv_and_partyEq {ctx : HopBCtx}
    {σ σ₁ : BHE2EDrvState ctx.S ctx.ℓ} {log log₁ : List (BitVec 512)}
    (hReach : DrvSmReachInv ctx.C ctx.K σ) (hWire : DrvWirePartyInv σ)
    (i : ℕ) (p : Party) {g : GhostState Bytes}
    (hm : (some g, (σ₁, log₁)) ∈ support ((logDrvImpl ctx (.inr (.inr ⟨i, .inr p⟩))).run (σ, log))) :
    PartyReachInv ctx.C ctx.K g ∧ g.party = p := by
  rcases logDrvImpl_sm_nonbob_oracle rfl trivial hm with
    hdef | ⟨d, gs, gs', hd, hgs, hcr⟩
  · cases hdef
  · unfold CryptoGames.SM.oracleImplR CryptoGames.SM.corrR at hcr
    simp only [QueryImpl.add_apply, StateT.run_bind, StateT.run_get, pure_bind] at hcr
    split_ifs at hcr
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hcr
      injection hcr with h1 _
      cases h1
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        support_pure, Set.mem_singleton_iff] at hcr
      injection hcr with h1 _
      injection h1 with hgSt
      subst hgSt
      exact ⟨(hReach d (List.mem_of_getElem? hd) gs hgs).party p,
        (hWire d (List.mem_of_getElem? hd) gs hgs).2 p⟩

end DriverInvariants

/-! ## 4. Coupled state invariant (`HopBInv`), driver step lemmas, and per-arm coupling -/

section HopBCoupling


private structure HopBInv (ctx : HopBCtx) (usedOn usedStart : ℕ)
    (w : WkgState ctx.S) (sL : CliAdapterState ctx.S)
    (sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote)
    (σ : BHE2EDrvState ctx.S ctx.ℓ) : Prop where
  mir : MirrorKiInv σ.toModelDriverBase σ.st
  reach : DrvSmReachInv ctx.C ctx.K σ
  wire : DrvWirePartyInv σ
  metaLen : σ.insts.length = σ.instMeta.length
  lens : σ.prins.length ≤ usedOn ∧ σ.bundles.length ≤ usedOn ∧
    σ.opks.length ≤ usedOn ∧ σ.sends.length ≤ usedOn
  instsLen : σ.insts.length ≤ usedStart
  sL_drv : sL.2.2 = σ.toModelDriverBase
  w_prins : w.prins.map (fun (u, pk, _) => (u, pk)) = σ.prins
  w_bundles : w.bundles = σ.bundles
  w_opks : w.opks = σ.opks
  w_sends : w.sends = σ.sends
  sR_prins : sR.2.2.1 = w.prins
  sR_bundles : sR.2.2.2.1 = w.bundles
  sR_opks : sR.2.2.2.2.1 = w.opks
  sR_sends : sR.2.2.2.2.2.1 = w.sends.map (sendEntryToV (ℓ := ctx.ℓ))
  inst_ge : ∀ i ≥ usedStart,
    w.insts i = none ∧ sL.1 i = none ∧ sR.1 i = none ∧ sR.2.2.2.2.2.2 i = none
  inst_sync : ∀ i,
    (w.insts i = none ∧ sL.1 i = none ∧ sR.1 i = none ∧ sR.2.2.2.2.2.2 i = none ∧
      σ.insts[i]? = none ∧ sL.2.1 i = false ∧ sR.2.1 i = false) ∨
    (∃ im instL d drvIm,
      w.insts i = some im ∧ sL.1 i = some instL ∧
      sR.1 i = some (wkgMetaToR (ℓ := ctx.ℓ) im) ∧
      sR.2.2.2.2.2.2 i = some (wkgMetaToOrig (ℓ := ctx.ℓ) im) ∧
      σ.insts[i]? = some d ∧ σ.instMeta[i]? = some drvIm ∧
      instL.hdr = im.hdr0 ∧ d.hdr = im.hdr0 ∧
      bhInitRegId instL.sid = im.origRegIdA ∧ bhInitRegId d.sid = im.origRegIdA ∧
      im.hdr1 = shiftHdrUp im.hdr0 ∧ instL.aliceAcked = false ∧
      sL.2.1 i = im.aliceAcked ∧ sR.2.1 i = im.aliceAcked ∧
      instL.bobAccepted = im.bobAcc ∧
      (drvIm.ikACorrAtAccept = false → im.bobAcc = drvIm.bobAccepted))

private def sRInit (S : Setup) (ℓ : ℕ) : (cliAdapterKeygenStateTy S ℓ).denote :=
  ((fun _ => none), ((fun _ => false), ([], ([], ([], ([], fun _ => none))))))

private theorem hopBInv_init (ctx : HopBCtx) (secb bBit : Bool) :
    HopBInv ctx 0 0 {} (cliAdapterInitState ctx.S) (sRInit ctx.S ctx.ℓ)
      { b := bBit, st := KeyIndState.empty ctx.S secb } where
  mir := mirrorKiInv_empty (KeyIndState.empty ctx.S secb)
  reach := fun _ hd => nomatch hd
  wire := fun _ hd => nomatch hd
  metaLen := rfl
  lens := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  instsLen := le_rfl
  sL_drv := rfl
  w_prins := rfl
  w_bundles := rfl
  w_opks := rfl
  w_sends := rfl
  sR_prins := rfl
  sR_bundles := rfl
  sR_opks := rfl
  sR_sends := rfl
  inst_ge := fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
  inst_sync := fun _ => Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem hopBInv_w_lens_le {ctx : HopBCtx} {usedOn usedStart : ℕ} {b : QueryBudget}
    {w : WkgState ctx.S} {sL : CliAdapterState ctx.S}
    {sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote} {σ : BHE2EDrvState ctx.S ctx.ℓ}
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ) (hOnLe : usedOn ≤ M_on b) :
    w.prins.length ≤ M_id_on ctx.S b ∧ w.bundles.length ≤ M_spk_on ctx.S b ∧
      w.opks.length ≤ M_opk_on ctx.S b ∧ w.sends.length ≤ M_send_on ctx.S b := by
  have hN := mirrorKiInv_lengths_le hInv.mir
  have hpLen : w.prins.length = σ.prins.length := by rw [← hInv.w_prins, List.length_map]
  exact ⟨by rw [hpLen]; exact Nat.le_min.mpr ⟨le_trans hInv.lens.1 hOnLe, hN.1⟩,
    by rw [hInv.w_bundles]; exact Nat.le_min.mpr ⟨le_trans hInv.lens.2.1 hOnLe, hN.2.1⟩,
    by rw [hInv.w_opks]; exact Nat.le_min.mpr ⟨le_trans hInv.lens.2.2.1 hOnLe, hN.2.2.1⟩,
    by rw [hInv.w_sends]; exact Nat.le_min.mpr ⟨le_trans hInv.lens.2.2.2 hOnLe, hN.2.2.2⟩⟩

private theorem logDrvImpl_send_ct_len_le {ctx : HopBCtx} {σ σ₁ : BHE2EDrvState ctx.S ctx.ℓ}
    {log log₁ : List (BitVec 512)} {i : ℕ} {ct : Bytes}
    {sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ctx.ℓ) (BitVec 512) Bytes).Domain}
    (hSend : (∃ p m r, sq = .inl (.inl (.inl (.inl (p, m, r))))) ∨
             (∃ p m0 m1 r, sq = .inl (.inl (.inl (.inr (p, m0, m1, r))))))
    (hRange : (CryptoGames.SM.spec (GhostState Bytes) (Plain ctx.ℓ) (BitVec 512) Bytes).Range sq = Option Bytes)
    (hm : (cast hRange.symm (some ct), (σ₁, log₁)) ∈ support
      ((logDrvImpl ctx (.inr (.inr ⟨i, sq⟩))).run (σ, log))) :
    ct.length ≤ 32 * (ctx.ℓ / 32) + 450 := by
  rcases hSend with ⟨p, m, r, rfl⟩ | ⟨p, m0, m1, r, rfl⟩
  · rcases logDrvImpl_sm_nonbob_oracle rfl trivial hm with
      hdef | ⟨d, gs, gs', _, _, htr⟩
    · cases hdef
    · unfold CryptoGames.SM.oracleImplR CryptoGames.SM.transmitR CryptoGames.SM.transmitImpl
        CryptoGames.SMSchemeR.sendPart at htr
      simp only [QueryImpl.add_apply, StateT.run_bind, StateT.run_get, pure_bind] at htr
      cases hok : (configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ctx.ℓ)
          ctx.decT ctx.encT).sendOK gs p
      · simp only [hok, Bool.not_false, ↓reduceIte, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at htr; injection htr with h1 _; cases h1
      · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
          StateT.run_get, pure_bind] at htr
        by_cases hw : gs.win = true
        · simp only [hw, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at htr
          injection htr with h1 _
          cases h1
        · simp only [hw, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
            monadLift_self, bind_assoc, pure_bind, mem_support_bind_iff] at htr
          rcases htr with ⟨⟨coins, bad⟩, -, hcont⟩
          cases hep : gs.epMgmt (2 + 1) ctx.qep p bad with
          | none =>
            simp only [hep, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hcont
            injection hcont with h1 _
            cases h1
          | some s1 =>
            simp only [hep, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at hcont
            injection hcont with h1 _
            injection h1 with hctEq
            rw [hctEq]
            exact (fixedSpk_send_wire_props ctx.C ctx.K d.idA d.idB ctx.ℓ d.spkCoins (s1.st p) m coins).2.1
  · rcases logDrvImpl_sm_nonbob_oracle rfl trivial hm with
      hdef | ⟨d, gs, gs', _, _, hch⟩
    · cases hdef
    · unfold CryptoGames.SM.oracleImplR CryptoGames.SM.challR CryptoGames.SM.challImpl
        CryptoGames.SMSchemeR.sendPart at hch
      simp only [QueryImpl.add_apply, StateT.run_bind, StateT.run_get, pure_bind] at hch
      cases hok : (configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ctx.ℓ)
          ctx.decT ctx.encT).sendOK gs p
      · simp only [hok, Bool.not_false, ↓reduceIte, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hch; injection hch with h1 _; cases h1
      · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
          StateT.run_get, pure_bind] at hch
        by_cases hw : gs.win = true
        · simp only [hw, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hch
          injection hch with h1 _
          cases h1
        · simp only [hw, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
            monadLift_self, bind_assoc, pure_bind, mem_support_bind_iff] at hch
          rcases hch with ⟨⟨coins, bad⟩, -, hcont⟩
          cases hep : gs.epMgmt (2 + 1) ctx.qep p bad with
          | none =>
            simp only [hep, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hcont
            injection hcont with h1 _
            cases h1
          | some s1 =>
            simp only [hep] at hcont
            by_cases hsf : (!(s1.safeCh (2 + 1) p) ||
                !((configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ctx.ℓ)
                  ctx.decT ctx.encT).base.challAllowedIn (s1.epoch p))) = true
            · simp only [hsf, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hcont
              injection hcont with h1 _
              cases h1
            · simp only [hsf, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
                StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hcont
              injection hcont with h1 _
              injection h1 with hctEq
              rw [hctEq]
              exact (fixedSpk_send_wire_props ctx.C ctx.K d.idA d.idB ctx.ℓ d.spkCoins (s1.st p) _ coins).2.1

private theorem logDrvImpl_dl_bob_postacc_unwrap_eq {ctx : HopBCtx}
    {σ : BHE2EDrvState ctx.S ctx.ℓ} (log : List (BitVec 512)) (i : ℕ)
    {d : BHModelInst ctx.S ctx.ℓ} {im : ModelDriverInstanceMeta ctx.S}
    (hClean : bhE2EDrvInstClean σ i = true)
    (hd : σ.insts[i]? = some d) (him : σ.instMeta[i]? = some im) (hAcc : im.bobAccepted = true)
    {c0 inner : Bytes} {m0 : PreKeyMessageFields}
    (hDec0 : bhDecodePreKeyMsgE c0 = some m0) (hHdr : bhHdrOfPreKeyMsg m0 = d.hdr)
    (hIn : m0.inner = inner) (hDecIn : bhDecodePreKeyMsgE inner = none) :
    (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inl (.inr (.B, c0)))⟩))).run (σ, log) =
    (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inl (.inr (.B, inner)))⟩))).run (σ, log) := by
  rw [logDrvImpl_sm, logDrvImpl_sm]
  unfold bhE2EStepLocalSmCoinLogged
  simp only [hClean, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd, him, hAcc,
    bhIsBobRecvSMQuery, Bool.false_and]
  cases d.gs with
  | none => rfl
  | some _ =>
    subst hIn
    simp only [hDec0, hHdr, beq_self_eq_true, ↓reduceIte, hDecIn, bhUnpackSmResp]

private theorem list_find?_some_of_any_map {α β : Type} {f : α → β} {p : β → Bool} {l : List α}
    (h : (l.map f).any p = true) : ∃ x, l.find? (fun a => p (f a)) = some x := by
  induction l with
  | nil => simp at h
  | cons hd tl ih =>
    simp only [List.map_cons, List.any_cons, Bool.or_eq_true] at h
    simp only [List.find?_cons]
    cases hp : p (f hd)
    · rcases h with h1 | h2
      rw [hp] at h1
      cases h1
      exact ih h2
    · exact ⟨hd, rfl⟩

private theorem bhE2EGuard_implies_promote {ctx : HopBCtx} {usedOn usedStart : ℕ}
    {w : WkgState ctx.S} {sL : CliAdapterState ctx.S}
    {sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote} {σ : BHE2EDrvState ctx.S ctx.ℓ}
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ)
    {sid : SessionId ctx.S} {hdr : HandshakeHdr} {bnd : PreKeyBundleInput}
    {u : Fin ctx.S.N_id} {j : Fin ctx.S.N_recv}
    (hG : bhE2EGuard σ sid = some (hdr, bnd, (u, j))) :
    ∃ im instL,
      guardPromoteWkg w sid = some im ∧
      (bhShallowStepMirrorGuard (.inr (sL.2.2, sid))).2 = some instL ∧
      im.hdr0 = hdr ∧ im.origRegIdA = bhInitRegId sid ∧
      im.hdr1 = shiftHdrUp hdr ∧ im.aliceAcked = false ∧ im.bobAcc = false ∧
      instL.sid = sid ∧ instL.hdr = hdr ∧
      instL.aliceAcked = false ∧ instL.bobAccepted = false := by
  unfold bhE2EGuard at hG
  split_ifs at hG
  cases hs : σ.sends.find? (fun (s, _, _) => s == sid) with
  | none => simp [hs] at hG
  | some sbh =>
    rcases sbh with ⟨s0, bnd0, hdr0⟩
    simp only [hs] at hG
    split_ifs at hG
    cases hb : σ.bundles.find? (fun ((_, j'), (spkB, pqspkB)) =>
        spkB == bnd0.spkB && pqspkB == bnd0.pqspkB &&
        hdr0.spkId == UInt32.ofNat j'.val && hdr0.pqspkId == UInt32.ofNat j'.val) with
    | none => simp [hb] at hG
    | some ujB =>
      rcases ujB with ⟨⟨u0, j0⟩, spkPair⟩
      simp only [hb] at hG
      split_ifs at hG with hcond
      rcases Bool.and_eq_true_iff.mp hcond with ⟨hcond1, _⟩
      rcases Bool.and_eq_true_iff.mp hcond1 with ⟨hcond2, _⟩
      rcases Bool.and_eq_true_iff.mp hcond2 with ⟨hPrinsAny, hOpkOk⟩
      injection hG with hEq
      have hHdrEq : hdr0 = hdr := (Prod.mk.inj hEq).1
      have hBndEq : bnd0 = bnd := (Prod.mk.inj (Prod.mk.inj hEq).2).1
      have hUEq : u0 = u := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hEq).2).2).1
      have hJEq : j0 = j := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hEq).2).2).2
      subst hHdrEq hBndEq hUEq hJEq
      obtain ⟨⟨uP, pkP, randRegB⟩, hFindPrin⟩ := list_find?_some_of_any_map
        (show (w.prins.map (fun (u', pk, _) => (u', pk))).any
          (fun (u', pk) => u' == u0 && pk == bnd0.ikB) = true by rw [hInv.w_prins]; exact hPrinsAny)
      refine ⟨{
        randRegIdA := ((bhDrvSessionInitPrin? sid).bind fun uA =>
          (w.prins.find? fun (u', _, _) => u' == uA).map (·.2.2)).getD (bhInitRegId sid)
        randRegIdB := randRegB
        bobRemoteRegId := ((bhDrvSessionInitPrin? sid).bind fun uA =>
          (w.prins.find? fun (u', _, _) => u' == uA).map (·.2.2)).getD (bhInitRegId sid)
        hdr1 := shiftHdrUp hdr0, origRegIdA := bhInitRegId sid, hdr0 := hdr0
        bobAcc := false, aliceAcked := false
      }, { sid := sid, u_resp := u0, hdr := hdr0, idB := bnd0.ikB,
           bobRemoteRegId := bhInitRegId sid }, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · unfold guardPromoteWkg
        dsimp only [bind, Option.bind]
        rw [hInv.w_sends, hs]
        dsimp only
        rw [hInv.w_bundles, hb]
        dsimp only
        rw [hFindPrin]
        dsimp only
        have hOpkW : (match bnd0.opkB? with
          | none => true
          | some (opkId, opkPk) =>
            w.opks.any fun ((u', j', o), pk) =>
              u' == u0 && j' == j0 && UInt32.ofNat o.val == opkId &&
                o.val == opkId.toNat && pk == opkPk) = true := by rw [hInv.w_opks]; exact hOpkOk
        change (if !(match bnd0.opkB? with
          | none => true
          | some (opkId, opkPk) =>
            w.opks.any fun ((u', j', o), pk) =>
              u' == u0 && j' == j0 && UInt32.ofNat o.val == opkId &&
                o.val == opkId.toNat && pk == opkPk) then none else _) = _
        rw [hOpkW]
        rfl
      · unfold bhShallowStepMirrorGuard
        rw [hInv.sL_drv]
        dsimp only [BHE2EDrvState.toModelDriverBase] at hs hb hPrinsAny hOpkOk ⊢
        rw [hs]
        dsimp only
        rw [hb]
        dsimp only
        rw [hPrinsAny, hOpkOk]
        rfl

private theorem ctl_startDR_step_inv {ctx : HopBCtx} (hKi : KiFreshKeys ctx.S ctx.ki) {usedOn usedStart : ℕ}
    {w : WkgState ctx.S} {sL : CliAdapterState ctx.S}
    {sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote}
    {σ σ₁ : BHE2EDrvState ctx.S ctx.ℓ} {log log₁ : List (BitVec 512)}
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ)
    (sid : SessionId ctx.S) (optIdx : Option ℕ)
    (hm : (optIdx, (σ₁, log₁)) ∈ support
      ((logDrvImpl ctx (.inr (.inl (.inr (.startDR sid))))).run (σ, log))) :
    σ₁.toModelDriverBase = σ.toModelDriverBase ∧
    MirrorKiInv σ₁.toModelDriverBase σ₁.st ∧ DrvSmReachInv ctx.C ctx.K σ₁ ∧
    DrvWirePartyInv σ₁ ∧ σ₁.insts.length = σ₁.instMeta.length ∧
    (optIdx = none → σ₁.insts = σ.insts ∧ σ₁.instMeta = σ.instMeta) ∧
    (∀ idx, optIdx = some idx →
      idx = σ.insts.length ∧
      ∃ hdr bnd uj d drvIm,
        bhE2EGuard σ sid = some (hdr, bnd, uj) ∧
        σ₁.insts = σ.insts ++ [d] ∧ σ₁.instMeta = σ.instMeta ++ [drvIm] ∧
        d.sid = sid ∧ d.hdr = hdr ∧ drvIm.bobAccepted = false ∧ drvIm.ikACorrAtAccept = false) := by
  rw [logDrvImpl_ctl, mem_support_map_hopB] at hm
  rcases hm with ⟨⟨o, σ'⟩, hcomp, hEq⟩
  dsimp only at hEq
  injection hEq with ho hPair
  injection hPair with hσ1 _
  subst ho hσ1
  have hReach' := drvSmReachInv_compositionLocalStart ctx.ki ctx.C ctx.K (some σ.b) hInv.reach sid hcomp
  have hWire' := drvWirePartyInv_compositionLocalStart ctx.ki ctx.C ctx.K (some σ.b) hInv.wire sid hcomp
  unfold compositionLocalStart at hcomp
  cases hG : bhE2EGuard σ sid with
  | none =>
    simp only [hG, support_pure, Set.mem_singleton_iff] at hcomp
    injection hcomp with ho hσ'
    subst ho hσ'
    exact ⟨rfl, hInv.mir, hInv.reach, hInv.wire, hInv.metaLen, fun _ => ⟨rfl, rfl⟩, fun _ h => nomatch h⟩
  | some tup =>
    rcases tup with ⟨hdr, bnd, ⟨u, j⟩⟩
    simp only [hG, mem_support_bind_iff] at hcomp
    rcases hcomp with ⟨⟨kr1, st1⟩, hki1, hcomp⟩
    have hMir1 : MirrorKiInv σ.toModelDriverBase st1 := by
      simpa [bhBaseMirror] using mirrorKiInv_bhBaseMirror hKi hInv.mir (.testSession sid) kr1 hki1
    cases kr1 with
    | drKeyResp dk =>
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hcomp
      rcases hcomp with ⟨⟨kr2, st2⟩, hki2, ac, -, hFin⟩
      have hMir2 : MirrorKiInv σ.toModelDriverBase st2 := by
        simpa [bhBaseMirror] using mirrorKiInv_bhBaseMirror hKi hMir1 (.revealSpkSk u j) kr2 hki2
      unfold bhE2EFinishStartSpk at hFin
      rw [show bhE2EGuard { σ with st := st2 } sid = some (hdr, bnd, (u, j)) from hG] at hFin
      cases kr2 with
      | spkSkResp spkSk =>
        dsimp only at hFin
        by_cases hLens : (dk.rootKey.length == 32 && dk.chainKey.length == 32 &&
            dk.pqrKey.length == 32 && spkSk.length == 32) = true
        · simp only [hLens, ↓reduceIte] at hFin
          injection hFin with ho hσ'
          subst ho hσ'
          refine ⟨rfl, hMir2, hReach', hWire', by simp [hInv.metaLen], (fun h => nomatch h),
            fun idx hIdx => ?_⟩
          injection hIdx with hIdxEq
          subst hIdxEq
          exact ⟨rfl, hdr, bnd, (u, j), _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · simp only [hLens, Bool.false_eq_true, ↓reduceIte] at hFin
          injection hFin with ho hσ'
          subst ho hσ'
          exact ⟨rfl, hMir2, hReach', hWire', hInv.metaLen, fun _ => ⟨rfl, rfl⟩, fun _ h => nomatch h⟩
      | _ =>
        dsimp only at hFin
        injection hFin with ho hσ'
        subst ho hσ'
        exact ⟨rfl, hMir2, hReach', hWire', hInv.metaLen, fun _ => ⟨rfl, rfl⟩, fun _ h => nomatch h⟩
    | _ =>
      simp only [support_pure, Set.mem_singleton_iff] at hcomp
      injection hcomp with ho hσ'
      subst ho hσ'
      exact ⟨rfl, hMir1, hReach', hWire', hInv.metaLen, fun _ => ⟨rfl, rfl⟩, fun _ h => nomatch h⟩

private theorem sm_step_preserves_inv {ctx : HopBCtx}
    {σ σ₁ : BHE2EDrvState ctx.S ctx.ℓ} {log log₁ : List (BitVec 512)}
    (hReach : DrvSmReachInv ctx.C ctx.K σ) (hWire : DrvWirePartyInv σ)
    (hMetaLen : σ.insts.length = σ.instMeta.length)
    (i : ℕ) (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ctx.ℓ) (BitVec 512) Bytes).Domain)
    {r : (CryptoGames.SM.spec (GhostState Bytes) (Plain ctx.ℓ) (BitVec 512) Bytes).Range sq}
    (hm : (r, (σ₁, log₁)) ∈ support ((logDrvImpl ctx (.inr (.inr ⟨i, sq⟩))).run (σ, log))) :
    σ₁.toModelDriverBase = σ.toModelDriverBase ∧ σ₁.st = σ.st ∧
    DrvSmReachInv ctx.C ctx.K σ₁ ∧ DrvWirePartyInv σ₁ ∧
    σ₁.insts.length = σ.insts.length ∧ σ₁.instMeta.length = σ.instMeta.length ∧
    (∀ j, j ≠ i → σ₁.insts[j]? = σ.insts[j]? ∧ σ₁.instMeta[j]? = σ.instMeta[j]?) ∧
    (∀ d drvIm, σ.insts[i]? = some d → σ.instMeta[i]? = some drvIm →
      ∃ d₁ drvIm₁, σ₁.insts[i]? = some d₁ ∧ σ₁.instMeta[i]? = some drvIm₁ ∧
        d₁.sid = d.sid ∧ d₁.hdr = d.hdr ∧
        (((!bhIsBobRecvSMQuery sq) = true ∨ drvIm.bobAccepted = true) →
          drvIm₁.ikACorrAtAccept = false → drvIm₁.bobAccepted = drvIm.bobAccepted) ∧
        (∀ c, sq = .inl (.inl (.inr (.B, c))) → bhDecodePreKeyMsgE c = none →
          drvIm₁.ikACorrAtAccept = false → drvIm₁.bobAccepted = drvIm.bobAccepted) ∧
        (∀ c, sq = .inl (.inr (.B, c)) → bhDecodePreKeyMsgE c = none →
          drvIm₁.ikACorrAtAccept = false → drvIm₁.bobAccepted = drvIm.bobAccepted) ∧
        (∀ c, sq = .inl (.inl (.inr (.B, c))) → drvIm.bobAccepted = false →
          drvIm₁.ikACorrAtAccept = false → drvIm₁.bobAccepted = bhIsBobAcceptSMResp sq r)) := by
  rw [logDrvImpl_sm, mem_support_map_hopB] at hm
  rcases hm with ⟨⟨⟨sr, σ'⟩, wLog⟩, hStep, hEq⟩
  have hStep' := mem_support_bhE2EStepLocalSm_of_coinLogged hStep
  have hrEq : bhUnpackSmResp sq sr = r := (Prod.mk.inj hEq).1
  have hσEq : σ' = σ₁ := (Prod.mk.inj (Prod.mk.inj hEq).2).1
  subst hσEq
  have hReach' := drvSmReachInv_bhE2EStepLocalSm ctx.C ctx.K ctx.qep ctx.decT ctx.encT hReach i sq hStep'
  have hWire' := drvWirePartyInv_bhE2EStepLocalSm ctx.C ctx.K ctx.qep ctx.decT ctx.encT hWire i sq hStep'
  let smPost (σx : BHE2EDrvState ctx.S ctx.ℓ) : Prop :=
    σx.toModelDriverBase = σ.toModelDriverBase ∧ σx.st = σ.st ∧
    DrvSmReachInv ctx.C ctx.K σx ∧ DrvWirePartyInv σx ∧
    σx.insts.length = σ.insts.length ∧ σx.instMeta.length = σ.instMeta.length ∧
    (∀ j, j ≠ i → σx.insts[j]? = σ.insts[j]? ∧ σx.instMeta[j]? = σ.instMeta[j]?) ∧
    (∀ d drvIm, σ.insts[i]? = some d → σ.instMeta[i]? = some drvIm →
      ∃ d₁ drvIm₁, σx.insts[i]? = some d₁ ∧ σx.instMeta[i]? = some drvIm₁ ∧
        d₁.sid = d.sid ∧ d₁.hdr = d.hdr ∧
        (((!bhIsBobRecvSMQuery sq) = true ∨ drvIm.bobAccepted = true) →
          drvIm₁.ikACorrAtAccept = false → drvIm₁.bobAccepted = drvIm.bobAccepted) ∧
        (∀ c, sq = .inl (.inl (.inr (.B, c))) → bhDecodePreKeyMsgE c = none →
          drvIm₁.ikACorrAtAccept = false → drvIm₁.bobAccepted = drvIm.bobAccepted) ∧
        (∀ c, sq = .inl (.inr (.B, c)) → bhDecodePreKeyMsgE c = none →
          drvIm₁.ikACorrAtAccept = false → drvIm₁.bobAccepted = drvIm.bobAccepted) ∧
        (∀ c, sq = .inl (.inl (.inr (.B, c))) → drvIm.bobAccepted = false →
          drvIm₁.ikACorrAtAccept = false → drvIm₁.bobAccepted = bhIsBobAcceptSMResp sq r))
  change smPost σ'
  have hSelf : (sr, σ') = ((none, none, none), σ) → smPost σ' := fun hP => by
    injection hP with hsr hσ
    subst hσ
    exact ⟨rfl, rfl, hReach', hWire', rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun d drvIm hd him =>
      ⟨d, drvIm, hd, him, rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
        fun c hsq hba _ => by subst hsq; rw [← hrEq, hsr]; simp [bhUnpackSmResp, bhIsBobAcceptSMResp, hba]⟩⟩
  unfold bhE2EStepLocalSm at hStep'
  by_cases hcl : !bhE2EDrvInstClean σ i
  · simp only [hcl, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hStep'
    exact hSelf hStep'
  · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hStep'
    cases hd0 : σ.insts[i]? with
    | none =>
      simp only [hd0, support_pure, Set.mem_singleton_iff] at hStep'
      exact hSelf hStep'
    | some d0 =>
      cases him0 : σ.instMeta[i]? with
      | none =>
        simp only [hd0, him0, support_pure, Set.mem_singleton_iff] at hStep'
        exact hSelf hStep'
      | some im0 =>
        have hiLt : i < σ.insts.length := (List.getElem?_eq_some_iff.mp hd0).1
        have hiLtM : i < σ.instMeta.length := hMetaLen ▸ hiLt
        simp only [hd0, him0] at hStep'
        by_cases hCorr : (!im0.bobAccepted && bhIsBobRecvSMQuery sq && bhE2EInstIkACorr σ d0) = true
        · simp only [hCorr, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hStep'
          injection hStep' with _ hσ
          subst hσ
          refine ⟨rfl, rfl, hReach', hWire', rfl, List.length_set,
            fun j hne => ⟨rfl, List.getElem?_set_ne hne.symm⟩, fun d drvIm hd him => ?_⟩
          rw [hd0] at hd
          injection hd with hdEq
          subst hdEq
          rw [him0] at him
          injection him with himEq
          subst himEq
          exact ⟨d0, { im0 with bobAccepted := true, ikACorrAtAccept := true },
            hd0, List.getElem?_set_self hiLtM, rfl, rfl,
            (fun _ hF => nomatch hF), (fun _ _ _ hF => nomatch hF),
            (fun _ _ _ hF => nomatch hF), (fun _ _ _ hF => nomatch hF)⟩
        · simp only [hCorr, Bool.false_eq_true, ↓reduceIte] at hStep'
          cases hgs : d0.gs with
          | none =>
            simp only [hgs, support_pure, Set.mem_singleton_iff] at hStep'
            exact hSelf hStep'
          | some gs =>
            have hStd : ∀ (q' : (CryptoGames.SM.spec (GhostState Bytes) (Plain ctx.ℓ) (BitVec 512) Bytes).Domain)
                (r' : (CryptoGames.SM.spec (GhostState Bytes) (Plain ctx.ℓ) (BitVec 512) Bytes).Range q')
                (gs' : GameState (GhostState Bytes) (Plain ctx.ℓ) Bytes),
                (sr, σ') = (bhPackSmResp q' r',
                  { σ with insts := σ.insts.set i { d0 with gs := some gs' },
                           instMeta := σ.instMeta.set i
                             (if !im0.bobAccepted && bhIsBobAcceptSMResp q' r' then
                                { im0 with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d0 }
                              else im0) }) →
                (bhIsBobRecvSMQuery q' = bhIsBobRecvSMQuery sq) →
                (∀ c, sq = .inl (.inl (.inr (.B, c))) → bhDecodePreKeyMsgE c = none → im0.bobAccepted = true) →
                (∀ c, sq = .inl (.inr (.B, c)) → bhDecodePreKeyMsgE c = none → im0.bobAccepted = true) →
                (∀ c, sq = .inl (.inl (.inr (.B, c))) → ∃ c', q' = .inl (.inl (.inr (.B, c')))) → smPost σ' := by
              intro q' r' gs' hP hBobQ hDlNone hIjNone hDlB
              injection hP with hsr hσ
              subst hσ
              refine ⟨rfl, rfl, hReach', hWire', List.length_set, List.length_set,
                fun j hne => ⟨List.getElem?_set_ne hne.symm, List.getElem?_set_ne hne.symm⟩,
                fun d drvIm hd him => ?_⟩
              rw [hd0] at hd
              injection hd with hdEq
              subst hdEq
              rw [him0] at him
              injection him with himEq
              subst himEq
              refine ⟨{ d0 with gs := some gs' }, _, List.getElem?_set_self hiLt,
                List.getElem?_set_self hiLtM, rfl, rfl, ?_, ?_, ?_, ?_⟩
              · intro hCond _
                rcases hCond with hNotBob | hAcc
                · have hAccF : bhIsBobAcceptSMResp q' r' = false := by
                    rw [← hBobQ] at hNotBob
                    rcases q' with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨p, _⟩) | ⟨p, _⟩) | _
                    · rfl
                    · rfl
                    · cases p <;> simp [bhIsBobRecvSMQuery, bhIsBobAcceptSMResp] at hNotBob ⊢
                    · cases p <;> simp [bhIsBobRecvSMQuery, bhIsBobAcceptSMResp] at hNotBob ⊢
                    · rfl
                  simp [hAccF]
                · simp [hAcc]
              · intro c hsq hNone _
                simp [hDlNone c hsq hNone]
              · intro c hsq hNone _
                simp [hIjNone c hsq hNone]
              · intro c hsq hba _
                obtain ⟨c', hq'⟩ := hDlB c hsq
                subst hsq hq'
                have hrUnp : r = r' := by
                  rw [← hrEq, hsr]
                  rfl
                subst hrUnp
                simp only [hba, Bool.not_false, Bool.true_and, bhIsBobAcceptSMResp]
                cases r with | none => simp [hba] | some rr => cases rr <;> simp [hba]
            rcases sq with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨p, c⟩) | ⟨p, c⟩) | _
            · simp only [hgs] at hStep'
              (simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hStep'; rcases hStep' with ⟨⟨r', gs'⟩, -, hEq2⟩; exact hStd _ r' gs' hEq2 rfl (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h))
            · simp only [hgs] at hStep'
              (simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hStep'; rcases hStep' with ⟨⟨r', gs'⟩, -, hEq2⟩; exact hStd _ r' gs' hEq2 rfl (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h))
            · cases p with
              | A =>
                simp only [hgs] at hStep'
                split_ifs at hStep'
                (simp only [support_pure, Set.mem_singleton_iff] at hStep'; exact hSelf hStep')
                (simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hStep'; rcases hStep' with ⟨⟨r', gs'⟩, -, hEq2⟩; exact hStd _ r' gs' hEq2 rfl (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h))
              | B =>
                simp only [hgs] at hStep'
                cases hba0 : im0.bobAccepted
                · simp only [hba0, Bool.not_false, ↓reduceIte] at hStep'
                  cases hdec : bhDecodePreKeyMsgE c with
                  | none =>
                    simp only [hdec] at hStep'
                    (simp only [support_pure, Set.mem_singleton_iff] at hStep'; exact hSelf hStep')
                  | some m =>
                    simp only [hdec] at hStep'
                    split_ifs at hStep'
                    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hStep'
                      rcases hStep' with ⟨⟨r', gs'⟩, -, hEq2⟩
                      refine hStd _ r' gs' (by simpa [hba0] using hEq2) rfl ?_ (fun _ h => nomatch h) (fun _ _ =>
                        ⟨m.inner, rfl⟩)
                      intro c' hsq hNone
                      injection hsq with h1'
                      injection h1' with h2'
                      injection h2' with h3'
                      injection h3' with _ hcEq
                      subst hcEq
                      rw [hdec] at hNone
                      cases hNone
                    · (simp only [support_pure, Set.mem_singleton_iff] at hStep'; exact hSelf hStep')
                · simp only [hba0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep'
                  cases hdec : bhDecodePreKeyMsgE c with
                  | none =>
                    simp only [hdec, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hStep'
                    rcases hStep' with ⟨⟨r', gs'⟩, -, hEq2⟩
                    exact hStd _ r' gs' (by simpa [hba0] using hEq2) rfl (fun _ _ _ => hba0) (fun _ h =>
                      nomatch h) (fun _ _ => ⟨c, rfl⟩)
                  | some m =>
                    simp only [hdec] at hStep'
                    split_ifs at hStep'
                    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hStep'
                      rcases hStep' with ⟨⟨r', gs'⟩, -, hEq2⟩
                      exact hStd _ r' gs' (by simpa [hba0] using hEq2) rfl (fun _ _ _ => hba0) (fun _ h =>
                        nomatch h) (fun _ _ => ⟨m.inner, rfl⟩)
                    · (simp only [support_pure, Set.mem_singleton_iff] at hStep'; exact hSelf hStep')
            · cases p with
              | A =>
                simp only [hgs] at hStep'
                split_ifs at hStep'
                (simp only [support_pure, Set.mem_singleton_iff] at hStep'; exact hSelf hStep')
                (simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hStep'; rcases hStep' with ⟨⟨r', gs'⟩, -, hEq2⟩; exact hStd _ r' gs' hEq2 rfl (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h))
              | B =>
                simp only [hgs] at hStep'
                cases hba0 : im0.bobAccepted
                · simp only [hba0, Bool.not_false, ↓reduceIte] at hStep'
                  (simp only [support_pure, Set.mem_singleton_iff] at hStep'; exact hSelf hStep')
                · simp only [hba0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep'
                  cases hdec : bhDecodePreKeyMsgE c with
                  | none =>
                    simp only [hdec, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hStep'
                    rcases hStep' with ⟨⟨r', gs'⟩, -, hEq2⟩
                    exact hStd _ r' gs' (by simpa [hba0] using hEq2) rfl (fun _ h => nomatch h) (fun _ _ _ =>
                      hba0) (fun _ h => nomatch h)
                  | some m =>
                    simp only [hdec] at hStep'
                    split_ifs at hStep'
                    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hStep'
                      rcases hStep' with ⟨⟨r', gs'⟩, -, hEq2⟩
                      exact hStd _ r' gs' (by simpa [hba0] using hEq2) rfl (fun _ h => nomatch h) (fun _ _ _ =>
                        hba0) (fun _ h => nomatch h)
                    · (simp only [support_pure, Set.mem_singleton_iff] at hStep'; exact hSelf hStep')
            · simp only [hgs] at hStep'
              (simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hStep'; rcases hStep' with ⟨⟨r', gs'⟩, -, hEq2⟩; exact hStd _ r' gs' hEq2 rfl (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h))

private theorem cr_rewrap_eq_e2eEncodeSessionRecord {S : Setup} {ℓ : ℕ} {C : Crypto} {K : MlKem}
    (im : WkgInstMeta) (instL : BHAdapterInstMeta S) (p : Party) (g : GhostState Bytes)
    (hReach : PartyReachInv C K g) (hParty : g.party = p) :
    let bs := bhBinStateOfParty instL g
    let x1 := match p with
      | .A => keygenExtrasA im.randRegIdA im.randRegIdB im.hdr1
      | .B => keygenExtrasB im.randRegIdB im.bobRemoteRegId im.hdr1
    { bs with bytes := rewrapSessionRecord x1 bs.bytes } =
      e2eEncodeSessionRecord (ℓ := ℓ)
        ((im.randRegIdA, (im.randRegIdB, (im.bobRemoteRegId, hdrV (ℓ := ℓ) im.hdr1))), g) := by
  dsimp only
  have hLoss := hReach.encodeSessionRecord_lossless im.randRegIdA im.randRegIdB im.bobRemoteRegId
    (hdrV (ℓ := ℓ) im.hdr1)
  rw [hdrOfV_hdrV] at hLoss
  rw [hLoss]
  unfold bhBinStateOfParty binStateOfUnderExtras
  dsimp only
  apply congrArg (fun b => BinState.mk g.party b (CryptoVerification.E2E.EpochGhost.ofGhost g))
  let x0 : RecordExtras := match g.party with | .A => bhInstExtrasA instL | .B => bhInstExtrasB instL
  let x1 : RecordExtras := match p with
    | .A => keygenExtrasA im.randRegIdA im.randRegIdB im.hdr1
    | .B => keygenExtrasB im.randRegIdB im.bobRemoteRegId im.hdr1
  have hBnd0 : (encodeRecordUnderExtras (fun _ => x0) g).length ≤ 708531 := by
    refine encodeRecordUnderExtras_length_le_708531 (fun _ => x0) g
      (hReach.reachableSessionRecordBounds (fun _ => x0) ?_ ?_)
    · dsimp only [x0]
      cases g.party <;> simp [bhInstExtrasA, bhInstExtrasB, PublicKey.serialize]
    · dsimp only [x0]
      cases g.party with
      | A =>
        intro k hk
        simp only [bhInstExtrasA, Option.mem_def, Option.some.injEq] at hk
        subst hk
        dsimp only [CryptoVerification.E2E.kyberKey]
        have hlen := (CryptoVerification.E2E.u8Vec SignalPqxdh.kyberCtLen instL.hdr.kemCt).2
        simp only [List.length_cons]
        change (CryptoVerification.E2E.u8Vec SignalPqxdh.kyberCtLen instL.hdr.kemCt).1.length + 1 ≤ 1569
        rw [hlen]
        decide
      | B =>
        intro k hk
        simp [bhInstExtrasB] at hk
  have hLenSt : (encStateUnderExtras x0 g.session).length < 2 ^ 64 := by
    have : (encStateUnderExtras x0 g.session).length ≤ (encodeRecordUnderExtras (fun _ => x0) g).length := by
      unfold encodeRecordUnderExtras CryptoVerification.E2E.msgField CryptoVerification.E2E.lenField
      simp only [List.length_append]
      omega
    omega
  change rewrapSessionRecord x1 (encodeRecordUnderExtras (fun _ => x0) g) = _
  rw [rewrapSessionRecord_encodeRecordUnderExtras x0 x1 g hLenSt]
  unfold encodeRecordUnderExtras
  apply congrArg (fun b => CryptoVerification.E2E.msgField 1 (some b))
  apply congrArg (fun x => encStateUnderExtras x g.session)
  change x1 = e2eRecordExtras im.randRegIdA im.randRegIdB im.bobRemoteRegId im.hdr1 g.party
  rw [hParty]
  cases p
  · unfold x1 keygenExtrasA e2eRecordExtras
    dsimp only [SignalPqxdh.kyberCtLen]
  · rfl

private theorem sm_step_ikACorr_false_of_after {ctx : HopBCtx} {σ σ₁ : BHE2EDrvState ctx.S ctx.ℓ}
    {log log₁ : List (BitVec 512)} {i : ℕ}
    {sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ctx.ℓ) (BitVec 512) Bytes).Domain}
    {r : (CryptoGames.SM.spec (GhostState Bytes) (Plain ctx.ℓ) (BitVec 512) Bytes).Range sq}
    {d : BHModelInst ctx.S ctx.ℓ} {drvIm drvIm₁ : ModelDriverInstanceMeta ctx.S}
    (hd : σ.insts[i]? = some d) (him : σ.instMeta[i]? = some drvIm)
    (him₁ : σ₁.instMeta[i]? = some drvIm₁) (hik₁ : drvIm₁.ikACorrAtAccept = false)
    (hm : (r, (σ₁, log₁)) ∈ support ((logDrvImpl ctx (.inr (.inr ⟨i, sq⟩))).run (σ, log))) :
    drvIm.ikACorrAtAccept = false := by
  by_contra hik0
  have hNotClean : bhE2EDrvInstClean σ i = false := by
    unfold bhE2EDrvInstClean
    cases h0 : drvIm.ikACorrAtAccept
    · exact absurd h0 hik0
    · simp [hd, him, h0]
  rw [logDrvImpl_sm_unclean hNotClean sq] at hm
  simp only [support_pure, Set.mem_singleton_iff] at hm
  injection hm with _ hPair
  injection hPair with hσEq _
  subst hσEq
  rw [him] at him₁
  injection him₁ with himEq
  rw [← himEq] at hik₁
  exact hik0 hik₁

private theorem hopBInv_after_sm_same {ctx : HopBCtx} {usedOn usedStart : ℕ}
    {w : WkgState ctx.S} {sL : CliAdapterState ctx.S}
    {sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote}
    {σ σ₁ : BHE2EDrvState ctx.S ctx.ℓ} {log log₁ : List (BitVec 512)}
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ) (i : ℕ)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ctx.ℓ) (BitVec 512) Bytes).Domain)
    {r : (CryptoGames.SM.spec (GhostState Bytes) (Plain ctx.ℓ) (BitVec 512) Bytes).Range sq}
    (hm : (r, (σ₁, log₁)) ∈ support ((logDrvImpl ctx (.inr (.inr ⟨i, sq⟩))).run (σ, log)))
    (hSafe : (!bhIsBobRecvSMQuery sq) = true ∨
      (∀ im, w.insts i = some im → im.bobAcc = true) ∨
      (∃ c, sq = .inl (.inl (.inr (.B, c))) ∧ bhDecodePreKeyMsgE c = none) ∨
      (∃ c, sq = .inl (.inr (.B, c)) ∧ bhDecodePreKeyMsgE c = none)) :
    HopBInv ctx usedOn usedStart w sL sR σ₁ := by
  obtain ⟨hBase, hSt, hReach', hWire', hLenI, hLenM, hNe, hAtI⟩ :=
    sm_step_preserves_inv hInv.reach hInv.wire hInv.metaLen i sq hm
  refine
    { mir := hBase ▸ hSt ▸ hInv.mir, reach := hReach', wire := hWire'
      metaLen := by
        have := hInv.metaLen
        omega
      lens := by
        rw [hBase]
        exact hInv.lens
      instsLen := by
        have := hInv.instsLen
        omega
      sL_drv := by
        rw [hBase]
        exact hInv.sL_drv
      w_prins := by
        rw [hBase]
        exact hInv.w_prins
      w_bundles := by
        rw [hBase]
        exact hInv.w_bundles
      w_opks := by
        rw [hBase]
        exact hInv.w_opks
      w_sends := by
        rw [hBase]
        exact hInv.w_sends
      sR_prins := hInv.sR_prins, sR_bundles := hInv.sR_bundles
      sR_opks := hInv.sR_opks, sR_sends := hInv.sR_sends
      inst_ge := hInv.inst_ge, inst_sync := fun j => ?_ }
  by_cases hji : j = i
  · subst hji
    rcases hInv.inst_sync j with ⟨hw, hsL, hsR, hsRo, hd, hAckL, hAckR⟩ |
        ⟨im, instL, d, drvIm, hw, hsL, hsR, hsRo, hd, him,
        hhL, hhd, hrL, hrd, hh1, haL, hAckL, hAckR, hbL, hBob⟩
    · refine Or.inl ⟨hw, hsL, hsR, hsRo, ?_, hAckL, hAckR⟩
      have hge : σ.insts.length ≤ j := List.getElem?_eq_none_iff.mp hd
      exact List.getElem?_eq_none (by omega)
    · obtain ⟨d₁, drvIm₁, hd₁, him₁, hSidEq, hHdrEq, hNotBob, hDlNone, hIjNone, _⟩ := hAtI d drvIm hd him
      refine Or.inr ⟨im, instL, d₁, drvIm₁, hw, hsL, hsR, hsRo, hd₁, him₁,
        hhL, hHdrEq.trans hhd, hrL, by rw [hSidEq]; exact hrd, hh1, haL, hAckL, hAckR, hbL, ?_⟩
      intro hik₁
      have hik0 := sm_step_ikACorr_false_of_after hd him him₁ hik₁ hm
      have hEqBob : drvIm₁.bobAccepted = drvIm.bobAccepted := by
        rcases hSafe with hNB | hAcc | ⟨c, hsq, hDec⟩ | ⟨c, hsq, hDec⟩
        · exact hNotBob (Or.inl hNB) hik₁
        · exact hNotBob (Or.inr ((hBob hik0).symm.trans (hAcc im hw))) hik₁
        · exact hDlNone c hsq hDec hik₁
        · exact hIjNone c hsq hDec hik₁
      rw [hEqBob]
      exact hBob hik0
  · obtain ⟨hI, hM⟩ := hNe j hji
    rcases hInv.inst_sync j with hNone | ⟨im, instL, d, drvIm, rest⟩
    · exact Or.inl ⟨hNone.1, hNone.2.1, hNone.2.2.1, hNone.2.2.2.1,
        hI.trans hNone.2.2.2.2.1, hNone.2.2.2.2.2.1, hNone.2.2.2.2.2.2⟩
    · exact Or.inr ⟨im, instL, d, drvIm, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1,
        hI.trans rest.2.2.2.2.1, hM.trans rest.2.2.2.2.2.1, rest.2.2.2.2.2.2⟩

private theorem hopBInv_after_sm_alice_ack {ctx : HopBCtx} {usedOn usedStart : ℕ}
    {w : WkgState ctx.S} {sL : CliAdapterState ctx.S}
    {sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote}
    {σ σ₁ : BHE2EDrvState ctx.S ctx.ℓ} {log log₁ : List (BitVec 512)}
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ)
    {i : ℕ} {im : WkgInstMeta} (hwi : w.insts i = some im)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ctx.ℓ) (BitVec 512) Bytes).Domain)
    (hNotBob : (!bhIsBobRecvSMQuery sq) = true)
    {r : (CryptoGames.SM.spec (GhostState Bytes) (Plain ctx.ℓ) (BitVec 512) Bytes).Range sq}
    (hm : (r, (σ₁, log₁)) ∈ support ((logDrvImpl ctx (.inr (.inr ⟨i, sq⟩))).run (σ, log))) :
    HopBInv ctx usedOn usedStart
      { w with insts := fun j => if j = i then some { im with aliceAcked := true } else w.insts j }
      (sL.1, ((fun j => if j = i then true else sL.2.1 j), sL.2.2))
      (sR.1, ((fun j => if j = i then true else sR.2.1 j), sR.2.2)) σ₁ := by
  have hSame := hopBInv_after_sm_same hInv i sq hm (Or.inl hNotBob)
  have hiLt : i < usedStart := by
    by_contra hge
    have hnone := (hSame.inst_ge i (Nat.le_of_not_lt hge)).1
    rw [hwi] at hnone
    cases hnone
  refine
    { mir := hSame.mir, reach := hSame.reach, wire := hSame.wire, metaLen := hSame.metaLen
      lens := hSame.lens, instsLen := hSame.instsLen, sL_drv := hSame.sL_drv
      w_prins := hSame.w_prins, w_bundles := hSame.w_bundles, w_opks := hSame.w_opks
      w_sends := hSame.w_sends, sR_prins := hSame.sR_prins, sR_bundles := hSame.sR_bundles
      sR_opks := hSame.sR_opks, sR_sends := hSame.sR_sends
      inst_ge := fun j hj => by
        have hne : j ≠ i := (by omega)
        simpa [hne] using hSame.inst_ge j hj
      inst_sync := fun j => ?_ }
  by_cases hji : j = i
  · subst hji
    rcases hSame.inst_sync j with hNone | ⟨im0, instL, d, drvIm, hw, hsL, hsR, hsRo, hd, him,
        hhL, hhd, hrL, hrd, hh1, haL, hAckL, hAckR, hbL, hBob⟩
    · rw [hwi] at hNone
      cases hNone.1
    · rw [hwi] at hw
      injection hw with hEq
      subst hEq
      exact Or.inr ⟨{ im with aliceAcked := true }, instL, d, drvIm, by simp, hsL,
        by simpa [wkgMetaToR] using hsR, by simpa [wkgMetaToOrig] using hsRo,
        hd, him, hhL, hhd, hrL, hrd, hh1, haL, by simp, by simp, hbL, hBob⟩
  · simpa [hji] using hSame.inst_sync j

private theorem hopBInv_after_sm_bob_preacc {ctx : HopBCtx} {usedOn usedStart : ℕ}
    {w : WkgState ctx.S} {sL : CliAdapterState ctx.S}
    {sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote}
    {σ σ₁ : BHE2EDrvState ctx.S ctx.ℓ} {log log₁ : List (BitVec 512)}
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ)
    {i : ℕ} {im : WkgInstMeta} {instL : BHAdapterInstMeta ctx.S}
    (hwi : w.insts i = some im) (hsLi : sL.1 i = some instL) (hBobF : im.bobAcc = false)
    (c0 : Bytes) (mRegId : BitVec 32) {optRr : Option (RecvResult (Plain ctx.ℓ))}
    (hm : (optRr, (σ₁, log₁)) ∈ support
      ((logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inl (.inr (.B, c0)))⟩))).run (σ, log))) :
    let w' := match optRr with
      | some (.accepted _ _ _) =>
          { w with insts := fun j => if j =
            i then some { im with bobRemoteRegId := mRegId, bobAcc := true } else w.insts j }
      | _ => w
    let sL' := bhShallowBobUpdate sL i instL c0 optRr
    let sR' := match optRr with
      | some (.accepted _ _ _) =>
          ((fun j => if j = i then some (wkgMetaToR (ℓ :=
            ctx.ℓ) { im with bobRemoteRegId := mRegId, bobAcc := true }) else sR.1 j), sR.2)
      | _ => sR
    HopBInv ctx usedOn usedStart w' sL' sR' σ₁ := by
  obtain ⟨hBase, hSt, hReach', hWire', hLenI, hLenM, hNe, hAtI⟩ :=
    sm_step_preserves_inv hInv.reach hInv.wire hInv.metaLen i (.inl (.inl (.inr (.B, c0)))) hm
  have hiLt : i < usedStart := by
    by_contra hge
    have hnone := (hInv.inst_ge i (Nat.le_of_not_lt hge)).1
    rw [hwi] at hnone
    cases hnone
  have hStep : ∀ (im' : WkgInstMeta) (instL' : BHAdapterInstMeta ctx.S),
      instL'.hdr = im'.hdr0 → bhInitRegId instL'.sid = im'.origRegIdA →
      im'.hdr0 = im.hdr0 → im'.origRegIdA = im.origRegIdA →
      im'.hdr1 = im.hdr1 → im'.aliceAcked = im.aliceAcked →
      instL'.aliceAcked = false → instL'.bobAccepted = im'.bobAcc →
      im'.bobAcc = bhIsBobAcceptSMResp (St := GhostState Bytes) (PQC := BitVec 512)
        (.inl (.inl (.inr (.B, c0)))) optRr →
      HopBInv ctx usedOn usedStart
        { w with insts := fun j => if j = i then some im' else w.insts j }
        ((fun j => if j = i then some instL' else sL.1 j), sL.2)
        ((fun j => if j = i then some (wkgMetaToR (ℓ := ctx.ℓ) im') else sR.1 j), sR.2) σ₁ := by
    intro im' instL' hHdr' hReg' hHdr0' hOrig' hHdr1' hAck' hAckL' hBobL' hBobMatch
    refine
      { mir := hBase ▸ hSt ▸ hInv.mir, reach := hReach', wire := hWire'
        metaLen := by
          have := hInv.metaLen
          omega
        lens := by
          rw [hBase]
          exact hInv.lens
        instsLen := by
          have := hInv.instsLen
          omega
        sL_drv := by
          rw [hBase]
          exact hInv.sL_drv
        w_prins := by
          rw [hBase]
          exact hInv.w_prins, w_bundles := by
            rw [hBase]
            exact hInv.w_bundles
        w_opks := by
          rw [hBase]
          exact hInv.w_opks, w_sends := by
            rw [hBase]
            exact hInv.w_sends
        sR_prins := hInv.sR_prins, sR_bundles := hInv.sR_bundles, sR_opks := hInv.sR_opks
        sR_sends := hInv.sR_sends
        inst_ge := fun j hj => by
          have hne : j ≠ i := (by omega)
          simpa [hne] using hInv.inst_ge j hj
        inst_sync := fun j => ?_ }
    by_cases hji : j = i
    · subst hji
      rcases hInv.inst_sync j with hNone | ⟨im0, instL0, d, drvIm, hw, hsL, hsR, hsRo, hd, him,
          hhL, hhd, hrL, hrd, hh1, haL, hAckL, hAckR, hbL, hBob⟩
      · rw [hwi] at hNone
        cases hNone.1
      · rw [hwi] at hw
        injection hw with hEq
        subst hEq
        obtain ⟨d₁, drvIm₁, hd₁, him₁, hSidEq, hHdrEq, _, _, _, hPreAcc⟩ := hAtI d drvIm hd him
        refine Or.inr ⟨im', instL', d₁, drvIm₁, by simp, by simp, by simp,
          by simpa [wkgMetaToOrig, hOrig', hHdr0'] using hsRo,
          hd₁, him₁, hHdr', hHdrEq.trans (hhd.trans hHdr0'.symm),
          hReg', by rw [hSidEq, hrd, hOrig'], by rw [hHdr1', hh1, hHdr0'], hAckL',
          hAckL.trans hAck'.symm, hAckR.trans hAck'.symm, hBobL', fun hik₁ => ?_⟩
        have hik0 := sm_step_ikACorr_false_of_after hd him him₁ hik₁ hm
        rw [hPreAcc c0 rfl ((hBob hik0).symm.trans hBobF) hik₁, hBobMatch]
    · obtain ⟨hI, hM⟩ := hNe j hji
      rcases hInv.inst_sync j with hNone | ⟨im0, instL0, d, drvIm, rest⟩
      · exact Or.inl ⟨by simp [hji, hNone.1], by simp [hji, hNone.2.1], by simp [hji, hNone.2.2.1],
          hNone.2.2.2.1, hI.trans hNone.2.2.2.2.1, hNone.2.2.2.2.2.1, hNone.2.2.2.2.2.2⟩
      · exact Or.inr ⟨im0, instL0, d, drvIm, by simp [hji, rest.1], by simp [hji, rest.2.1],
          by simp [hji, rest.2.2.1], rest.2.2.2.1, hI.trans rest.2.2.2.2.1,
          hM.trans rest.2.2.2.2.2.1, rest.2.2.2.2.2.2⟩
  rcases hInv.inst_sync i with hNone | ⟨im0, instL0, d, drvIm, hw, hsL, hsR, _, _, _,
      hhL, _, hrL, _, _, haL, _, _, hbL, _⟩
  · rw [hwi] at hNone
    cases hNone.1
  · rw [hwi] at hw
    injection hw with hEq
    subst hEq
    rw [hsLi] at hsL
    injection hsL with hEqL
    subst hEqL
    have hUnchanged : ∀ (hNotAcc : im.bobAcc = bhIsBobAcceptSMResp (St := GhostState Bytes)
        (PQC := BitVec 512) (.inl (.inl (.inr (.B, c0)))) optRr),
        HopBInv ctx usedOn usedStart w sL sR σ₁ := fun hNotAcc => by
      have h := hStep im instL hhL hrL rfl rfl rfl rfl haL hbL hNotAcc
      have hwEq : { w with insts := fun j => if j = i then some im else w.insts j } = w := by
        cases w
        congr 1
        funext j
        by_cases hj : j = i <;> simp_all
      have hsLEq : ((fun j => if j = i then some instL else sL.1 j), sL.2) = sL := by
        refine Prod.ext ?_ rfl
        funext j
        by_cases hj : j = i <;> simp_all
      have hsREq : ((fun j => if j = i then some (wkgMetaToR (ℓ := ctx.ℓ) im) else sR.1 j), sR.2) = sR := by
        refine Prod.ext ?_ rfl
        funext j
        by_cases hj : j = i <;> simp_all
      rwa [hwEq, hsLEq, hsREq] at h
    cases optRr with
    | none => exact hUnchanged hBobF
    | some rr =>
      cases rr with
      | rejected => exact hUnchanged hBobF
      | accepted t k m =>
        dsimp only [bhShallowBobUpdate]
        exact hStep { im with bobRemoteRegId := mRegId, bobAcc := true }
          (bhShallowUpdateInstMeta instL false true c0).2 hhL hrL rfl rfl rfl rfl
          (by simp [bhShallowUpdateInstMeta, haL]) (by simp [bhShallowUpdateInstMeta]) rfl

private theorem hopBInv_after_bob_discard {ctx : HopBCtx} {usedOn usedStart : ℕ}
    {w : WkgState ctx.S} {sL : CliAdapterState ctx.S}
    {sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote} {σ : BHE2EDrvState ctx.S ctx.ℓ}
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ) (i : ℕ) :
    let σ' :=
      if !bhE2EDrvInstClean σ i then σ
      else match σ.insts[i]?, σ.instMeta[i]? with
        | some d, some im =>
          if !im.bobAccepted && bhE2EInstIkACorr σ d then
            { σ with instMeta := σ.instMeta.set i { im with bobAccepted := true, ikACorrAtAccept := true } }
          else σ
        | _, _ => σ
    HopBInv ctx usedOn usedStart w sL sR σ' := by
  dsimp only
  by_cases hcl : (!bhE2EDrvInstClean σ i) = true
  · simp only [hcl, ↓reduceIte]
    exact hInv
  · simp only [hcl, Bool.false_eq_true, ↓reduceIte]
    cases hd : σ.insts[i]? with
    | none => exact hInv
    | some d =>
      cases him : σ.instMeta[i]? with
      | none => exact hInv
      | some drvIm =>
        by_cases hc : (!drvIm.bobAccepted && bhE2EInstIkACorr σ d) = true
        · simp only [hc, ↓reduceIte]
          have hiLtM : i < σ.instMeta.length := (List.getElem?_eq_some_iff.mp him).1
          refine
            { mir := hInv.mir, reach := hInv.reach, wire := hInv.wire
              metaLen := by simp [hInv.metaLen], lens := hInv.lens, instsLen := hInv.instsLen
              sL_drv := hInv.sL_drv, w_prins := hInv.w_prins, w_bundles := hInv.w_bundles
              w_opks := hInv.w_opks, w_sends := hInv.w_sends, sR_prins := hInv.sR_prins
              sR_bundles := hInv.sR_bundles, sR_opks := hInv.sR_opks, sR_sends := hInv.sR_sends
              inst_ge := hInv.inst_ge, inst_sync := fun j => ?_ }
          by_cases hji : j = i
          · subst hji
            rcases hInv.inst_sync j with hNone | ⟨im0, instL, d0, drvIm0, hw, hsL, hsR, hsRo,
                hd0, him0, hhL, hhd, hrL, hrd, hh1, haL, hAckL, hAckR, hbL, _⟩
            · rw [hd] at hNone
              cases hNone.2.2.2.2.1
            · exact Or.inr ⟨im0, instL, d0, { drvIm with bobAccepted := true, ikACorrAtAccept := true },
                hw, hsL, hsR, hsRo, hd0, List.getElem?_set_self hiLtM, hhL, hhd, hrL, hrd, hh1,
                haL, hAckL, hAckR, hbL, fun hF => nomatch hF⟩
          · rcases hInv.inst_sync j with hNone | ⟨im0, instL, d0, drvIm0, rest⟩
            · exact Or.inl hNone
            · exact Or.inr ⟨im0, instL, d0, drvIm0, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1,
                rest.2.2.2.2.1, (List.getElem?_set_ne (Ne.symm hji)).trans rest.2.2.2.2.2.1,
                rest.2.2.2.2.2.2⟩
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          exact hInv

private def runHopBL (ctx : HopBCtx) (qStart : ℕ) {α : Type}
    (oa : OracleComp (cliGameSpec ctx.S ctx.ℓ (BitVec 512)) α)
    (w : WkgState ctx.S) (sL : CliAdapterState ctx.S)
    (σ : BHE2EDrvState ctx.S ctx.ℓ) (log : List (BitVec 512)) :
    ProbComp (α × LogDrvState ctx.S ctx.ℓ) :=
  (fun x => (x.1.1.1, x.2)) <$>
    (simulateQ (logDrvImpl ctx)
      ((simulateQ (bhShallowAdapterImpl ctx.S ctx.ℓ (BitVec 512))
        (simulateQ reassocImpl ((simulateQ (wkgHandle ctx.S ctx.ℓ qStart) oa).run w))).run sL)).run
      (σ, log)

private def runHopBR (ctx : HopBCtx) (b : QueryBudget) (qStart : ℕ) {α : Type}
    (oa : OracleComp (cliGameSpec ctx.S ctx.ℓ (BitVec 512)) α)
    (sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote)
    (σ : BHE2EDrvState ctx.S ctx.ℓ) (log : List (BitVec 512)) :
    ProbComp (α × LogDrvState ctx.S ctx.ℓ) :=
  (fun x => (x.1.1, x.2)) <$>
    (simulateQ (logDrvImpl ctx)
      ((simulateQ (handlerImpl (C := e2eBhAdapterCodec ctx.S ctx.ℓ) (I := e2eBhAdapterIface ctx.S ctx.ℓ)
        (cliAdapterHop1KeygenHandle ctx.S ctx.ℓ b qStart ctx.decT ctx.encT))
        (simulateQ reassocImpl oa)).run sR)).run (σ, log)

private abbrev HopBStepEq (ctx : HopBCtx) (b : QueryBudget) (qStart : ℕ) {β : Type}
    (w : WkgState ctx.S) (sL : CliAdapterState ctx.S)
    (sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote)
    (σ : BHE2EDrvState ctx.S ctx.ℓ) (log : List (BitVec 512))
    (q : (cliGameSpec ctx.S ctx.ℓ (BitVec 512)).Domain)
    (contL : (cliGameSpec ctx.S ctx.ℓ (BitVec 512)).Range q → WkgState ctx.S →
      CliAdapterState ctx.S → BHE2EDrvState ctx.S ctx.ℓ → List (BitVec 512) → ProbComp β)
    (contR : (cliGameSpec ctx.S ctx.ℓ (BitVec 512)).Range q →
      (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote → BHE2EDrvState ctx.S ctx.ℓ →
      List (BitVec 512) → ProbComp β) : Prop :=
  ((simulateQ (logDrvImpl ctx)
    ((simulateQ (bhShallowAdapterImpl ctx.S ctx.ℓ (BitVec 512))
      (simulateQ reassocImpl ((wkgHandle ctx.S ctx.ℓ qStart q).run w))).run sL)).run
    (σ, log) >>= fun x => contL x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2) =ᵈ
  ((simulateQ (logDrvImpl ctx)
    ((simulateQ (handlerImpl (C := e2eBhAdapterCodec ctx.S ctx.ℓ) (I := e2eBhAdapterIface ctx.S ctx.ℓ)
      (cliAdapterHop1KeygenHandle ctx.S ctx.ℓ b qStart ctx.decT ctx.encT))
      (reassocImpl q)).run sR)).run
    (σ, log) >>= fun x => contR x.1.1 x.1.2 x.2.1 x.2.2)

private theorem runHopBL_query_bind {ctx : HopBCtx} {qStart : ℕ} {α : Type}
    (q : (cliGameSpec ctx.S ctx.ℓ (BitVec 512)).Domain)
    (k : (cliGameSpec ctx.S ctx.ℓ (BitVec 512)).Range q →
      OracleComp (cliGameSpec ctx.S ctx.ℓ (BitVec 512)) α)
    (w : WkgState ctx.S) (sL : CliAdapterState ctx.S)
    (σ : BHE2EDrvState ctx.S ctx.ℓ) (log : List (BitVec 512)) :
    runHopBL ctx qStart
      ((liftM (OracleSpec.query q) : OracleComp (cliGameSpec ctx.S ctx.ℓ (BitVec 512)) _) >>= k)
      w sL σ log =
      (simulateQ (logDrvImpl ctx)
        ((simulateQ (bhShallowAdapterImpl ctx.S ctx.ℓ (BitVec 512))
          (simulateQ reassocImpl ((wkgHandle ctx.S ctx.ℓ qStart q).run w))).run sL)).run (σ, log) >>=
      fun x => runHopBL ctx qStart (k x.1.1.1) x.1.1.2 x.1.2 x.2.1 x.2.2 := by
  unfold runHopBL
  rw [simulateQ_query_bind]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, monadLift_self,
    StateT.run_bind, simulateQ_bind, map_bind]

private theorem runHopBR_query_bind {ctx : HopBCtx} {b : QueryBudget} {qStart : ℕ} {α : Type}
    (q : (cliGameSpec ctx.S ctx.ℓ (BitVec 512)).Domain)
    (k : (cliGameSpec ctx.S ctx.ℓ (BitVec 512)).Range q →
      OracleComp (cliGameSpec ctx.S ctx.ℓ (BitVec 512)) α)
    (sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote)
    (σ : BHE2EDrvState ctx.S ctx.ℓ) (log : List (BitVec 512)) :
    runHopBR ctx b qStart
      ((liftM (OracleSpec.query q) : OracleComp (cliGameSpec ctx.S ctx.ℓ (BitVec 512)) _) >>= k)
      sR σ log =
      (simulateQ (logDrvImpl ctx)
        ((simulateQ (handlerImpl (C := e2eBhAdapterCodec ctx.S ctx.ℓ) (I := e2eBhAdapterIface ctx.S ctx.ℓ)
          (cliAdapterHop1KeygenHandle ctx.S ctx.ℓ b qStart ctx.decT ctx.encT))
          (reassocImpl q)).run sR)).run (σ, log) >>=
      fun x => runHopBR ctx b qStart (k x.1.1) x.1.2 x.2.1 x.2.2 := by
  unfold runHopBR
  rw [simulateQ_query_bind]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, monadLift_self,
    simulateQ_bind, StateT.run_bind, map_bind]

private theorem sim_logDrv_query {ctx : HopBCtx} (q : (unifSpec + bhTargetGameSpec ctx.S ctx.ℓ (BitVec 512)).Domain)
    (σ : BHE2EDrvState ctx.S ctx.ℓ) (log : List (BitVec 512)) :
    (simulateQ (logDrvImpl ctx)
      (liftM (OracleSpec.query (spec := unifSpec + bhTargetGameSpec ctx.S ctx.ℓ (BitVec 512)) q))).run
      (σ, log) = (logDrvImpl ctx q).run (σ, log) := by
  rw [simulateQ_query]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]

private theorem sim_logDrv_bhShallowQueryTarget {ctx : HopBCtx}
    (q : (bhTargetGameSpec ctx.S ctx.ℓ (BitVec 512)).Domain)
    (σ : BHE2EDrvState ctx.S ctx.ℓ) (log : List (BitVec 512)) :
    (simulateQ (logDrvImpl ctx)
      (bhShallowQueryTarget (S := ctx.S) (ℓ := ctx.ℓ) (PQC := BitVec 512) q)).run (σ, log) =
    (logDrvImpl ctx (.inr q)).run (σ, log) := by
  unfold bhShallowQueryTarget
  rw [simulateQ_query]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]

private theorem sim_bhL_game_query {ctx : HopBCtx} (t : (bhGameSpec ctx.S ctx.ℓ (BitVec 512)).Domain)
    (sL : CliAdapterState ctx.S) (σ : BHE2EDrvState ctx.S ctx.ℓ) (log : List (BitVec 512)) :
    (simulateQ (logDrvImpl ctx)
      ((simulateQ (bhShallowAdapterImpl ctx.S ctx.ℓ (BitVec 512))
        (query (spec := unifSpec + bhGameSpec ctx.S ctx.ℓ (BitVec 512)) (.inr t))).run sL)).run
      (σ, log) =
    (simulateQ (logDrvImpl ctx) (bhShallowAdapterGameStep t sL)).run (σ, log) := by
  rw [simulateQ_query_hopB]
  rfl

private theorem sim_reassoc_query {S : Setup} {ℓ : ℕ}
    (q : (cliGameSpec S ℓ (BitVec 512)).Domain) :
    simulateQ reassocImpl (query (spec := cliGameSpec S ℓ (BitVec 512)) q) = reassocImpl q :=
  simulateQ_query_hopB reassocImpl q

private theorem sim_handlerR_game_query {ctx : HopBCtx} {b : QueryBudget} {qStart : ℕ}
    (t : (bhGameSpec ctx.S ctx.ℓ (BitVec 512)).Domain)
    (sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote)
    (σ : BHE2EDrvState ctx.S ctx.ℓ) (log : List (BitVec 512)) :
    (simulateQ (logDrvImpl ctx)
      ((simulateQ (handlerImpl (C := e2eBhAdapterCodec ctx.S ctx.ℓ) (I := e2eBhAdapterIface ctx.S ctx.ℓ)
        (cliAdapterHop1KeygenHandle ctx.S ctx.ℓ b qStart ctx.decT ctx.encT))
        (query (spec := unifSpec + bhGameSpec ctx.S ctx.ℓ (BitVec 512)) (.inr t))).run sR)).run
      (σ, log) =
    (fun x => (((e2eBhAdapterCodec ctx.S ctx.ℓ).rdec t x.1.1, x.1.2), x.2)) <$>
      (simulateQ (logDrvImpl ctx)
        ((cliAdapterHop1KeygenHandle ctx.S ctx.ℓ b qStart ctx.decT ctx.encT).eval
          (.cons sR (.cons ((e2eBhAdapterCodec ctx.S ctx.ℓ).qenc t) .nil)))).run (σ, log) := by
  rw [simulateQ_query_hopB]
  simp only [handlerImpl, StateT.run_mk, simulateQ_bind, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def]

private theorem comp_eval_ret {Sg : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops Sg}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface Sg T}
    {Γ : List (Ty Sg)} {t : Ty Sg} (e : Expr O Γ t) (ρ : Env Γ) :
    (Comp.ret (I := I) e).eval ρ = pure (e.eval ρ) := rfl
private theorem comp_eval_bind {Sg : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops Sg}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface Sg T}
    {Γ : List (Ty Sg)} {t u : Ty Sg} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u) (ρ : Env Γ) :
    (Comp.bind c k).eval ρ = (c.eval ρ >>= fun x => k.eval (.cons x ρ)) := rfl
private theorem comp_eval_ite {Sg : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops Sg}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface Sg T}
    {Γ : List (Ty Sg)} {t : Ty Sg} (b : Expr O Γ .bool) (c d : Comp O I Γ t) (ρ : Env Γ) :
    (Comp.ite b c d).eval ρ = (if b.eval ρ then c.eval ρ else d.eval ρ) := rfl
private theorem comp_eval_caseOpt {Sg : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops Sg}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface Sg T}
    {Γ : List (Ty Sg)} {t u : Ty Sg} (e : Expr O Γ (.opt t))
    (n : Comp O I Γ u) (s : Comp O I (t :: Γ) u) (ρ : Env Γ) :
    (Comp.caseOpt e n s).eval ρ =
      (match e.eval ρ with | none => n.eval ρ | some x => s.eval (.cons x ρ)) := rfl
private theorem comp_eval_caseSum {Sg : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops Sg}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface Sg T}
    {Γ : List (Ty Sg)} {t u v : Ty Sg} (e : Expr O Γ (.sum t u))
    (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v) (ρ : Env Γ) :
    (Comp.caseSum e l r).eval ρ =
      (match e.eval ρ with | .inl x => l.eval (.cons x ρ) | .inr y => r.eval (.cons y ρ)) := rfl
private theorem comp_eval_sample {Sg : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops Sg}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface Sg T}
    {Γ : List (Ty Sg)} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s)) (ρ : Env Γ) :
    (Comp.sample (O := O) (I := I) s e).eval ρ = I.liftP (I.smp.samp s (e.eval ρ)) := rfl

section CompQueryLemmas

private theorem sim_logDrv_compQuery_ki {ctx : HopBCtx} {Γ : List (Ty (e2eSig ctx.ℓ))}
    (e : Expr (e2eAdapterOps ctx.ℓ ctx.decT ctx.encT) Γ (keyIndQT ctx.S))
    (ρ : Env Γ) (kq : KeyIndQuery ctx.S) (he : e.eval ρ = keyIndQenc (ℓ := ctx.ℓ) kq)
    (σ : BHE2EDrvState ctx.S ctx.ℓ) (log : List (BitVec 512)) :
    (simulateQ (logDrvImpl ctx)
      ((Comp.query (O := e2eAdapterOps ctx.ℓ ctx.decT ctx.encT) (I := e2eBhAdapterIface ctx.S ctx.ℓ)
        E2EAdapterTag.ki e).eval ρ)).run (σ, log) =
    (fun p => (keyIndRenc (ℓ := ctx.ℓ) p.1, p.2)) <$>
      (logDrvImpl ctx (.inr (.inl (.inl kq)))).run (σ, log) := by
  dsimp only [Comp.eval]
  generalize hx : e.eval ρ = x
  rw [hx] at he
  subst he
  have hq := keyIndQdec_keyIndQenc (ℓ := ctx.ℓ) kq
  generalize keyIndQdec (keyIndQenc (ℓ := ctx.ℓ) kq) = kq' at hq ⊢
  subst hq
  simp only [map_eq_bind_pure_comp, Function.comp_def, simulateQ_bind, simulateQ_pure,
    StateT.run_bind, StateT.run_pure]; rw [sim_logDrv_query]

private theorem sim_logDrv_compQuery_ctl {ctx : HopBCtx} {Γ : List (Ty (e2eSig ctx.ℓ))}
    (e : Expr (e2eAdapterOps ctx.ℓ ctx.decT ctx.encT) Γ (sidT ctx.S))
    (ρ : Env Γ) (sid : SessionId ctx.S) (he : e.eval ρ = sidV (ℓ := ctx.ℓ) sid)
    (σ : BHE2EDrvState ctx.S ctx.ℓ) (log : List (BitVec 512)) :
    (simulateQ (logDrvImpl ctx)
      ((Comp.query (O := e2eAdapterOps ctx.ℓ ctx.decT ctx.encT) (I := e2eBhAdapterIface ctx.S ctx.ℓ)
        E2EAdapterTag.ctl e).eval ρ)).run (σ, log) =
    (logDrvImpl ctx (.inr (.inl (.inr (.startDR sid))))).run (σ, log) := by
  dsimp only [Comp.eval]
  generalize hx : e.eval ρ = x
  rw [hx] at he
  subst he
  have hq := sidOfV_sidV (ℓ := ctx.ℓ) sid
  generalize sidOfV (sidV (ℓ := ctx.ℓ) sid) = sid' at hq ⊢
  subst hq
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_pure]
  exact sim_logDrv_query _ σ log

private theorem sim_logDrv_compQuery_tr {ctx : HopBCtx} {Γ : List (Ty (e2eSig ctx.ℓ))}
    (e : Expr (e2eAdapterOps ctx.ℓ ctx.decT ctx.encT) Γ (.prod .nat (.prod .bool (.prod PlainT (.opt BV512)))))
    (ρ : Env Γ) (i : ℕ) (p : Party) (m : Plain ctx.ℓ) (r : Option (BitVec 512))
    (he : e.eval ρ = (i, (CryptoGames.SM.partyEnc p, (m, r))))
    (σ : BHE2EDrvState ctx.S ctx.ℓ) (log : List (BitVec 512)) :
    (simulateQ (logDrvImpl ctx)
      ((Comp.query (O := e2eAdapterOps ctx.ℓ ctx.decT ctx.encT) (I := e2eBhAdapterIface ctx.S ctx.ℓ)
        E2EAdapterTag.tr e).eval ρ)).run (σ, log) =
    (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inl (.inl (.inl (p, m, r))))⟩))).run (σ, log) := by
  dsimp only [Comp.eval]
  generalize hx : e.eval ρ = x
  rw [hx] at he
  subst he
  cases p <;> (simp only [CryptoGames.SM.partyEnc, boolToParty, map_eq_bind_pure_comp,
    Function.comp_def, bind_pure]; exact sim_logDrv_query _ σ log)

private theorem sim_logDrv_compQuery_ch {ctx : HopBCtx} {Γ : List (Ty (e2eSig ctx.ℓ))}
    (e : Expr (e2eAdapterOps ctx.ℓ ctx.decT ctx.encT) Γ
      (.prod .nat (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))))
    (ρ : Env Γ) (i : ℕ) (p : Party) (m0 m1 : Plain ctx.ℓ) (r : Option (BitVec 512))
    (he : e.eval ρ = (i, (CryptoGames.SM.partyEnc p, (m0, (m1, r)))))
    (σ : BHE2EDrvState ctx.S ctx.ℓ) (log : List (BitVec 512)) :
    (simulateQ (logDrvImpl ctx)
      ((Comp.query (O := e2eAdapterOps ctx.ℓ ctx.decT ctx.encT) (I := e2eBhAdapterIface ctx.S ctx.ℓ)
        E2EAdapterTag.ch e).eval ρ)).run (σ, log) =
    (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, r))))⟩))).run (σ, log) := by
  dsimp only [Comp.eval]
  generalize hx : e.eval ρ = x
  rw [hx] at he
  subst he
  cases p <;> (simp only [CryptoGames.SM.partyEnc, boolToParty, map_eq_bind_pure_comp,
    Function.comp_def, bind_pure]; exact sim_logDrv_query _ σ log)

private theorem sim_logDrv_compQuery_dl {ctx : HopBCtx} {Γ : List (Ty (e2eSig ctx.ℓ))}
    (e : Expr (e2eAdapterOps ctx.ℓ ctx.decT ctx.encT) Γ (.prod .nat (.prod .bool (B 32))))
    (ρ : Env Γ) (i : ℕ) (p : Party) (c : Bytes)
    (he : e.eval ρ = (i, (CryptoGames.SM.partyEnc p, c)))
    (σ : BHE2EDrvState ctx.S ctx.ℓ) (log : List (BitVec 512)) :
    (simulateQ (logDrvImpl ctx)
      ((Comp.query (O := e2eAdapterOps ctx.ℓ ctx.decT ctx.encT) (I := e2eBhAdapterIface ctx.S ctx.ℓ)
        E2EAdapterTag.dl e).eval ρ)).run (σ, log) =
    (fun x => (x.1.map (recvResultEnc (ℓ := ctx.ℓ)), x.2)) <$>
      (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inl (.inr (p, c)))⟩))).run (σ, log) := by
  dsimp only [Comp.eval]
  generalize hx : e.eval ρ = x
  rw [hx] at he
  subst he
  cases p <;> simp only [CryptoGames.SM.partyEnc, boolToParty, map_eq_bind_pure_comp,
    Function.comp_def, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure] <;>
    rw [sim_logDrv_query]

private theorem sim_logDrv_compQuery_ij {ctx : HopBCtx} {Γ : List (Ty (e2eSig ctx.ℓ))}
    (e : Expr (e2eAdapterOps ctx.ℓ ctx.decT ctx.encT) Γ (.prod .nat (.prod .bool (B 32))))
    (ρ : Env Γ) (i : ℕ) (p : Party) (c : Bytes)
    (he : e.eval ρ = (i, (CryptoGames.SM.partyEnc p, c)))
    (σ : BHE2EDrvState ctx.S ctx.ℓ) (log : List (BitVec 512)) :
    (simulateQ (logDrvImpl ctx)
      ((Comp.query (O := e2eAdapterOps ctx.ℓ ctx.decT ctx.encT) (I := e2eBhAdapterIface ctx.S ctx.ℓ)
        E2EAdapterTag.ij e).eval ρ)).run (σ, log) =
    (fun x => (x.1.map (recvResultEnc (ℓ := ctx.ℓ)), x.2)) <$>
      (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inr (p, c))⟩))).run (σ, log) := by
  dsimp only [Comp.eval]
  generalize hx : e.eval ρ = x
  rw [hx] at he
  subst he
  cases p <;> simp only [CryptoGames.SM.partyEnc, boolToParty, map_eq_bind_pure_comp,
    Function.comp_def, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure] <;>
    rw [sim_logDrv_query]

private theorem sim_logDrv_compQuery_cr {ctx : HopBCtx} {Γ : List (Ty (e2eSig ctx.ℓ))}
    (e : Expr (e2eAdapterOps ctx.ℓ ctx.decT ctx.encT) Γ (.prod .nat .bool))
    (ρ : Env Γ) (i : ℕ) (p : Party) (he : e.eval ρ = (i, CryptoGames.SM.partyEnc p))
    (σ : BHE2EDrvState ctx.S ctx.ℓ) (log : List (BitVec 512)) :
    (simulateQ (logDrvImpl ctx)
      ((Comp.query (O := e2eAdapterOps ctx.ℓ ctx.decT ctx.encT) (I := e2eBhAdapterIface ctx.S ctx.ℓ)
        E2EAdapterTag.cr e).eval ρ)).run (σ, log) =
    (logDrvImpl ctx (.inr (.inr ⟨i, .inr p⟩))).run (σ, log) := by
  dsimp only [Comp.eval]
  generalize hx : e.eval ρ = x
  rw [hx] at he
  subst he
  cases p <;> (simp only [CryptoGames.SM.partyEnc, boolToParty, map_eq_bind_pure_comp,
    Function.comp_def, bind_pure]; exact sim_logDrv_query _ σ log)

end CompQueryLemmas

private theorem ki_step_preserves_inv {ctx : HopBCtx} (hKi : KiFreshKeys ctx.S ctx.ki) {usedOn usedStart : ℕ}
    {w : WkgState ctx.S} {sL : CliAdapterState ctx.S}
    {sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote}
    {σ σ₁ : BHE2EDrvState ctx.S ctx.ℓ} {log log₁ : List (BitVec 512)}
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ)
    (kq0 : KeyIndQuery ctx.S) (kr0 : KeyIndResponse)
    (hm : (kr0, (σ₁, log₁)) ∈ support ((logDrvImpl ctx (.inr (.inl (.inl kq0)))).run (σ, log))) :
    σ₁.toModelDriverBase = bhBaseMirror σ.toModelDriverBase kq0 kr0 ∧
    MirrorKiInv σ₁.toModelDriverBase σ₁.st ∧
    DrvSmReachInv ctx.C ctx.K σ₁ ∧ DrvWirePartyInv σ₁ ∧
    σ₁.insts = σ.insts ∧ σ₁.instMeta = σ.instMeta ∧
    (σ₁.prins.length ≤ usedOn + 1 ∧ σ₁.bundles.length ≤ usedOn + 1 ∧
      σ₁.opks.length ≤ usedOn + 1 ∧ σ₁.sends.length ≤ usedOn + 1) := by
  rw [logDrvImpl_ki] at hm
  let kiPost (krx : KeyIndResponse) (σx : BHE2EDrvState ctx.S ctx.ℓ) : Prop :=
    σx.toModelDriverBase = bhBaseMirror σ.toModelDriverBase kq0 krx ∧
    MirrorKiInv σx.toModelDriverBase σx.st ∧
    DrvSmReachInv ctx.C ctx.K σx ∧ DrvWirePartyInv σx ∧
    σx.insts = σ.insts ∧ σx.instMeta = σ.instMeta ∧
    (σx.prins.length ≤ usedOn + 1 ∧ σx.bundles.length ≤ usedOn + 1 ∧
      σx.opks.length ≤ usedOn + 1 ∧ σx.sends.length ≤ usedOn + 1)
  change kiPost kr0 σ₁
  have hPure : (kr0, (σ₁, log₁)) ∈ support (pure (.noneResp, (σ, log)) : ProbComp _) → kiPost kr0 σ₁ := fun hp => by
    simp only [support_pure, Set.mem_singleton_iff] at hp
    injection hp with hkr hPair
    injection hPair with hσ1 _
    subst hkr
    rw [hσ1]
    have hBaseNone : bhBaseMirror σ.toModelDriverBase kq0 .noneResp = σ.toModelDriverBase := by
      cases kq0 <;> rfl
    exact ⟨hBaseNone.symm, hInv.mir, hInv.reach, hInv.wire, rfl, rfl,
      ⟨Nat.le_succ_of_le hInv.lens.1, Nat.le_succ_of_le hInv.lens.2.1,
       Nat.le_succ_of_le hInv.lens.2.2.1, Nat.le_succ_of_le hInv.lens.2.2.2⟩⟩
  split_ifs at hm
  · exact hPure hm
  · exact hPure hm
  · rw [mem_support_map_hopB] at hm
    rcases hm with ⟨⟨kr', st'⟩, hki, hEq⟩
    dsimp only at hEq
    injection hEq with hkr hPair
    injection hPair with hσ1 _
    subst hkr
    rw [← hσ1]
    have hMir' := mirrorKiInv_bhBaseMirror hKi hInv.mir kq0 kr' hki
    have hLens' := bhBaseMirror_lengths_le σ.toModelDriverBase kq0 kr'
    have hBaseEq : (bhE2EMirror { σ with st := st' } kq0 kr').toModelDriverBase =
        bhBaseMirror σ.toModelDriverBase kq0 kr' := by cases kq0 <;> cases kr' <;> rfl
    have hInstsEq : (bhE2EMirror { σ with st := st' } kq0 kr').insts = σ.insts := by
      cases kq0 <;> cases kr' <;> rfl
    have hMetaEq : (bhE2EMirror { σ with st := st' } kq0 kr').instMeta = σ.instMeta := by
      cases kq0 <;> cases kr' <;> rfl
    have hStEq : (bhE2EMirror { σ with st := st' } kq0 kr').st = st' := by
      cases kq0 <;> cases kr' <;> rfl
    refine ⟨hBaseEq, by rw [hBaseEq, hStEq]; exact hMir',
      drvSmReachInv_mirror (σ := { σ with st := st' }) hInv.reach kq0 kr',
      drvWirePartyInv_mirror (σ := { σ with st := st' }) hInv.wire kq0 kr', hInstsEq, hMetaEq, ?_⟩
    rw [congrArg ModelDriverBase.prins hBaseEq, congrArg ModelDriverBase.bundles hBaseEq,
        congrArg ModelDriverBase.opks hBaseEq, congrArg ModelDriverBase.sends hBaseEq]
    exact ⟨le_trans hLens'.1 (Nat.add_le_add_right hInv.lens.1 1),
           le_trans hLens'.2.1 (Nat.add_le_add_right hInv.lens.2.1 1),
           le_trans hLens'.2.2.1 (Nat.add_le_add_right hInv.lens.2.2.1 1),
           le_trans hLens'.2.2.2 (Nat.add_le_add_right hInv.lens.2.2.2 1)⟩

private theorem hopB_step_unif {ctx : HopBCtx} {b : QueryBudget} {qStart usedOn usedStart : ℕ} {β : Type}
    {w : WkgState ctx.S} {sL : CliAdapterState ctx.S}
    {sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote}
    {σ : BHE2EDrvState ctx.S ctx.ℓ} {log : List (BitVec 512)}
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ) (u : unifSpec.Domain)
    {contL contR} (hCont : ∀ r, contL r w sL σ log =ᵈ contR r sR σ log) :
    HopBStepEq ctx b qStart (β := β) w sL sR σ log (.inl (.inl (.inl u))) contL contR := by
  have _ := hInv
  dsimp only [HopBStepEq, wkgHandle, reassocImpl]
  simp only [StateT.run_lift, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    sim_reassoc_query, reassocImpl]
  have hL : (simulateQ (logDrvImpl ctx)
      ((simulateQ (bhShallowAdapterImpl ctx.S ctx.ℓ (BitVec 512))
        (query (spec := unifSpec + bhGameSpec ctx.S ctx.ℓ (BitVec 512)) (.inl u))).run sL)).run (σ, log) =
      (fun r => ((r, sL), (σ, log))) <$> query (spec := unifSpec) u := by
    rw [simulateQ_query_hopB]
    simp only [bhShallowAdapterImpl, bhFwdU, StateT.run_mk, simulateQ_bind, simulateQ_pure,
      StateT.run_bind, StateT.run_pure, simulateQ_query_hopB]
    rw [logDrvImpl_unif]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  have hR : (simulateQ (logDrvImpl ctx)
      ((simulateQ (handlerImpl (C := e2eBhAdapterCodec ctx.S ctx.ℓ) (I := e2eBhAdapterIface ctx.S ctx.ℓ)
        (cliAdapterHop1KeygenHandle ctx.S ctx.ℓ b qStart ctx.decT ctx.encT))
        (query (spec := unifSpec + bhGameSpec ctx.S ctx.ℓ (BitVec 512)) (.inl u))).run sR)).run (σ, log) =
      (fun r => ((r, sR), (σ, log))) <$> query (spec := unifSpec) u := by
    rw [simulateQ_query_hopB]
    simp only [handlerImpl, StateT.run_lift, map_eq_bind_pure_comp, Function.comp_def,
      simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, simulateQ_query_hopB,
      logDrvImpl_unif, bind_assoc, pure_bind]
  rw [hL, hR]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  exact evalDistEq_bind_support (query (spec := unifSpec) u) fun r _ => hCont r

private theorem hopB_step_ki_ro {ctx : HopBCtx} (hKi : KiFreshKeys ctx.S ctx.ki)
    {b : QueryBudget} {qStart usedOn usedStart : ℕ} {β : Type}
    {w : WkgState ctx.S} {sL : CliAdapterState ctx.S}
    {sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote}
    {σ : BHE2EDrvState ctx.S ctx.ℓ} {log : List (BitVec 512)}
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ) (secrets : SignalPqxdh.Bytes)
    {contL contR}
    (hCont : ∀ r w' sL' sR' σ' log', HopBInv ctx usedOn usedStart w' sL' sR' σ' →
      contL r w' sL' σ' log' =ᵈ contR r sR' σ' log') :
    HopBStepEq ctx b qStart (β := β) w sL sR σ log (.inl (.inl (.inr (.roQuery secrets)))) contL contR := by
  dsimp only [HopBStepEq, wkgHandle, reassocImpl]
  simp only [StateT.run_lift, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    sim_reassoc_query, reassocImpl]
  rw [sim_bhL_game_query, sim_handlerR_game_query]
  simp only [bhShallowAdapterGameStep, cliAdapterHop1KeygenHandle, cliAdapterKiOrCtlArmHop1Keygen,
    e2eBhAdapterCodec, e2eAdapterCodec, comp_eval_caseSum, comp_eval_ite, comp_eval_bind,
    comp_eval_ret, Expr.eval, Expr.v0, Expr.v3, env_get_zero, env_get_succ]
  have hIsRo : (isRoQueryExpr (O := e2eAdapterOps ctx.ℓ ctx.decT ctx.encT)
      (Γ := [keyIndQT ctx.S, .sum (keyIndQT ctx.S) (sidT ctx.S),
        cliAdapterKeygenStateTy ctx.S ctx.ℓ, (e2eBhAdapterCodec ctx.S ctx.ℓ).Q]) (.var .zero)).eval
      (.cons (keyIndQenc (.roQuery secrets)) (.cons (.inl (keyIndQenc (.roQuery secrets)))
        (.cons sR (.cons (.inl (.inl (keyIndQenc (.roQuery secrets)))) .nil)))) = true := rfl
  simp only [hIsRo, ↓reduceIte, cliQuery, simulateQ_bind, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, sim_logDrv_bhShallowQueryTarget]
  rw [sim_logDrv_compQuery_ki _ _ (.roQuery secrets) (by simp only [Expr.eval, env_get_zero])]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, keyIndRdec_keyIndRenc]
  refine evalDistEq_bind_support _ fun ⟨kr, σ₁, log₁⟩ hm => ?_
  obtain ⟨hBase, hMir', hReach', hWire', hInsts, hMeta, _⟩ :=
    ki_step_preserves_inv hKi hInv (.roQuery secrets) kr hm
  have hBase' : σ₁.toModelDriverBase = σ.toModelDriverBase := hBase
  have hsLEq : (sL.1, (sL.2.1, (bhShallowStepMirrorGuard (.inl (sL.2.2, (.roQuery secrets, kr)))).1)) = sL := by
    cases sL with | mk a b0 => cases b0 with | mk c d0 => rfl
  rw [hsLEq]
  exact hCont kr w sL sR σ₁ log₁
    { mir := hMir', reach := hReach', wire := hWire'
      metaLen := by
        rw [hInsts, hMeta]
        exact hInv.metaLen
      lens := by
        rw [hBase']
        exact hInv.lens
      instsLen := by
        rw [hInsts]
        exact hInv.instsLen
      sL_drv := by
        rw [hBase']
        exact hInv.sL_drv
      w_prins := by
        rw [hBase']
        exact hInv.w_prins
      w_bundles := by
        rw [hBase']
        exact hInv.w_bundles
      w_opks := by
        rw [hBase']
        exact hInv.w_opks
      w_sends := by
        rw [hBase']
        exact hInv.w_sends
      sR_prins := hInv.sR_prins, sR_bundles := hInv.sR_bundles
      sR_opks := hInv.sR_opks, sR_sends := hInv.sR_sends
      inst_ge := hInv.inst_ge
      inst_sync := fun j => by rw [hInsts, hMeta]; exact hInv.inst_sync j }

private theorem hopB_step_ki_nonro {ctx : HopBCtx} (hKi : KiFreshKeys ctx.S ctx.ki)
    {b : QueryBudget} {qStart usedOn usedStart : ℕ} {β : Type}
    {w : WkgState ctx.S} {sL : CliAdapterState ctx.S}
    {sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote}
    {σ : BHE2EDrvState ctx.S ctx.ℓ} {log : List (BitVec 512)}
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ) (hOnLe : usedOn + 1 ≤ M_on b)
    (kq : KeyIndQuery ctx.S) (hNotRo : ∀ sec, kq ≠ .roQuery sec)
    {contL contR}
    (hCont : ∀ r w' sL' sR' σ' log', HopBInv ctx (usedOn + 1) usedStart w' sL' sR' σ' →
      contL r w' sL' σ' log' =ᵈ contR r sR' σ' log') :
    HopBStepEq ctx b qStart (β := β) w sL sR σ log (.inl (.inl (.inr kq))) contL contR := by
  have hCurLens := hopBInv_w_lens_le hInv (by omega : usedOn ≤ M_on b)
  have hIsRoF : (isRoQueryExpr (O := e2eAdapterOps ctx.ℓ ctx.decT ctx.encT)
      (Γ := [keyIndQT ctx.S, .sum (keyIndQT ctx.S) (sidT ctx.S),
        cliAdapterKeygenStateTy ctx.S ctx.ℓ, (e2eBhAdapterCodec ctx.S ctx.ℓ).Q]) (.var .zero)).eval
      (.cons (keyIndQenc kq) (.cons (.inl (keyIndQenc kq))
        (.cons sR (.cons (.inl (.inl (keyIndQenc kq))) .nil)))) = false := by
    cases kq with | roQuery sec => exact absurd rfl (hNotRo sec) | _ => rfl
  have hUninitEval : (isUninitGenOpkExpr ctx.S b (decT := ctx.decT) (encT := ctx.encT)
      (Γ := [keyIndQT ctx.S, .sum (keyIndQT ctx.S) (sidT ctx.S),
        cliAdapterKeygenStateTy ctx.S ctx.ℓ, (e2eBhAdapterCodec ctx.S ctx.ℓ).Q]) (.snd (.snd .v2)) .v0).eval
      (.cons (keyIndQenc kq) (.cons (.inl (keyIndQenc kq))
        (.cons sR (.cons (.inl (.inl (keyIndQenc kq))) .nil)))) =
      match kq with | .genOPK u _ _ => !w.prins.any (fun (u', _, _) => u' == u) | _ => false := by
    rw [eval_isUninitGenOpkExpr_v0 (S := ctx.S) (ℓ := ctx.ℓ) b (decT := ctx.decT) (encT := ctx.encT)
      (.snd (.snd .v2)) kq _
        (by simpa only [Expr.eval, Expr.v2, env_get_zero, env_get_succ, hInv.sR_prins] using hCurLens.1)]
    cases kq <;> simp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ, hInv.sR_prins]
  have hCommonNonInit : ∀ (hNotInit : ∀ u, kq ≠ .initPrin u)
      (hUninitF : (isUninitGenOpkExpr ctx.S b (decT := ctx.decT) (encT := ctx.encT)
        (Γ := [keyIndQT ctx.S, .sum (keyIndQT ctx.S) (sidT ctx.S),
          cliAdapterKeygenStateTy ctx.S ctx.ℓ, (e2eBhAdapterCodec ctx.S ctx.ℓ).Q]) (.snd (.snd .v2)) .v0).eval
        (.cons (keyIndQenc kq) (.cons (.inl (keyIndQenc kq))
          (.cons sR (.cons (.inl (.inl (keyIndQenc kq))) .nil)))) = false)
      (hNotUninit : match kq with | .genOPK u _ _ => w.prins.any (fun (u', _, _) => u' == u) = true | _ => True),
      HopBStepEq ctx b qStart (β := β) w sL sR σ log (.inl (.inl (.inr kq))) contL contR := by
    intro hNotInit hUninitF hNotUninit
    let kq0 := translateKeyIndQDown kq
    have hLStep :
        ((simulateQ (logDrvImpl ctx)
          ((simulateQ (bhShallowAdapterImpl ctx.S ctx.ℓ (BitVec 512))
            (simulateQ reassocImpl ((wkgHandle ctx.S ctx.ℓ qStart (.inl (.inl (.inr kq)))).run w))).run sL)).run
          (σ, log) >>= fun x => contL x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2) =
        ((logDrvImpl ctx (.inr (.inl (.inl kq0)))).run (σ, log) >>= fun x =>
          contL (translateKeyIndRUp x.1) (stepWkgMirrorNonInit w kq0 x.1)
            (sL.1, (sL.2.1, bhBaseMirror sL.2.2 kq0 x.1)) x.2.1 x.2.2) := by
      cases kq with
      | roQuery sec => exact absurd rfl (hNotRo sec)
      | initPrin u => exact absurd rfl (hNotInit u)
      | genOPK u j o =>
        dsimp only at hNotUninit
        dsimp only [wkgHandle, kq0, translateKeyIndQDown]
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hNotUninit, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, StateT.run_lift, StateT.run_set, StateT.run_pure,
          simulateQ_bind, simulateQ_pure, sim_reassoc_query, reassocImpl, bind_assoc]
        rw [sim_bhL_game_query]
        simp only [bhShallowAdapterGameStep, bhShallowStepMirrorGuard, simulateQ_bind, simulateQ_pure,
          StateT.run_bind, StateT.run_pure, sim_logDrv_bhShallowQueryTarget, bind_assoc, pure_bind]; rfl
      | _ =>
        dsimp only [wkgHandle, kq0]
        simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, modify, modifyGet,
          simulateQ_bind, simulateQ_pure, sim_reassoc_query, reassocImpl, bind_assoc, pure_bind]
        rw [sim_bhL_game_query]
        simp only [bhShallowAdapterGameStep, bhShallowStepMirrorGuard, simulateQ_bind, simulateQ_pure,
          StateT.run_bind, StateT.run_pure, sim_logDrv_bhShallowQueryTarget, bind_assoc, pure_bind]; rfl
    obtain ⟨v, hv⟩ : ∃ v, keyIndQenc (ℓ := ctx.ℓ) kq = .inr v := by
      cases kq with | initPrin u => exact absurd rfl (hNotInit u) | _ => exact ⟨_, rfl⟩
    dsimp only [HopBStepEq, reassocImpl]
    rw [hLStep, sim_handlerR_game_query]
    simp only [cliAdapterHop1KeygenHandle, cliAdapterKiOrCtlArmHop1Keygen,
      e2eBhAdapterCodec, e2eAdapterCodec, comp_eval_caseSum, comp_eval_ite, comp_eval_bind,
      comp_eval_ret, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v4, env_get_zero, env_get_succ]
    dsimp only [Expr.v0, Expr.v2] at hIsRoF hUninitF
    rw [hIsRoF, hUninitF]
    simp only [Bool.false_eq_true, ↓reduceIte, hv, cliQuery, simulateQ_bind,
      simulateQ_pure, StateT.run_bind, StateT.run_pure]
    rw [sim_logDrv_compQuery_ki _ _ kq0 (by
      rw [← hv]; exact eval_translateKeyIndQDownExpr (.inr (.var .zero)) _ kq (by simp [Expr.eval, hv]))]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    refine evalDistEq_bind_support _ fun ⟨kr0, σ₁, log₁⟩ hm => ?_
    obtain ⟨hBase, hMir', hReach', hWire', hInsts, hMeta, hLens1⟩ :=
      ki_step_preserves_inv hKi hInv kq0 kr0 hm
    have hN1 := mirrorKiInv_lengths_le hMir'
    have hPrinsEq : (bhBaseMirror σ.toModelDriverBase kq0 kr0).prins = σ.prins := by
      dsimp only [kq0]
      cases kq with | initPrin u => exact absurd rfl (hNotInit u) | _ => cases kr0 <;> rfl
    have hBndEq : (stepWkgMirrorNonInit w kq0 kr0).bundles = (bhBaseMirror σ.toModelDriverBase kq0 kr0).bundles := by
      cases kq0 <;> cases kr0 <;> simp [stepWkgMirrorNonInit, bhBaseMirror, hInv.w_bundles]
    have hOpkEq : (stepWkgMirrorNonInit w kq0 kr0).opks = (bhBaseMirror σ.toModelDriverBase kq0 kr0).opks := by
      cases kq0 <;> cases kr0 <;> simp [stepWkgMirrorNonInit, bhBaseMirror, hInv.w_opks]
    have hSndEq : (stepWkgMirrorNonInit w kq0 kr0).sends = (bhBaseMirror σ.toModelDriverBase kq0 kr0).sends := by
      cases kq0 <;> cases kr0 <;> simp [stepWkgMirrorNonInit, bhBaseMirror, hInv.w_sends]
    have hStepBnd :
        (stepWkgMirrorNonInit w kq0 kr0).bundles.length ≤ M_spk_on ctx.S b ∧
        (stepWkgMirrorNonInit w kq0 kr0).opks.length ≤ M_opk_on ctx.S b ∧
        (stepWkgMirrorNonInit w kq0 kr0).sends.length ≤ M_send_on ctx.S b := by
      rw [hBndEq, hOpkEq, hSndEq, ← hBase]
      exact ⟨Nat.le_min.mpr ⟨le_trans hLens1.2.1 hOnLe, hN1.2.1⟩,
             Nat.le_min.mpr ⟨le_trans hLens1.2.2.1 hOnLe, hN1.2.2.1⟩,
             Nat.le_min.mpr ⟨le_trans hLens1.2.2.2 hOnLe, hN1.2.2.2⟩⟩
    let ρKi : Env [keyIndRT (ℓ := ctx.ℓ), _, keyIndQT ctx.S, .sum (keyIndQT ctx.S) (sidT ctx.S),
        cliAdapterKeygenStateTy ctx.S ctx.ℓ, (e2eBhAdapterCodec ctx.S ctx.ℓ).Q] :=
      .cons (keyIndRenc (ℓ := ctx.ℓ) kr0) (.cons v (.cons (Sum.inr v)
        (.cons (Sum.inl (Sum.inr v)) (.cons sR (.cons (Sum.inl (Sum.inl (Sum.inr v))) .nil)))))
    have hTransR := eval_translateKeyIndRUpExpr (decT := ctx.decT) (encT := ctx.encT) (.var .zero) ρKi kr0 rfl
    have hMirExpr := eval_stepBaseMirrorKeygenNonInitExpr (decT := ctx.decT) (encT := ctx.encT) b
      (.snd (.snd .v4)) (translateKeyIndQDownExpr (.inr .v1)) .v0 ρKi
      w sR.2.2.2.2.2.2 kq0 kr0
      (by simp only [ρKi, Expr.eval, Expr.v4, env_get_zero, env_get_succ]
          exact Prod.ext hInv.sR_prins (Prod.ext hInv.sR_bundles (Prod.ext hInv.sR_opks (Prod.ext hInv.sR_sends rfl))))
      (eval_translateKeyIndQDownExpr (.inr .v1) ρKi kq (by simp [ρKi, Expr.eval, Expr.v1, hv])) rfl hStepBnd
    dsimp only [ρKi] at hTransR hMirExpr
    simp only [Expr.v0, Expr.v1, Expr.v4] at hTransR hMirExpr ⊢
    rw [hTransR, hMirExpr, keyIndRdec_keyIndRenc]
    have hwPrinsEq : (stepWkgMirrorNonInit w kq0 kr0).prins = w.prins := by
      cases kq0 <;> cases kr0 <;> rfl
    have hwInstsEq : (stepWkgMirrorNonInit w kq0 kr0).insts = w.insts := by
      cases kq0 <;> cases kr0 <;> rfl
    exact hCont (translateKeyIndRUp kr0) (stepWkgMirrorNonInit w kq0 kr0)
      (sL.1, (sL.2.1, bhBaseMirror sL.2.2 kq0 kr0))
      (sR.1, (sR.2.1, ((stepWkgMirrorNonInit w kq0 kr0).prins,
        ((stepWkgMirrorNonInit w kq0 kr0).bundles,
         ((stepWkgMirrorNonInit w kq0 kr0).opks,
          ((stepWkgMirrorNonInit w kq0 kr0).sends.map (sendEntryToV (ℓ := ctx.ℓ)), sR.2.2.2.2.2.2))))))
      σ₁ log₁
      { mir := hMir', reach := hReach', wire := hWire'
        metaLen := by
          rw [hInsts, hMeta]
          exact hInv.metaLen
        lens := hLens1, instsLen := by
          rw [hInsts]
          exact hInv.instsLen
        sL_drv := by rw [hInv.sL_drv, hBase]
        w_prins := (congrArg (List.map (fun (u, pk, _) => (u, pk))) hwPrinsEq).trans
          (hInv.w_prins.trans (hPrinsEq.symm.trans (congrArg ModelDriverBase.prins hBase.symm)))
        w_bundles := by rw [hBndEq, ← hBase]
        w_opks := by rw [hOpkEq, ← hBase]
        w_sends := by rw [hSndEq, ← hBase]
        sR_prins := rfl, sR_bundles := rfl, sR_opks := rfl, sR_sends := rfl
        inst_ge := fun j hj => by
          rw [hwInstsEq]
          exact hInv.inst_ge j hj
        inst_sync := fun j => by rw [hwInstsEq, hInsts, hMeta]; exact hInv.inst_sync j }
  cases kq with
  | roQuery sec => exact absurd rfl (hNotRo sec)
  | genOPK u j o =>
    by_cases hIn : w.prins.any (fun (u', _, _) => u' == u) = true
    · exact hCommonNonInit (fun _ h => nomatch h) (by rw [hUninitEval]; simp [hIn]) hIn
    · have hInF : w.prins.any (fun (u', _, _) => u' == u) = false := Bool.eq_false_iff.mpr hIn
      have hUninitT := hUninitEval.trans (show _ = true by simp [hInF])
      dsimp only [HopBStepEq, wkgHandle, reassocImpl]
      rw [sim_handlerR_game_query]
      simp only [cliAdapterHop1KeygenHandle, cliAdapterKiOrCtlArmHop1Keygen,
        e2eBhAdapterCodec, e2eAdapterCodec, comp_eval_caseSum, comp_eval_ite, comp_eval_ret,
        Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ]
      dsimp only [Expr.v0, Expr.v2] at hIsRoF hUninitT
      simp only [hIsRoF, hUninitT, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        StateT.run_pure, pure_bind, hInF, Bool.not_false, simulateQ_pure, map_pure, keyIndRdec]
      exact hCont .noneResp w sL sR σ log
        { hInv with lens := ⟨Nat.le_succ_of_le hInv.lens.1, Nat.le_succ_of_le hInv.lens.2.1,
            Nat.le_succ_of_le hInv.lens.2.2.1, Nat.le_succ_of_le hInv.lens.2.2.2⟩ }
  | initPrin u =>
    dsimp only [HopBStepEq, wkgHandle, reassocImpl]
    rw [sim_handlerR_game_query]
    simp only [cliAdapterHop1KeygenHandle, cliAdapterKiOrCtlArmHop1Keygen,
      e2eBhAdapterCodec, e2eAdapterCodec, comp_eval_caseSum, comp_eval_ite, comp_eval_bind,
      comp_eval_ret, comp_eval_sample, Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ]
    dsimp only [Expr.v0, Expr.v2] at hIsRoF hUninitEval
    rw [hIsRoF, hUninitEval]
    simp only [Bool.false_eq_true, ↓reduceIte, keyIndQenc, cliQuery,
      StateT.run_bind, StateT.run_lift, map_eq_bind_pure_comp, Function.comp_def, simulateQ_bind,
      sim_reassoc_query, reassocImpl, bind_assoc, pure_bind]
    rw [sim_logDrv_compQuery_ki _ _ (.initPrin u) (by simp only [Expr.eval, env_get_zero, keyIndQenc]),
      sim_bhL_game_query]
    simp only [bhShallowAdapterGameStep, bhShallowStepMirrorGuard, simulateQ_bind, simulateQ_pure,
      StateT.run_bind, StateT.run_pure, sim_logDrv_bhShallowQueryTarget, map_eq_bind_pure_comp,
      Function.comp_def, bind_assoc, pure_bind]
    refine evalDistEq_bind_support _ fun ⟨kr, σ₁, log₁⟩ hm => ?_
    obtain ⟨hBase, hMir', hReach', hWire', hInsts, hMeta, hLens1⟩ :=
      ki_step_preserves_inv hKi hInv (.initPrin u) kr hm
    have hN1 := mirrorKiInv_lengths_le hMir'
    have hSameInv : bhBaseMirror σ.toModelDriverBase (.initPrin u) kr = σ.toModelDriverBase →
        HopBInv ctx (usedOn + 1) usedStart w sL sR σ₁ := fun hbm => by
      have hBase' : σ₁.toModelDriverBase = σ.toModelDriverBase := hBase.trans hbm
      exact { hInv with
        mir := hMir', reach := hReach', wire := hWire'
        metaLen := by
          rw [hInsts, hMeta]
          exact hInv.metaLen
        lens := hLens1, instsLen := by
          rw [hInsts]
          exact hInv.instsLen
        sL_drv := by rw [hInv.sL_drv, hBase']
        w_prins := by
          rw [hBase']
          exact hInv.w_prins
        w_bundles := by
          rw [hBase']
          exact hInv.w_bundles
        w_opks := by
          rw [hBase']
          exact hInv.w_opks
        w_sends := by
          rw [hBase']
          exact hInv.w_sends
        inst_sync := fun j => by rw [hInsts, hMeta]; exact hInv.inst_sync j }
    by_cases hSpecial : (∃ ikPk ikSignPk, kr = .initPrinResp ikPk ikSignPk) ∨ kr = .noneResp
    · rcases hSpecial with ⟨ikPk, ikSignPk, rfl⟩ | rfl
      · simp only [keyIndRenc, Expr.eval, Expr.v1, env_get_zero, env_get_succ, StateT.run_bind,
          StateT.run_lift, StateT.run_pure, modify, modifyGet, MonadStateOf.modifyGet,
          simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
        have hSampL := logDrvImpl_simulateQ_wkgLiftUnif (ctx := ctx)
          ($ᵗ BitVec 256 : ProbComp (BitVec 256))
          (sL.1, (sL.2.1, bhBaseMirror sL.2.2 (.initPrin u) (.initPrinResp ikPk ikSignPk))) σ₁ log₁
        have hSampR : (simulateQ (logDrvImpl ctx)
            ((e2eBhAdapterIface ctx.S ctx.ℓ).liftP
              ((e2eBhAdapterIface ctx.S ctx.ℓ).smp.samp (.base E2EUnifBase.bv256) ()))).run (σ₁, log₁) =
            (fun x => (x, (σ₁, log₁))) <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256)) :=
          logDrvImpl_simulateQ_bhLiftP ($ᵗ BitVec 256 : ProbComp (BitVec 256)) σ₁ log₁
        rw [hSampL, hSampR]
        simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
        have hAssocR : ∀ (f : (Ty.base (S := e2eSig ctx.ℓ) E2EUnifBase.bv256.sort).denote × LogDrvState ctx.S ctx.ℓ →
          ProbComp β),
            (($ᵗ (Ty.base (S := e2eSig ctx.ℓ) E2EUnifBase.bv256.sort).denote :
              ProbComp (Ty.base (S := e2eSig ctx.ℓ) E2EUnifBase.bv256.sort).denote) >>= fun x => f (x, (σ₁, log₁))) =ᵈ
            ((($ᵗ (Ty.base (S := e2eSig ctx.ℓ) E2EUnifBase.bv256.sort).denote :
              ProbComp (Ty.base (S := e2eSig ctx.ℓ) E2EUnifBase.bv256.sort).denote) >>= fun x => pure (x, (σ₁,
                log₁))) >>= f) :=
          fun f => by
            simp only [bind_assoc, pure_bind]
            exact EvalDistEq.refl _
        refine (?_ : _ =ᵈ _).trans (hAssocR _)
        refine evalDistEq_bind_support ($ᵗ (Ty.base (S := e2eSig ctx.ℓ) E2EUnifBase.bv256.sort).denote :
          ProbComp (Ty.base (S := e2eSig ctx.ℓ) E2EUnifBase.bv256.sort).denote) fun r256 _ => ?_
        dsimp only
        conv_rhs => dsimp only [keyIndRdec]
        have hEqR : ∀ (s1 s2 : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote) (a : ProbComp β),
            s1 = s2 → a =ᵈ contR (.initPrinResp ikPk ikSignPk) s2 σ₁ log₁ →
            a =ᵈ contR (.initPrinResp ikPk ikSignPk) s1 σ₁ log₁ := fun _ _ _ h ha => h ▸ ha
        refine hEqR _ (sR.1, (sR.2.1, ((u, (ikPk, bv256LowU32 r256)) :: w.prins, sR.2.2.2))) _ ?_ ?_
        · have hpLen1 : ((u, (ikPk, bv256LowU32 r256)) :: w.prins).length ≤ M_id_on ctx.S b := by
            have hMap : ((u, (ikPk, bv256LowU32 r256)) :: w.prins).map (fun (u', pk, _) => (u', pk)) = σ₁.prins := by
              rw [List.map_cons, hInv.w_prins, congrArg ModelDriverBase.prins hBase]
              rfl
            rw [← List.length_map (f := fun (u', pk, _) => (u', pk)), hMap]
            exact Nat.le_min.mpr ⟨le_trans hLens1.1 hOnLe, hN1.1⟩
          refine congrArg (fun ps => (sR.1, (sR.2.1, (ps, sR.2.2.2))))
            ((congrArg (fun x => List.take (M_id_on ctx.S b) ((u, (ikPk, x)) :: sR.2.2.1))
              (eval_bv256LowU32Expr _ _)).trans ?_)
          change List.take (M_id_on ctx.S b) ((u, (ikPk, bv256LowU32 r256)) :: sR.2.2.1) = _
          rw [hInv.sR_prins, List.take_of_length_le hpLen1]
        · clear hEqR
          revert r256
          intro (r256 : BitVec 256) _
          simp only [StateT.modifyGet, StateT.run, simulateQ_pure]
          exact hCont (.initPrinResp ikPk ikSignPk)
            { w with prins := (u, ikPk, bv256LowU32 r256) :: w.prins }
            (sL.1, (sL.2.1, bhBaseMirror sL.2.2 (.initPrin u) (.initPrinResp ikPk ikSignPk)))
            (sR.1, (sR.2.1, ((u, (ikPk, bv256LowU32 r256)) :: w.prins, sR.2.2.2))) σ₁ log₁
            { mir := hMir', reach := hReach', wire := hWire'
              metaLen := by
                rw [hInsts, hMeta]
                exact hInv.metaLen
              lens := hLens1, instsLen := by
                rw [hInsts]
                exact hInv.instsLen
              sL_drv := by rw [hInv.sL_drv, hBase]
              w_prins := by
                rw [List.map_cons, hInv.w_prins, congrArg ModelDriverBase.prins hBase]
                rfl
              w_bundles := by
                rw [hInv.w_bundles, congrArg ModelDriverBase.bundles hBase]
                rfl
              w_opks := by
                rw [hInv.w_opks, congrArg ModelDriverBase.opks hBase]
                rfl
              w_sends := by
                rw [hInv.w_sends, congrArg ModelDriverBase.sends hBase]
                rfl
              sR_prins := rfl, sR_bundles := hInv.sR_bundles, sR_opks := hInv.sR_opks
              sR_sends := hInv.sR_sends, inst_ge := hInv.inst_ge
              inst_sync := fun j => by rw [hInsts, hMeta]; exact hInv.inst_sync j }
      · simp only [keyIndRenc, translateKeyIndRUp, StateT.run_pure, simulateQ_pure, pure_bind, keyIndRdec]
        have hsLEq : (sL.1, (sL.2.1, bhBaseMirror sL.2.2 (.initPrin u) .noneResp)) = sL := by
          cases sL with | mk a b0 => cases b0 with | mk c d0 => rfl
        rw [hsLEq]
        exact hCont .noneResp w sL sR σ₁ log₁ (hSameInv rfl)
    · obtain ⟨v, hv⟩ : ∃ v, keyIndRenc (ℓ := ctx.ℓ) kr = .inr (.inr v) := by
        cases kr with
        | initPrinResp a b => exact absurd (Or.inl ⟨a, b, rfl⟩) hSpecial
        | noneResp => exact absurd (Or.inr rfl) hSpecial
        | _ => exact ⟨_, rfl⟩
      have hbm : bhBaseMirror σ.toModelDriverBase (.initPrin u) kr = σ.toModelDriverBase := by
        cases kr with
        | initPrinResp a b => exact absurd (Or.inl ⟨a, b, rfl⟩) hSpecial
        | noneResp => exact absurd (Or.inr rfl) hSpecial
        | _ => rfl
      have hbmL : bhBaseMirror sL.2.2 (.initPrin u) kr = sL.2.2 := by
        cases kr with
        | initPrinResp a b => exact absurd (Or.inl ⟨a, b, rfl⟩) hSpecial
        | noneResp => exact absurd (Or.inr rfl) hSpecial
        | _ => rfl
      dsimp only
      split
      · exact absurd (Or.inl ⟨_, _, rfl⟩) hSpecial
      · rw [hbmL]
        simp only [hv, StateT.run_pure, simulateQ_pure, pure_bind]
        rw [eval_translateKeyIndRUpExpr (.var (.succ (.succ .zero))) _ kr
          (by simp only [Expr.eval, env_get_zero, env_get_succ, hv]), keyIndRdec_keyIndRenc]
        exact hCont (translateKeyIndRUp kr) w sL sR σ₁ log₁ (hSameInv hbm)
  | _ => exact hCommonNonInit (fun _ h => nomatch h) hUninitEval trivial

private theorem hopB_step_ctl {ctx : HopBCtx} (hKi : KiFreshKeys ctx.S ctx.ki)
    {b : QueryBudget} {qStart usedOn usedStart : ℕ} {β : Type}
    {w : WkgState ctx.S} {sL : CliAdapterState ctx.S}
    {sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote}
    {σ : BHE2EDrvState ctx.S ctx.ℓ} {log : List (BitVec 512)}
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ) (hOnLe : usedOn ≤ M_on b)
    (sid : SessionId ctx.S) {contL contR}
    (hCont : ∀ r w' sL' sR' σ' log', HopBInv ctx usedOn (usedStart + 1) w' sL' sR' σ' →
      contL r w' sL' σ' log' =ᵈ contR r sR' σ' log') :
    HopBStepEq ctx b qStart (β := β) w sL sR σ log (.inl (.inr (.startDR sid))) contL contR := by
  have hCurLens := hopBInv_w_lens_le hInv hOnLe
  dsimp only [HopBStepEq, wkgHandle, reassocImpl]
  rw [sim_handlerR_game_query]
  simp only [cliAdapterHop1KeygenHandle, cliAdapterKiOrCtlArmHop1Keygen, cliQuery,
    e2eBhAdapterCodec, e2eAdapterCodec, bhCtlUnStart, comp_eval_caseSum, comp_eval_bind,
    comp_eval_caseOpt, comp_eval_ret, Expr.eval, Expr.v0, env_get_zero, env_get_succ,
    StateT.run_bind, StateT.run_lift, map_eq_bind_pure_comp, Function.comp_def,
    simulateQ_bind, sim_reassoc_query, reassocImpl, bind_assoc, pure_bind]
  rw [sim_logDrv_compQuery_ctl _ _ sid (by simp only [Expr.eval, env_get_zero]), sim_bhL_game_query]
  simp only [bhShallowAdapterGameStep, simulateQ_bind, StateT.run_bind,
    sim_logDrv_bhShallowQueryTarget, bind_assoc]
  refine evalDistEq_bind_support _ fun ⟨optIdx, σ₁, log₁⟩ hm => ?_
  obtain ⟨hBase, hMir', hReach', hWire', hMetaLen', hNoneC, hSomeC⟩ :=
    ctl_startDR_step_inv hKi hInv sid optIdx hm
  cases optIdx with
  | none =>
    obtain ⟨hI, hM⟩ := hNoneC rfl
    simp only [Expr.eval, Expr.v3, env_get_zero, env_get_succ, StateT.run_pure, simulateQ_pure, pure_bind]
    exact hCont none w sL sR σ₁ log₁
      { mir := hMir', reach := hReach', wire := hWire', metaLen := hMetaLen'
        lens := by
          rw [hBase]
          exact hInv.lens
        instsLen := by
          rw [hI]
          exact Nat.le_succ_of_le hInv.instsLen
        sL_drv := by
          rw [hBase]
          exact hInv.sL_drv
        w_prins := by
          rw [hBase]
          exact hInv.w_prins
        w_bundles := by
          rw [hBase]
          exact hInv.w_bundles
        w_opks := by
          rw [hBase]
          exact hInv.w_opks
        w_sends := by
          rw [hBase]
          exact hInv.w_sends
        sR_prins := hInv.sR_prins, sR_bundles := hInv.sR_bundles
        sR_opks := hInv.sR_opks, sR_sends := hInv.sR_sends
        inst_ge := fun j hj => hInv.inst_ge j (by omega)
        inst_sync := fun j => by rw [hI, hM]; exact hInv.inst_sync j }
  | some idx =>
    obtain ⟨hIdxEq, hdr, bnd, ⟨u, j⟩, dNew, imNew, hG, hI, hM, hSidNew, hHdrNew, hBobNew, _⟩ := hSomeC idx rfl
    obtain ⟨im, instL, hGrdW, hGrdL, hHdr0, hOrigA, hHdr1, hAckF, hBobF, hSidL, hHdrL, hAckLF, hBobLF⟩ :=
      bhE2EGuard_implies_promote hInv hG
    let ρCtl : Env [.nat, .opt .nat, sidT ctx.S, .sum (keyIndQT ctx.S) (sidT ctx.S),
        cliAdapterKeygenStateTy ctx.S ctx.ℓ, (e2eBhAdapterCodec ctx.S ctx.ℓ).Q] :=
      .cons idx (.cons (some idx) (.cons (sidV (ℓ := ctx.ℓ) sid) (.cons (Sum.inr (sidV (ℓ := ctx.ℓ) sid))
        (.cons sR (.cons (Sum.inl (Sum.inr (sidV (ℓ := ctx.ℓ) sid))) .nil)))))
    have hGrdR := eval_guardPromoteKeygenExpr (decT := ctx.decT) (encT := ctx.encT) b
      (.snd (.snd .v4)) .v2 ρCtl w sR.2.2.2.2.2.2 sid
      (by simp only [ρCtl, Expr.eval, Expr.v4, env_get_zero, env_get_succ]
          exact Prod.ext hInv.sR_prins (Prod.ext hInv.sR_bundles (Prod.ext hInv.sR_opks (Prod.ext hInv.sR_sends rfl))))
      rfl hCurLens
    dsimp only [ρCtl] at hGrdR
    rw [hGrdW] at hGrdR
    dsimp only at hGrdR ⊢
    rw [hGrdR]
    simp only [hGrdL, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
      simulateQ_pure, pure_bind, hGrdW, Expr.eval, Expr.v1, Expr.v5, env_get_zero, env_get_succ]
    have hIdxOldNone : σ.insts[idx]? = none := List.getElem?_eq_none (by omega)
    have hSyncIdx : sL.2.1 idx = false ∧ sR.2.1 idx = false := by
      rcases hInv.inst_sync idx with hNone | ⟨_, _, _, _, _, _, _, _, hd, _⟩
      · exact ⟨hNone.2.2.2.2.2.1, hNone.2.2.2.2.2.2⟩
      · rw [hIdxOldNone] at hd
        cases hd
    refine hCont (some idx)
      { w with insts := fun k => if k = idx then some im else w.insts k }
      ((fun k => if k = idx then some instL else sL.1 k), sL.2)
      ((fun k => if k = idx then some (wkgMetaToR (ℓ := ctx.ℓ) im) else sR.1 k),
       (sR.2.1, (sR.2.2.1, (sR.2.2.2.1, (sR.2.2.2.2.1, (sR.2.2.2.2.2.1,
         fun k => if k = idx then some (wkgMetaToOrig (ℓ := ctx.ℓ) im) else sR.2.2.2.2.2.2 k))))))
      σ₁ log₁
      { mir := hMir', reach := hReach', wire := hWire', metaLen := hMetaLen'
        lens := by
          rw [hBase]
          exact hInv.lens
        instsLen := by
          rw [hI, List.length_append, List.length_singleton]
          have := hInv.instsLen
          omega
        sL_drv := by
          rw [hBase]
          exact hInv.sL_drv
        w_prins := by
          rw [hBase]
          exact hInv.w_prins
        w_bundles := by
          rw [hBase]
          exact hInv.w_bundles
        w_opks := by
          rw [hBase]
          exact hInv.w_opks
        w_sends := by
          rw [hBase]
          exact hInv.w_sends
        sR_prins := hInv.sR_prins, sR_bundles := hInv.sR_bundles
        sR_opks := hInv.sR_opks, sR_sends := hInv.sR_sends
        inst_ge := fun k hk => by
          have hne : k ≠ idx := by
            have := hInv.instsLen
            omega
          simpa [hne] using hInv.inst_ge k (by omega)
        inst_sync := fun k => ?_ }
    by_cases hk : k = idx
    · subst hk
      refine Or.inr ⟨im, instL, dNew, imNew, by simp, by simp, by simp, by simp,
        by rw [hI, hIdxEq]; exact List.getElem?_concat_length,
        by rw [hM, hIdxEq, hInv.metaLen]; exact List.getElem?_concat_length,
        hHdrL.trans hHdr0.symm, hHdrNew.trans hHdr0.symm,
        by rw [hSidL, hOrigA], by rw [hSidNew, hOrigA],
        by rw [hHdr1, hHdr0], hAckLF, hSyncIdx.1.trans hAckF.symm, hSyncIdx.2.trans hAckF.symm,
        hBobLF.trans hBobF.symm, fun _ => hBobF.trans hBobNew.symm⟩
    · have hgetI : σ₁.insts[k]? = σ.insts[k]? := by
        rw [hI]
        by_cases hlt : k < σ.insts.length
        · exact List.getElem?_append_left hlt
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
      have hgetM : σ₁.instMeta[k]? = σ.instMeta[k]? := by
        rw [hM]
        by_cases hlt : k < σ.instMeta.length
        · exact List.getElem?_append_left hlt
        · have := hInv.metaLen
          rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
      rcases hInv.inst_sync k with hNone | ⟨im0, instL0, d0, drvIm0, rest⟩
      · exact Or.inl ⟨by simp [hk, hNone.1], by simp [hk, hNone.2.1], by simp [hk, hNone.2.2.1],
          by simp [hk, hNone.2.2.2.1], hgetI.trans hNone.2.2.2.2.1,
          hNone.2.2.2.2.2.1, hNone.2.2.2.2.2.2⟩
      · exact Or.inr ⟨im0, instL0, d0, drvIm0, by simp [hk, rest.1], by simp [hk, rest.2.1],
          by simp [hk, rest.2.2.1], by simp [hk, rest.2.2.2.1], hgetI.trans rest.2.2.2.2.1,
          hgetM.trans rest.2.2.2.2.2.1, rest.2.2.2.2.2.2⟩

private theorem logDrvImpl_ij_wireWhisper_irrel {ctx : HopBCtx}
    {σ : BHE2EDrvState ctx.S ctx.ℓ} (hWire : DrvWirePartyInv σ) (log : List (BitVec 512))
    (i : ℕ) (p : Party) (r1 r2 : Bytes) :
    (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inr (p, wireWhisper :: r1))⟩))).run (σ, log) =
    (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inr (p, wireWhisper :: r2))⟩))).run (σ, log) := by
  rw [logDrvImpl_sm, logDrvImpl_sm]
  dsimp only [bhUnpackSmResp]
  rw [bhE2EStepLocalSmCoinLogged_ij_wireWhisper_irrel hWire i p r1 r2]

private theorem logDrvImpl_ij_wrapWhisperWire_eq {ctx : HopBCtx}
    {σ : BHE2EDrvState ctx.S ctx.ℓ} (hWire : DrvWirePartyInv σ) (log : List (BitVec 512))
    (i : ℕ) (p : Party) (y : Bytes) :
    (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inr (p, E2EPureOp.eval ctx.ℓ .wrapWhisperWire y))⟩))).run (σ, log) =
    (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inr (p, bhShallowWrapWhisper y))⟩))).run (σ, log) := by
  rw [logDrvImpl_sm, logDrvImpl_sm]
  dsimp only [bhUnpackSmResp]
  rw [bhE2EStepLocalSmCoinLogged_ij_wrapWhisperWire_eq hWire i p y]

private theorem eval_isEmptyBytesExpr {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ (B 32)) (ρ : Env Γ) :
    (isEmptyBytesExpr e).eval ρ = (e.eval ρ).isEmpty := by
  unfold isEmptyBytesExpr
  simp only [Expr.eval, eval_adapterPureOp, E2EPureOp.eval]
  change decide ((e.eval ρ).length = 0) = (e.eval ρ).isEmpty
  cases (e.eval ρ : Bytes) <;> rfl

private theorem decide_le_eq_ble (a b : ℕ) : decide (a ≤ b) = Nat.ble a b :=
  Bool.eq_iff_iff.mpr (by simp [Nat.ble_eq])

private theorem eval_capOkBytesExpr {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ (B 32)) (ρ : Env Γ) :
    (capOkBytesExpr e).eval ρ = Nat.ble (e.eval ρ).length stdinCapBytes := by
  rw [← decide_le_eq_ble]
  unfold capOkBytesExpr
  simp only [Expr.eval, eval_adapterPureOp, E2EPureOp.eval]
  by_cases h : (e.eval ρ).length ≤ stdinCapBytes
  · have hlt : ¬ (stdinCapBytes < (e.eval ρ).length) := by omega
    simp [h, hlt]
  · have hlt : stdinCapBytes < (e.eval ρ).length := by omega
    simp [h, hlt]

private theorem eval_parsePreKeyWire_eq (ℓ : ℕ) (c : Bytes) :
    E2EPureOp.eval ℓ .parsePreKeyWire c =
      (bhDecodePreKeyMsgE c).map fun m => (m.regId, (hdrV (ℓ := ℓ) (bhHdrOfPreKeyMsg m), m.inner)) := by
  simp only [E2EPureOp.eval, e2eDecodePreKeyMsg_eq]
  cases hdec : bhDecodePreKeyMsgE c with
  | none => rfl
  | some m =>
    simp only [Option.map_some, e2eHdrOfPreKeyMsg_eq]
    rw [List.take_of_length_le (Nat.le_of_lt (preKeyMsg_inner_len_lt hdec))]

private theorem eval_cliAliceUpdateStateKeygenExpr {S : Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (σVar : Var (.opt recvResultT :: Γ) (cliAdapterKeygenStateTy S ℓ))
    (idxVar : Var (.opt recvResultT :: Γ) .nat) (optRr : Option (RecvResult (Plain ℓ))) (ρ : Env Γ) :
    (cliAliceUpdateStateKeygenExpr (decT := decT) (encT := encT) σVar idxVar).eval
      (.cons (optRr.map (recvResultEnc (ℓ := ℓ))) ρ) =
      let sR := Env.get (.cons (optRr.map (recvResultEnc (ℓ := ℓ))) ρ) σVar
      let i := Env.get (.cons (optRr.map (recvResultEnc (ℓ := ℓ))) ρ) idxVar
      match optRr with
      | some (.accepted _ _ _) => (sR.1, ((fun j => if j = i then true else sR.2.1 j), sR.2.2))
      | _ => sR := by
  cases optRr with | none => rfl | some rr => cases rr <;> rfl

private theorem eval_cliBobUpdateStateKeygenExpr {S : Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (σVar : Var (.opt recvResultT :: Γ) (cliAdapterKeygenStateTy S ℓ))
    (idxVar : Var (.opt recvResultT :: Γ) .nat)
    (instVar : Var (.opt recvResultT :: Γ) adapterInstMetaT)
    (mRegVar : Var (.opt recvResultT :: Γ) U32) (optRr : Option (RecvResult (Plain ℓ))) (ρ : Env Γ)
    (im : WkgInstMeta) (mRegId : BitVec 32)
    (hInst : Env.get (.cons (optRr.map (recvResultEnc (ℓ := ℓ))) ρ) instVar = wkgMetaToR (ℓ := ℓ) im)
    (hReg : Env.get (.cons (optRr.map (recvResultEnc (ℓ := ℓ))) ρ) mRegVar = mRegId) :
    (cliBobUpdateStateKeygenExpr (decT := decT) (encT := encT) σVar idxVar instVar mRegVar).eval
      (.cons (optRr.map (recvResultEnc (ℓ := ℓ))) ρ) =
      let sR := Env.get (.cons (optRr.map (recvResultEnc (ℓ := ℓ))) ρ) σVar
      let i := Env.get (.cons (optRr.map (recvResultEnc (ℓ := ℓ))) ρ) idxVar
      match optRr with
      | some (.accepted _ _ _) =>
        let newRem := if !im.bobAcc then mRegId else im.bobRemoteRegId
        ((fun j => if j = i then some (wkgMetaToR (ℓ := ℓ) { im with bobRemoteRegId := newRem, bobAcc := true })
          else sR.1 j), sR.2)
      | _ => sR := by
  cases optRr with
  | none => rfl
  | some rr =>
    cases rr with
    | rejected => rfl
    | accepted _ _ _ =>
      simp only [Option.map_some, recvResultEnc] at hInst hReg
      simp only [cliBobUpdateStateKeygenExpr, Option.map_some, recvResultEnc, Expr.eval, Expr.v0,
        env_get_zero, env_get_succ, hInst, hReg]; rfl

private theorem option_map_recvResultDec_enc {ℓ : ℕ} (o : Option (RecvResult (Plain ℓ))) :
    (o.map (recvResultEnc (ℓ := ℓ))).map (recvResultDec (ℓ := ℓ)) = o := by
  cases o with | none => rfl | some r => simp [recvResultDec_recvResultEnc]

local macro "sm_none_dl" i:ident log:ident hσNone:ident hCont:ident p:term "," arg:term : tactic => `(tactic| (
  simp only [cliQuery, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind];
  rw [sim_logDrv_compQuery_dl _ _ $i $p $arg (by simp [Expr.eval, eval_adapterPureOp, CryptoGames.SM.partyEnc]),
    logDrvImpl_sm_none $log $hσNone];
  simp only [bhModelSmDefault, map_pure, pure_bind, Option.map_none]
  try (change _ =ᵈ _ ((cliAliceUpdateStateKeygenExpr _ _).eval (.cons (Option.map recvResultEnc none) _)) _ _;
       rw [eval_cliAliceUpdateStateKeygenExpr]; simp only [env_get_zero, env_get_succ]);
  exact $hCont none))

local macro "sm_none_ij" i:ident log:ident hσNone:ident hCont:ident p:term "," arg:term : tactic => `(tactic| (
  simp only [cliQuery, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind];
  rw [sim_logDrv_compQuery_ij _ _ $i $p $arg (by simp [Expr.eval, eval_adapterPureOp, CryptoGames.SM.partyEnc]),
    logDrvImpl_sm_none $log $hσNone];
  simp only [bhModelSmDefault, map_pure, pure_bind, Option.map_none]
  try (change _ =ᵈ _ ((cliAliceUpdateStateKeygenExpr _ _).eval (.cons (Option.map recvResultEnc none) _)) _ _;
       rw [eval_cliAliceUpdateStateKeygenExpr]; simp only [env_get_zero, env_get_succ]);
  exact $hCont none))

local macro "sm_oob_close" hLNone:ident hlt:ident hCont:ident : tactic => `(tactic| (
  dsimp only [wkgHandle]
  have _hLN := $hLNone
  have _hlt := $hlt
  rw [_hLN]
  simp only [cliAdapterHop1KeygenHandle, adapterNoneSmRespExpr, e2eBhAdapterCodec,
    e2eAdapterCodec, smQenc, smRdec, comp_eval_caseSum, comp_eval_ite, comp_eval_ret,
    Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ, _hlt, decide_false,
    Bool.false_eq_true, ↓reduceIte, simulateQ_pure, StateT.run_pure, map_pure, pure_bind,
    Option.map_none];
  exact $hCont none))

private theorem hopB_step_sm_none {ctx : HopBCtx} {b : QueryBudget} {qStart usedOn usedStart : ℕ} {β : Type}
    {w : WkgState ctx.S} {sL : CliAdapterState ctx.S}
    {sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote}
    {σ : BHE2EDrvState ctx.S ctx.ℓ} {log : List (BitVec 512)}
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ) (i : ℕ)
    (sq : (CryptoGames.SM.spec BinState (Plain ctx.ℓ) (BitVec 512) Bytes).Domain)
    (hNo : ¬ (i < qStart) ∨ w.insts i = none) {contL contR}
    (hCont : ∀ r, contL r w sL σ log =ᵈ contR r sR σ log) :
    HopBStepEq ctx b qStart (β := β) w sL sR σ log (.inr ⟨i, sq⟩) contL contR := by
  have hLNone : ∀ (defV : (CryptoGames.SM.spec BinState (Plain ctx.ℓ) (BitVec 512) Bytes).Range sq)
      (f : WkgState ctx.S → WkgInstMeta →
        StateT (WkgState ctx.S) (OracleComp (cliGameSpec ctx.S ctx.ℓ (BitVec 512))) _),
      ((wkgWithInst qStart i defV f).run w) = pure (defV, w) := fun defV f => by
    unfold wkgWithInst
    rcases hNo with hGe | hNone
    · simp [hGe, StateT.run_pure]
    · by_cases hlt : i < qStart <;> simp [hlt, hNone, StateT.run_bind, StateT.run_get, StateT.run_pure]
  dsimp only [HopBStepEq, reassocImpl]
  rw [sim_handlerR_game_query]
  by_cases hlt : i < qStart
  · have hNoneW : w.insts i = none := hNo.resolve_left (not_not.mpr hlt)
    have ⟨hsRNone, hσNone⟩ : sR.1 i = none ∧ σ.insts[i]? = none := by
      rcases hInv.inst_sync i with hN | ⟨_, _, _, _, hw, _⟩
      · exact ⟨hN.2.2.1, hN.2.2.2.2.1⟩
      · rw [hNoneW] at hw
        cases hw
    rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
    · dsimp only [wkgHandle]
      rw [hLNone]
      simp only [cliAdapterHop1KeygenHandle, cliAdapterSmDispatchKeygen, cliAdapterTrArmKeygen,
        adapterNoneSmRespExpr, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, smRdec,
        comp_eval_caseSum, comp_eval_ite, comp_eval_caseOpt, comp_eval_ret, Expr.eval,
        Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ, hlt, decide_true, ↓reduceIte,
        hsRNone, simulateQ_pure, StateT.run_pure, map_pure, pure_bind]; exact hCont none
    · dsimp only [wkgHandle]
      rw [hLNone]
      simp only [cliAdapterHop1KeygenHandle, cliAdapterSmDispatchKeygen, cliAdapterChArmKeygen,
        adapterNoneSmRespExpr, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, smRdec,
        comp_eval_caseSum, comp_eval_ite, comp_eval_caseOpt, comp_eval_ret, Expr.eval,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, env_get_zero, env_get_succ, hlt, decide_true,
        ↓reduceIte, hsRNone, simulateQ_pure, StateT.run_pure, map_pure, pure_bind]; exact hCont none
    · cases p with
      | B =>
        dsimp only [wkgHandle]
        rw [hLNone]
        simp only [cliAdapterHop1KeygenHandle, cliAdapterSmDispatchKeygen, cliAdapterDlArmKeygen,
          adapterNoneSmRespExpr, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, smRdec, partyToBool,
          comp_eval_caseSum, comp_eval_ite, comp_eval_caseOpt, comp_eval_ret, Expr.eval,
          Expr.v0, Expr.v3, Expr.v4, env_get_zero, env_get_succ, hlt, decide_true, ↓reduceIte,
          hsRNone, simulateQ_pure, StateT.run_pure, map_pure, pure_bind, Option.map_none]; exact hCont none
      | A =>
        dsimp only [wkgHandle]
        rw [hLNone]
        simp only [cliAdapterHop1KeygenHandle, cliAdapterSmDispatchKeygen, cliAdapterDlArmKeygen,
          adapterNoneSmRespExpr, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, smRdec, partyToBool,
          comp_eval_caseSum, comp_eval_ite, comp_eval_caseOpt, comp_eval_bind, comp_eval_ret,
          Expr.eval, Expr.v0, Expr.v1, Expr.v3, Expr.v4, Expr.v5, env_get_zero, env_get_succ,
          hlt, decide_true, Bool.false_eq_true, ↓reduceIte, eval_adapterPureOp,
          eval_isEmptyBytesExpr, simulateQ_pure, StateT.run_pure, pure_bind]
        cases E2EPureOp.eval ctx.ℓ .splitWhisperWire c with
        | none =>
          cases c.isEmpty
          · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure, StateT.run_pure, map_pure,
              pure_bind, Option.map_none]; exact hCont none
          · simp only [↓reduceIte]
            sm_none_dl i log hσNone hCont .A, c
        | some body =>
          cases he : body.isEmpty
          · simp only [he, Bool.false_eq_true, ↓reduceIte]
            sm_none_dl i log hσNone hCont .A, body
          · simp only [he, ↓reduceIte, simulateQ_pure, StateT.run_pure, map_pure, pure_bind,
              Option.map_none]; exact hCont none
    · cases p with
      | B =>
        dsimp only [wkgHandle]
        rw [hLNone]
        simp only [cliAdapterHop1KeygenHandle, cliAdapterSmDispatchKeygen, cliAdapterIjArmKeygen,
          adapterNoneSmRespExpr, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, smRdec, partyToBool,
          comp_eval_caseSum, comp_eval_ite, comp_eval_caseOpt, comp_eval_bind, comp_eval_ret,
          Expr.eval, Expr.v0, Expr.v1, Expr.v4, Expr.v5, Expr.v6, env_get_zero, env_get_succ,
          hlt, decide_true, ↓reduceIte, eval_adapterPureOp, eval_isEmptyBytesExpr,
          eval_capOkBytesExpr, hsRNone, simulateQ_pure, StateT.run_pure, pure_bind]
        cases E2EPureOp.eval ctx.ℓ .splitWhisperWire c with
        | none =>
          cases E2EPureOp.eval ctx.ℓ .parsePreKeyWire c with
          | none => sm_none_ij i log hσNone hCont .B, (E2EPureOp.eval ctx.ℓ .wrapWhisperWire c)
          | some pk =>
            by_cases hcap : (Nat.ble c.length stdinCapBytes &&
                E2EPureOp.eval ctx.ℓ .checkShortCiphertext (c, some pk.2.2)) = true
            · simp only [hcap, ↓reduceIte, simulateQ_pure, StateT.run_pure, map_pure, pure_bind,
                Option.map_none]; exact hCont none
            · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
              sm_none_ij i log hσNone hCont .B, (E2EPureOp.eval ctx.ℓ .wrapWhisperWire c)
        | some body =>
          by_cases hcap : (Nat.ble c.length stdinCapBytes &&
              E2EPureOp.eval ctx.ℓ .checkShortCiphertext (c, none)) = true
          · simp only [hcap, ↓reduceIte]
            cases E2EPureOp.eval ctx.ℓ .parsePreKeyWire body with
            | none =>
              cases body.isEmpty
              · simp only [Bool.false_eq_true, ↓reduceIte]
                sm_none_ij i log hσNone hCont .B, body
              · simp only [↓reduceIte]
                sm_none_ij i log hσNone hCont .B, (E2EPureOp.eval ctx.ℓ .wrapWhisperWire c)
            | some _ => sm_none_ij i log hσNone hCont .B, (E2EPureOp.eval ctx.ℓ .wrapWhisperWire body)
          · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
            sm_none_ij i log hσNone hCont .B, (E2EPureOp.eval ctx.ℓ .wrapWhisperWire c)
      | A =>
        dsimp only [wkgHandle]
        rw [hLNone]
        simp only [cliAdapterHop1KeygenHandle, cliAdapterSmDispatchKeygen, cliAdapterIjArmKeygen,
          adapterNoneSmRespExpr, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, smRdec, partyToBool,
          comp_eval_caseSum, comp_eval_ite, comp_eval_caseOpt, comp_eval_bind, comp_eval_ret,
          Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v5, Expr.v6, env_get_zero, env_get_succ,
          hlt, decide_true, Bool.false_eq_true, ↓reduceIte, eval_adapterPureOp,
          eval_isEmptyBytesExpr, eval_capOkBytesExpr, simulateQ_pure, StateT.run_pure, pure_bind]
        cases E2EPureOp.eval ctx.ℓ .splitWhisperWire c with
        | none => exact hCont none
        | some body =>
          by_cases hcap : (Nat.ble c.length stdinCapBytes &&
              E2EPureOp.eval ctx.ℓ .checkShortCiphertext (c, none)) = true
          · simp only [hcap, ↓reduceIte]
            cases E2EPureOp.eval ctx.ℓ .parsePreKeyWire body with
            | none =>
              cases body.isEmpty
              · simp only [Bool.false_eq_true, ↓reduceIte]
                sm_none_ij i log hσNone hCont .A, body
              · simp only [↓reduceIte]
                sm_none_ij i log hσNone hCont .A, (E2EPureOp.eval ctx.ℓ .wrapWhisperWire c)
            | some _ => sm_none_ij i log hσNone hCont .A, (E2EPureOp.eval ctx.ℓ .wrapWhisperWire body)
          · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
            exact hCont none
    · dsimp only [wkgHandle]
      rw [hLNone]
      simp only [cliAdapterHop1KeygenHandle, cliAdapterSmDispatchKeygen, adapterCrArm,
        adapterNoneSmRespExpr, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, smRdec,
        comp_eval_caseSum, comp_eval_ite, comp_eval_caseOpt, comp_eval_ret, Expr.eval,
        Expr.v0, Expr.v4, Expr.v5, env_get_zero, env_get_succ, hlt, decide_true, ↓reduceIte,
        hsRNone, simulateQ_pure, StateT.run_pure, map_pure, pure_bind, Option.map_none]; exact hCont none
  · rcases sq with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨p, _⟩) | ⟨p, _⟩) | _
    · sm_oob_close hLNone hlt hCont
    · sm_oob_close hLNone hlt hCont
    · cases p <;> sm_oob_close hLNone hlt hCont
    · cases p <;> sm_oob_close hLNone hlt hCont
    · sm_oob_close hLNone hlt hCont

private theorem hopB_send_wrap_eq {S : Setup} {ℓ : ℕ}
    {im : WkgInstMeta} {instL : BHAdapterInstMeta S} {ct : Bytes}
    (haL : instL.aliceAcked = false) (hLen : ct.length ≤ 32 * (ℓ / 32) + 450) :
    (E2EPureOp.eval ℓ .wrapWhisperWire ct = bhShallowWrapWhisper ct) ∧
    ((match bhDecodePreKeyMsgE (bhWrapSendOut instL .A ct) with
        | some m0 => wirePrekey :: (bhExpectedPreKeyMsg im.randRegIdA im.hdr1 m0.inner).bytes
        | none => bhWrapSendOut instL .A ct) =
      E2EPureOp.eval ℓ .wrapPreKeyWire (im.randRegIdA, (hdrV (ℓ := ℓ) im.hdr1, ct))) := by
  refine ⟨by simpa [e2ePureOps, bhShallowWrapWhisper] using e2ePureOps_eval_wrapWhisperWire_lossless ℓ ct (by omega), ?_⟩
  have hPkw : E2EPureOp.eval ℓ .wrapPreKeyWire (im.randRegIdA, (hdrV (ℓ := ℓ) im.hdr1, ct)) =
      if ct.isEmpty then [] else wirePrekey :: (bhExpectedPreKeyMsg im.randRegIdA im.hdr1 ct).bytes := by
    simpa only [e2ePureOps, hdrOfV_hdrV, e2eExpectedPreKeyMsg_eq] using
      e2ePureOps_eval_wrapPreKeyWire_lossless ℓ im.randRegIdA (hdrV (ℓ := ℓ) im.hdr1) ct (by omega)
  rw [hPkw]
  cases ct with
  | nil => simp [bhWrapSendOut, bhDecodePreKeyMsgE_nil]
  | cons b0 bs =>
    have hInEq : (bhExpectedPreKeyMsg (bhInitRegId instL.sid) instL.hdr (b0 :: bs)).inner = b0 :: bs := rfl
    simp [bhWrapSendOut, bhAlicePreKeyMsgE, haL, bhDecodePreKeyMsgE_wirePrekey, hInEq]

private theorem hopB_step_sm_tr {ctx : HopBCtx} {b : QueryBudget} {qStart usedOn usedStart : ℕ} {β : Type}
    {w : WkgState ctx.S} {sL : CliAdapterState ctx.S}
    {sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote}
    {σ : BHE2EDrvState ctx.S ctx.ℓ} {log : List (BitVec 512)}
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ) (i : ℕ) (hlt : i < qStart)
    {im : WkgInstMeta} (hwi : w.insts i = some im) (p : Party) (m : Plain ctx.ℓ) (r : Option (BitVec 512))
    {contL contR}
    (hCont : ∀ res σ' log', HopBInv ctx usedOn usedStart w sL sR σ' →
      contL res w sL σ' log' =ᵈ contR res sR σ' log') :
    HopBStepEq ctx b qStart (β := β) w sL sR σ log
      (.inr ⟨i, .inl (.inl (.inl (.inl (p, m, r))))⟩) contL contR := by
  rcases hInv.inst_sync i with hN | ⟨im0, instL, _, _, hw, hsL, hsR, _, _, _, _, _, _, _, _, haL, hAckL, hAckR, _, _⟩
  · rw [hwi] at hN
    cases hN.1
  · rw [hwi] at hw
    injection hw with hEq
    subst hEq
    dsimp only [HopBStepEq, wkgHandle, wkgWithInst, reassocImpl]
    rw [sim_handlerR_game_query]
    simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
      StateT.run_get, StateT.run_lift, hwi, simulateQ_bind, sim_reassoc_query, reassocImpl,
      cliAdapterHop1KeygenHandle, cliAdapterSmDispatchKeygen, cliAdapterTrArmKeygen,
      adapterNoneSmRespExpr, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, smRdec,
      comp_eval_caseSum, comp_eval_ite, comp_eval_caseOpt, comp_eval_bind, comp_eval_ret,
      Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, env_get_zero, env_get_succ,
      hsR, cliQuery, bind_assoc, pure_bind]
    rw [sim_bhL_game_query, sim_logDrv_compQuery_tr _ _ i p m r
      (by simp [Expr.eval, partyToBool, CryptoGames.SM.partyEnc]; cases p <;> rfl)]
    simp only [bhShallowAdapterGameStep, hsL, simulateQ_bind, StateT.run_bind,
      sim_logDrv_bhShallowQueryTarget, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    refine evalDistEq_bind_support _ fun ⟨optCt, σ₁, log₁⟩ hm => ?_
    have hInv1 := hopBInv_after_sm_same hInv i _ hm (Or.inl rfl)
    cases optCt with
    | none =>
      simp only [StateT.run_pure, simulateQ_pure, pure_bind]
      exact hCont none σ₁ log₁ hInv1
    | some ct =>
      simp only [eval_adapterPureOp, Expr.eval, env_get_zero, env_get_succ, wkgMetaToR, hAckL, hAckR,
        StateT.run_pure, simulateQ_pure, pure_bind]
      have ⟨hWh, hPk⟩ := hopB_send_wrap_eq (im := im) haL (logDrvImpl_send_ct_len_le (Or.inl ⟨p, m, r, rfl⟩) rfl hm)
      cases p with
      | B => simp only [CryptoGames.SM.partyEnc, partyToBool, beq_self_eq_true, Bool.true_or, ↓reduceIte,
          StateT.run_pure, simulateQ_pure, pure_bind, hWh]; exact hCont _ σ₁ log₁ hInv1
      | A =>
        cases hAck : im.aliceAcked with
        | true => simp only [CryptoGames.SM.partyEnc, partyToBool, Bool.or_true, Bool.false_eq_true, ↓reduceIte,
            StateT.run_pure, simulateQ_pure, pure_bind, hWh]; exact hCont _ σ₁ log₁ hInv1
        | false =>
          simp only [CryptoGames.SM.partyEnc, partyToBool, Bool.false_eq_true, ↓reduceIte, ← hPk]
          cases bhDecodePreKeyMsgE (bhWrapSendOut instL .A ct) <;> exact hCont _ σ₁ log₁ hInv1

private theorem hopB_step_sm_ch {ctx : HopBCtx} {b : QueryBudget} {qStart usedOn usedStart : ℕ} {β : Type}
    {w : WkgState ctx.S} {sL : CliAdapterState ctx.S}
    {sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote}
    {σ : BHE2EDrvState ctx.S ctx.ℓ} {log : List (BitVec 512)}
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ) (i : ℕ) (hlt : i < qStart)
    {im : WkgInstMeta} (hwi : w.insts i = some im) (p : Party) (m0 m1 : Plain ctx.ℓ) (r : Option (BitVec 512))
    {contL contR}
    (hCont : ∀ res σ' log', HopBInv ctx usedOn usedStart w sL sR σ' →
      contL res w sL σ' log' =ᵈ contR res sR σ' log') :
    HopBStepEq ctx b qStart (β := β) w sL sR σ log
      (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, r))))⟩) contL contR := by
  rcases hInv.inst_sync i with hN | ⟨im0, instL, _, _, hw, hsL, hsR, _, _, _, _, _, _, _, _, haL, hAckL, hAckR, _, _⟩
  · rw [hwi] at hN
    cases hN.1
  · rw [hwi] at hw
    injection hw with hEq
    subst hEq
    dsimp only [HopBStepEq, wkgHandle, wkgWithInst, reassocImpl]
    rw [sim_handlerR_game_query]
    simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
      StateT.run_get, StateT.run_lift, hwi, simulateQ_bind, sim_reassoc_query, reassocImpl,
      cliAdapterHop1KeygenHandle, cliAdapterSmDispatchKeygen, cliAdapterChArmKeygen,
      adapterNoneSmRespExpr, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, smRdec,
      comp_eval_caseSum, comp_eval_ite, comp_eval_caseOpt, comp_eval_bind, comp_eval_ret,
      Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v5, Expr.v6, env_get_zero, env_get_succ,
      hsR, cliQuery, bind_assoc, pure_bind]
    rw [sim_bhL_game_query, sim_logDrv_compQuery_ch _ _ i p m0 m1 r
      (by simp [Expr.eval, partyToBool, CryptoGames.SM.partyEnc]; cases p <;> rfl)]
    simp only [bhShallowAdapterGameStep, hsL, simulateQ_bind, StateT.run_bind,
      sim_logDrv_bhShallowQueryTarget, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    refine evalDistEq_bind_support _ fun ⟨optCt, σ₁, log₁⟩ hm => ?_
    have hInv1 := hopBInv_after_sm_same hInv i _ hm (Or.inl rfl)
    cases optCt with
    | none =>
      simp only [StateT.run_pure, simulateQ_pure, pure_bind]
      exact hCont none σ₁ log₁ hInv1
    | some ct =>
      simp only [eval_adapterPureOp, Expr.eval, env_get_zero, env_get_succ, wkgMetaToR, hAckL, hAckR,
        StateT.run_pure, simulateQ_pure, pure_bind]
      have ⟨hWh, hPk⟩ := hopB_send_wrap_eq (im := im) haL (logDrvImpl_send_ct_len_le (Or.inr ⟨p, m0, m1, r,
        rfl⟩) rfl hm)
      cases p with
      | B => simp only [CryptoGames.SM.partyEnc, partyToBool, beq_self_eq_true, Bool.true_or, ↓reduceIte,
          StateT.run_pure, simulateQ_pure, pure_bind, hWh]; exact hCont _ σ₁ log₁ hInv1
      | A =>
        cases hAck : im.aliceAcked with
        | true => simp only [CryptoGames.SM.partyEnc, partyToBool, Bool.or_true, Bool.false_eq_true, ↓reduceIte,
            StateT.run_pure, simulateQ_pure, pure_bind, hWh]; exact hCont _ σ₁ log₁ hInv1
        | false =>
          simp only [CryptoGames.SM.partyEnc, partyToBool, Bool.false_eq_true, ↓reduceIte, ← hPk]
          cases bhDecodePreKeyMsgE (bhWrapSendOut instL .A ct) <;> exact hCont _ σ₁ log₁ hInv1

private theorem hopB_step_sm_cr {ctx : HopBCtx} {b : QueryBudget} {qStart usedOn usedStart : ℕ} {β : Type}
    {w : WkgState ctx.S} {sL : CliAdapterState ctx.S}
    {sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote}
    {σ : BHE2EDrvState ctx.S ctx.ℓ} {log : List (BitVec 512)}
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ) (i : ℕ) (hlt : i < qStart)
    {im : WkgInstMeta} (hwi : w.insts i = some im) (p : Party) {contL contR}
    (hCont : ∀ res σ' log', HopBInv ctx usedOn usedStart w sL sR σ' →
      contL res w sL σ' log' =ᵈ contR res sR σ' log') :
    HopBStepEq ctx b qStart (β := β) w sL sR σ log (.inr ⟨i, .inr p⟩) contL contR := by
  rcases hInv.inst_sync i with hN | ⟨im0, instL, _, _, hw, hsL, hsR, _⟩
  · rw [hwi] at hN
    cases hN.1
  · rw [hwi] at hw
    injection hw with hEq
    subst hEq
    dsimp only [HopBStepEq, wkgHandle, wkgWithInst, reassocImpl]
    rw [sim_handlerR_game_query]
    simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
      StateT.run_get, StateT.run_lift, hwi, simulateQ_bind, sim_reassoc_query, reassocImpl,
      cliAdapterHop1KeygenHandle, cliAdapterSmDispatchKeygen, adapterCrArm, adapterNoneSmRespExpr,
      e2eBhAdapterCodec, e2eAdapterCodec, smQenc, smRdec, comp_eval_caseSum, comp_eval_ite,
      comp_eval_caseOpt, comp_eval_bind, comp_eval_ret, Expr.eval, Expr.v0, Expr.v1, Expr.v2,
      Expr.v4, Expr.v5, env_get_zero, env_get_succ, hsR, bind_assoc, pure_bind]
    rw [sim_bhL_game_query, sim_logDrv_compQuery_cr _ _ i p
      (by simp [Expr.eval, partyToBool, CryptoGames.SM.partyEnc]; cases p <;> rfl)]
    simp only [bhShallowAdapterGameStep, hsL, simulateQ_bind, StateT.run_bind,
      sim_logDrv_bhShallowQueryTarget, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    refine evalDistEq_bind_support _ fun ⟨optG, σ₁, log₁⟩ hm => ?_
    have hInv1 := hopBInv_after_sm_same hInv i (.inr p) hm (Or.inl rfl)
    cases optG with
    | none =>
      simp only [StateT.run_pure, simulateQ_pure, pure_bind, Option.map_none]
      exact hCont none σ₁ log₁ hInv1
    | some g =>
      obtain ⟨hPR, hPty⟩ := bhE2EStepLocalSm_cr_partyReachInv_and_partyEq hInv.reach hInv.wire i p hm
      have hEq := cr_rewrap_eq_e2eEncodeSessionRecord (ℓ := ctx.ℓ) im instL p g hPR hPty
      simp only [StateT.run_pure, simulateQ_pure, pure_bind, Option.map_some, id_eq,
        eval_adapterPureOp, E2EPureOp.eval, wkgMetaToR]
      dsimp only at hEq
      cases p <;> (dsimp only at hEq ⊢; rw [hEq]; exact hCont _ σ₁ log₁ hInv1)

local macro "hopB_alice_ack_tac" optRr:ident "," hInvSame:term "," hInvAck:term "," hCont:ident : tactic =>
  `(tactic| (
    have _hIS := $hInvSame
    have _hIA := $hInvAck
    cases $optRr:ident with
    | none =>
      simp only [bhShallowAliceUpdate, StateT.run_pure, simulateQ_pure, pure_bind]
      exact $hCont none _ _ _ _ _ _hIS
    | some _rr => cases _rr with
      | rejected =>
        simp only [bhShallowAliceUpdate, StateT.run_pure, simulateQ_pure, pure_bind]
        exact $hCont (some .rejected) _ _ _ _ _ _hIS
      | accepted _t _k _m =>
        simp only [bhShallowAliceUpdate, StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure, pure_bind]
        exact $hCont (some (.accepted _t _k _m)) _ _ _ _ _ _hIA))

local macro "hopB_alice_not_acc_tac" optRr:ident "," hInv1:term "," hNotAcc:term "," hCont:ident : tactic =>
  `(tactic| (
    have _hI := $hInv1
    have _hN := $hNotAcc
    cases $optRr:ident with
    | none =>
      simp only [StateT.run_pure, simulateQ_pure, pure_bind, Option.map_none]
      exact $hCont none _ _ _ _ _ _hI
    | some _rr => cases _rr with
      | rejected =>
        simp only [StateT.run_pure, simulateQ_pure, pure_bind, Option.map_some, recvResultDec_recvResultEnc]
        exact $hCont (some .rejected) _ _ _ _ _ _hI
      | accepted _t _k _m => exact absurd rfl (_hN _t _k _m)))

private theorem hopB_step_sm_dl_A {ctx : HopBCtx} {b : QueryBudget} {qStart usedOn usedStart : ℕ} {β : Type}
    {w : WkgState ctx.S} {sL : CliAdapterState ctx.S}
    {sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote}
    {σ : BHE2EDrvState ctx.S ctx.ℓ} {log : List (BitVec 512)}
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ) (i : ℕ) (hlt : i < qStart)
    {im : WkgInstMeta} (hwi : w.insts i = some im) (c : Bytes) {contL contR}
    (hCont : ∀ res w' sL' sR' σ' log', HopBInv ctx usedOn usedStart w' sL' sR' σ' →
      contL res w' sL' σ' log' =ᵈ contR res sR' σ' log') :
    HopBStepEq ctx b qStart (β := β) w sL sR σ log (.inr ⟨i, .inl (.inl (.inr (.A, c)))⟩) contL contR := by
  dsimp only [HopBStepEq, wkgHandle, wkgWithInst, reassocImpl]
  rw [sim_handlerR_game_query]
  simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
    StateT.run_get, StateT.run_lift, hwi, simulateQ_bind, sim_reassoc_query, reassocImpl,
    cliAdapterHop1KeygenHandle, cliAdapterSmDispatchKeygen, cliAdapterDlArmKeygen,
    adapterNoneSmRespExpr, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, smRdec, partyToBool,
    comp_eval_caseSum, comp_eval_ite, comp_eval_caseOpt, comp_eval_bind, comp_eval_ret,
    Expr.eval, Expr.v0, Expr.v1, Expr.v3, Expr.v4, Expr.v5, env_get_zero, env_get_succ,
    eval_adapterPureOp, eval_isEmptyBytesExpr, bind_assoc, pure_bind]
  rw [sim_bhL_game_query]
  dsimp only [bhShallowAdapterGameStep]
  rw [show E2EPureOp.eval ctx.ℓ .splitWhisperWire c = bhShallowSplitWhisper c by cases c <;> rfl]
  cases bhShallowSplitWhisper c with
  | none =>
    cases c with
    | nil =>
      simp only [bhShallowWrapWhisper, bhShallowSplitWhisper, List.isEmpty_nil, ↓reduceIte,
        cliQuery, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        sim_logDrv_bhShallowQueryTarget, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      rw [sim_logDrv_compQuery_dl _ _ i .A [] (by simp [Expr.eval, CryptoGames.SM.partyEnc])]
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      refine evalDistEq_bind_support _ fun ⟨optRr, σ₁, log₁⟩ hm => ?_
      dsimp only
      hopB_alice_not_acc_tac optRr, (hopBInv_after_sm_same hInv i _ hm (Or.inl rfl)),
        (logDrvImpl_dl_alice_nil_not_accepted hm), hCont
    | cons _ _ =>
      have hne : (wireWhisper == wireWhisper) = true := by decide
      simp only [bhShallowWrapWhisper, bhShallowSplitWhisper, List.isEmpty_cons, Bool.false_eq_true,
        ↓reduceIte, hne, StateT.run_pure, simulateQ_pure, map_pure, pure_bind, Option.map_none]
      exact hCont none w sL sR σ log hInv
  | some body =>
    cases body with
    | nil =>
      simp only [bhShallowWrapWhisper, bhShallowSplitWhisper, List.isEmpty_nil, ↓reduceIte,
        StateT.run_pure, simulateQ_pure, map_pure, pure_bind, Option.map_none]
      exact hCont none w sL sR σ log hInv
    | cons b0 bs =>
      have hne : (wireWhisper == wireWhisper) = true := by decide
      simp only [bhShallowWrapWhisper, bhShallowSplitWhisper, List.isEmpty_cons, Bool.false_eq_true,
        ↓reduceIte, hne, cliQuery, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        sim_logDrv_bhShallowQueryTarget, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      rw [sim_logDrv_compQuery_dl _ _ i .A (b0 :: bs) (by simp [Expr.eval, CryptoGames.SM.partyEnc])]
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      refine evalDistEq_bind_support _ fun ⟨optRr, σ₁, log₁⟩ hm => ?_
      dsimp only
      rw [eval_cliAliceUpdateStateKeygenExpr, option_map_recvResultDec_enc]
      simp only [env_get_zero, env_get_succ]
      hopB_alice_ack_tac optRr, (hopBInv_after_sm_same hInv i _ hm (Or.inl rfl)),
        (hopBInv_after_sm_alice_ack hInv hwi _ rfl hm), hCont

private theorem hopB_step_sm_ij_A {ctx : HopBCtx} {b : QueryBudget} {qStart usedOn usedStart : ℕ} {β : Type}
    {w : WkgState ctx.S} {sL : CliAdapterState ctx.S}
    {sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote}
    {σ : BHE2EDrvState ctx.S ctx.ℓ} {log : List (BitVec 512)}
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ) (i : ℕ) (hlt : i < qStart)
    {im : WkgInstMeta} (hwi : w.insts i = some im) (c : Bytes) {contL contR}
    (hCont : ∀ res w' sL' sR' σ' log', HopBInv ctx usedOn usedStart w' sL' sR' σ' →
      contL res w' sL' σ' log' =ᵈ contR res sR' σ' log') :
    HopBStepEq ctx b qStart (β := β) w sL sR σ log (.inr ⟨i, .inl (.inr (.A, c))⟩) contL contR := by
  dsimp only [HopBStepEq, wkgHandle, wkgWithInst, reassocImpl]
  rw [sim_handlerR_game_query]
  simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
    StateT.run_get, StateT.run_lift, hwi, simulateQ_bind, sim_reassoc_query, reassocImpl,
    cliAdapterHop1KeygenHandle, cliAdapterSmDispatchKeygen, cliAdapterIjArmKeygen,
    adapterNoneSmRespExpr, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, smRdec, partyToBool,
    comp_eval_caseSum, comp_eval_ite, comp_eval_caseOpt, comp_eval_bind, comp_eval_ret,
    Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v5, Expr.v6, env_get_zero, env_get_succ,
    eval_adapterPureOp, eval_isEmptyBytesExpr, eval_capOkBytesExpr, bind_assoc, pure_bind]
  rw [sim_bhL_game_query]
  dsimp only [bhShallowAdapterGameStep]
  rw [show E2EPureOp.eval ctx.ℓ .splitWhisperWire c = bhShallowSplitWhisper c by cases c <;> rfl]
  cases hsp : bhShallowSplitWhisper c with
  | none =>
    simp only [StateT.run_pure, simulateQ_pure, map_pure, pure_bind, Option.map_none]
    exact hCont none w sL sR σ log hInv
  | some body =>
    rw [show E2EPureOp.eval ctx.ℓ .checkShortCiphertext (c, none) = shortCiphertext c by simp [E2EPureOp.eval],
      decide_le_eq_ble]
    by_cases hcap : (Nat.ble c.length stdinCapBytes && shortCiphertext c) = true
    · simp only [hcap, ↓reduceIte, eval_parsePreKeyWire_eq, bhShallowParsePreKey]
      cases bhDecodePreKeyMsgE body with
      | none =>
        simp only [Option.map_none]
        cases body with
        | nil =>
          have hcEq : c = [wireWhisper] := by
            cases c with
            | nil => cases hsp
            | cons t tl =>
              dsimp only [bhShallowSplitWhisper] at hsp
              split at hsp
              · next ht =>
                  injection hsp with htl
                  subst htl
                  rw [beq_iff_eq.mp ht]
              · cases hsp
          simp only [bhShallowWrapWhisper, bhShallowSplitWhisper, List.isEmpty_nil, ↓reduceIte,
            cliQuery, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
            sim_logDrv_bhShallowQueryTarget, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
          rw [sim_logDrv_compQuery_ij _ _ i .A (E2EPureOp.eval ctx.ℓ .wrapWhisperWire c)
              (by simp [Expr.eval, eval_adapterPureOp, CryptoGames.SM.partyEnc]),
            logDrvImpl_ij_wrapWhisperWire_eq hInv.wire log i .A c]
          simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
          refine evalDistEq_bind_support _ fun ⟨optRr, σ₁, log₁⟩ hm => ?_
          dsimp only
          hopB_alice_not_acc_tac optRr, (hopBInv_after_sm_same hInv i _ hm (Or.inl rfl)),
            (logDrvImpl_ij_alice_wireWhisper_not_accepted [wireWhisper] (hcEq ▸ hm)), hCont
        | cons b0 bs =>
          have hne : (wireWhisper == wireWhisper) = true := by decide
          simp only [bhShallowWrapWhisper, bhShallowSplitWhisper, List.isEmpty_cons, Bool.false_eq_true,
            ↓reduceIte, hne, cliQuery, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
            sim_logDrv_bhShallowQueryTarget, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
          rw [sim_logDrv_compQuery_ij _ _ i .A (b0 :: bs) (by simp [Expr.eval, CryptoGames.SM.partyEnc])]
          simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
          refine evalDistEq_bind_support _ fun ⟨optRr, σ₁, log₁⟩ hm => ?_
          dsimp only
          rw [eval_cliAliceUpdateStateKeygenExpr, option_map_recvResultDec_enc]
          simp only [env_get_zero, env_get_succ]
          hopB_alice_ack_tac optRr, (hopBInv_after_sm_same hInv i _ hm (Or.inl rfl)),
            (hopBInv_after_sm_alice_ack hInv hwi _ rfl hm), hCont
      | some _ =>
        simp only [Option.map_some, cliQuery, simulateQ_bind, simulateQ_pure, StateT.run_bind,
          StateT.run_pure, sim_logDrv_bhShallowQueryTarget, map_eq_bind_pure_comp,
          Function.comp_def, bind_assoc, pure_bind]
        rw [sim_logDrv_compQuery_ij _ _ i .A (E2EPureOp.eval ctx.ℓ .wrapWhisperWire body)
            (by simp [Expr.eval, eval_adapterPureOp, CryptoGames.SM.partyEnc]),
          logDrvImpl_ij_wrapWhisperWire_eq hInv.wire log i .A body]
        simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
        refine evalDistEq_bind_support _ fun ⟨optRr, σ₁, log₁⟩ hm => ?_
        dsimp only
        rw [eval_cliAliceUpdateStateKeygenExpr, option_map_recvResultDec_enc]
        simp only [env_get_zero, env_get_succ]
        hopB_alice_ack_tac optRr, (hopBInv_after_sm_same hInv i _ hm (Or.inl rfl)),
          (hopBInv_after_sm_alice_ack hInv hwi _ rfl hm), hCont
    · simp only [hcap, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure,
        pure_bind, Option.map_none]; exact hCont none w sL sR σ log hInv

private theorem wrapWhisperWire_nil_or_cons (ℓ : ℕ) (x : Bytes) :
    E2EPureOp.eval ℓ .wrapWhisperWire x = [] ∨
    ∃ r, E2EPureOp.eval ℓ .wrapWhisperWire x = wireWhisper :: r := by
  cases x with
  | nil => exact Or.inl rfl
  | cons b bs =>
    simp only [E2EPureOp.eval, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨m, hm⟩ : ∃ m, 32 * (2 * (ℓ / 32) + 26) = m + 1 := ⟨32 * (2 * (ℓ / 32) + 26) - 1, by omega⟩
    rw [hm, List.take_succ_cons]
    exact Or.inr ⟨_, rfl⟩

private theorem bhDecodePreKeyMsgE_bhShallowWrapWhisper_none (x : Bytes) :
    bhDecodePreKeyMsgE (bhShallowWrapWhisper x) = none := by
  cases x with | nil => rfl | cons b bs => exact bhDecodePreKeyMsgE_wireWhisper_cons (b :: bs)

private theorem bhPartneredInnerBytes_eq_some_inner {bobAcc : Bool} {regIdA : BitVec 32}
    {hdr : HandshakeHdr} {c inner : Bytes} {m : PreKeyMessageFields}
    (hdec : bhDecodePreKeyMsgE c = some m)
    (hpart : bhPartneredInnerBytes bobAcc regIdA hdr c = some inner) : inner = m.inner := by
  unfold bhPartneredInnerBytes at hpart
  rw [hdec] at hpart
  dsimp only at hpart
  split_ifs at hpart <;> exact (Option.some.inj hpart).symm

private theorem bhPartneredInnerBytes_true_hdr {regIdA : BitVec 32}
    {hdr : HandshakeHdr} {c inner : Bytes} {m : PreKeyMessageFields}
    (hdec : bhDecodePreKeyMsgE c = some m)
    (hpart : bhPartneredInnerBytes true regIdA hdr c = some inner) : bhHdrOfPreKeyMsg m = hdr := by
  unfold bhPartneredInnerBytes at hpart
  rw [hdec] at hpart
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpart
  split_ifs at hpart with hh
  exact beq_iff_eq.mp hh

private theorem inTransit_eq_none_of_wirePrekey {ℓ : ℕ}
    {gs : GameState (GhostState Bytes) (Plain ℓ) Bytes} (hW : GameWirePartyInv gs) (rest : Bytes) :
    gs.inTransit .A (wirePrekey :: rest) = none :=
  inTransit_eq_none_of_not_mem .A (wirePrekey :: rest) fun rec_ hmem hct =>
    ((hW.1 rec_ hmem).2 (by rw [hct]; simp)).2 rest hct

private theorem inTransit_eq_none_of_len_gt {ℓ : ℕ}
    {gs : GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (hW : GameWirePartyInv gs) {x : Bytes} (hlen : 32 * (ℓ / 32) + 450 < x.length) :
    gs.inTransit .A x = none :=
  inTransit_eq_none_of_not_mem .A x fun rec_ hmem hct => by
    have hok := (hW.1 rec_ hmem).1
    rw [hct] at hok
    omega

private theorem logDrvImpl_dl_bob_corr_abort {ctx : HopBCtx} {σ : BHE2EDrvState ctx.S ctx.ℓ}
    (log : List (BitVec 512)) (i : ℕ) {d : BHModelInst ctx.S ctx.ℓ} {drvIm : ModelDriverInstanceMeta ctx.S}
    (hClean : bhE2EDrvInstClean σ i = true) (hd : σ.insts[i]? = some d)
    (him : σ.instMeta[i]? = some drvIm) (hAcc : drvIm.bobAccepted = false)
    (hCorr : bhE2EInstIkACorr σ d = true) (c : Bytes) :
    (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩))).run (σ, log) =
      pure (none, ({ σ with instMeta := σ.instMeta.set i { drvIm with bobAccepted := true, ikACorrAtAccept := true } },
        log)) := by
  rw [logDrvImpl_sm]
  unfold bhE2EStepLocalSmCoinLogged
  simp only [hClean, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd, him, hAcc, hCorr,
    bhIsBobRecvSMQuery, Bool.not_false, Bool.and_true, WriterT.run_pure, map_pure, bhUnpackSmResp,
    List.empty_eq, List.append_nil]

private theorem logDrvImpl_dl_bob_gs_none {ctx : HopBCtx} {σ : BHE2EDrvState ctx.S ctx.ℓ}
    (log : List (BitVec 512)) (i : ℕ) {d : BHModelInst ctx.S ctx.ℓ} {drvIm : ModelDriverInstanceMeta ctx.S}
    (hClean : bhE2EDrvInstClean σ i = true) (hd : σ.insts[i]? = some d)
    (him : σ.instMeta[i]? = some drvIm) (hgs : d.gs = none)
    (hNoAbort : (!drvIm.bobAccepted && bhE2EInstIkACorr σ d) = false) (c : Bytes) :
    (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩))).run (σ, log) = pure (none, (σ, log)) := by
  rw [logDrvImpl_sm]
  unfold bhE2EStepLocalSmCoinLogged
  have hNo : (!drvIm.bobAccepted && true && bhE2EInstIkACorr σ d) = false := by
    simpa [Bool.and_true] using hNoAbort
  simp only [hClean, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd, him, bhIsBobRecvSMQuery,
    hNo, hgs, WriterT.run_pure, map_pure, bhUnpackSmResp, List.empty_eq, List.append_nil]

private theorem hopB_clean_bob_sync {S : Setup} {ℓ : ℕ} {σ : BHE2EDrvState S ℓ} {i : ℕ}
    {d : BHModelInst S ℓ} {drvIm : ModelDriverInstanceMeta S} {b : Bool}
    (hCl : bhE2EDrvInstClean σ i = true) (hd : σ.insts[i]? = some d) (him : σ.instMeta[i]? = some drvIm)
    (hBobSync : drvIm.ikACorrAtAccept = false → b = drvIm.bobAccepted) :
    drvIm.bobAccepted = b := by
  have hikF : drvIm.ikACorrAtAccept = false := by
    unfold bhE2EDrvInstClean at hCl
    rw [hd, him] at hCl
    cases h0 : drvIm.ikACorrAtAccept <;> simp [h0] at hCl ⊢
  exact (hBobSync hikF).symm

private theorem logDrvImpl_dl_bob_postacc_none {ctx : HopBCtx} {σ : BHE2EDrvState ctx.S ctx.ℓ}
    (log : List (BitVec 512)) (i : ℕ) {d : BHModelInst ctx.S ctx.ℓ} {drvIm : ModelDriverInstanceMeta ctx.S}
    (hd : σ.insts[i]? = some d) (him : σ.instMeta[i]? = some drvIm)
    (hBobSync : drvIm.ikACorrAtAccept = false → true = drvIm.bobAccepted) (c' : Bytes)
    (hNotIn : ∀ gs, d.gs = some gs →
      match bhDecodePreKeyMsgE c' with
      | some m' => bhHdrOfPreKeyMsg m' == d.hdr → gs.inTransit .A m'.inner = none
      | none => gs.inTransit .A c' = none) :
    (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inl (.inr (.B, c')))⟩))).run (σ, log) = pure (none, (σ, log)) := by
  cases hCl : bhE2EDrvInstClean σ i with
  | false => exact logDrvImpl_sm_unclean hCl _
  | true =>
    have hDrvAcc := hopB_clean_bob_sync hCl hd him hBobSync
    cases hgs : d.gs with
    | none => exact logDrvImpl_dl_bob_gs_none log i hCl hd him hgs (by simp [hDrvAcc]) c'
    | some gs => exact logDrvImpl_dl_not_in_trans_none log i hCl hd him hgs hDrvAcc c' (hNotIn gs hgs)

private theorem hopB_bob_discard_both {ctx : HopBCtx} {usedOn usedStart : ℕ} {β : Type}
    {w : WkgState ctx.S} {sL : CliAdapterState ctx.S}
    {sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote}
    {σ : BHE2EDrvState ctx.S ctx.ℓ} {log : List (BitVec 512)}
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ) (i : ℕ) {xR : Bytes}
    (hxR : xR = [] ∨ ∃ r, xR = wireWhisper :: r)
    {contL : Option (RecvResult (Plain ctx.ℓ)) → WkgState ctx.S → CliAdapterState ctx.S →
      BHE2EDrvState ctx.S ctx.ℓ → List (BitVec 512) → ProbComp β}
    {contR : Option (RecvResult (Plain ctx.ℓ)) → (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote →
      BHE2EDrvState ctx.S ctx.ℓ → List (BitVec 512) → ProbComp β}
    (hCont : ∀ σ', HopBInv ctx usedOn usedStart w sL sR σ' →
      contL none w sL σ' log =ᵈ contR none sR σ' log) :
    ((logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inr (.B, []))⟩))).run (σ, log) >>=
      fun y => contL none w sL y.2.1 y.2.2) =ᵈ
    ((logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inr (.B, xR))⟩))).run (σ, log) >>=
      fun y => contR none sR y.2.1 y.2.2) :=
  ((logDrvImpl_ij_bob_discard_evalDistEq (ctx := ctx) log i (Or.inl rfl)
      (fun st => contL none w sL st.1 st.2)).trans
    (hCont _ (hopBInv_after_bob_discard hInv i))).trans
    (logDrvImpl_ij_bob_discard_evalDistEq (ctx := ctx) log i hxR
      (fun st => contR none sR st.1 st.2)).symm

local macro "bob_eval_none_close" contR:ident im:ident m:ident log:ident hCont:ident w:ident sL:ident sR:ident
  hBob:ident "," hInvTarget:term : tactic => `(tactic| (
  change _ =ᵈ $contR none ((cliBobUpdateStateKeygenExpr _ _ _ _).eval
    (.cons (Option.map recvResultEnc none) _)) _ $log;
  have _hB := $hBob
  rw [eval_cliBobUpdateStateKeygenExpr (im := $im) (mRegId := ($m).regId)
    (hInst := by simp [wkgMetaToR, _hB]) (hReg := by simp)];
  simp only [env_get_zero, env_get_succ]
  exact $hCont none $w $sL $sR _ $log $hInvTarget))

local macro "bob_eval_none_close_hL" contR:ident im:ident m:ident log:ident hCont:ident w:ident sL:ident
  sR:ident hL:ident hBob:ident "," hInvTarget:term : tactic => `(tactic| (
  change _ =ᵈ $contR none ((cliBobUpdateStateKeygenExpr _ _ _ _).eval
    (.cons (Option.map recvResultEnc none) _)) _ $log;
  have _hB := $hBob
  rw [eval_cliBobUpdateStateKeygenExpr (im := $im) (mRegId := ($m).regId)
    (hInst := by simp [wkgMetaToR, _hB]) (hReg := by simp)];
  simp only [env_get_zero, env_get_succ]
  exact ($hL).trans ($hCont none $w $sL $sR _ $log $hInvTarget)))

local macro "dlB_discard_lhs" hsL:ident hInv:ident i:ident ctx:ident hCont:ident w:ident sL:ident sR:ident
  log:ident arg:term : tactic => `(tactic| (
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, simulateQ_bind,
    simulateQ_pure, sim_reassoc_query, reassocImpl, bind_assoc, pure_bind];
  have _hsL := $hsL
  rw [sim_bhL_game_query]
  simp only [bhShallowAdapterGameStep, _hsL, bhShallowParsePreKey, bhDecodePreKeyMsgE_nil,
    Option.map_none, bhShallowSplitWhisper, bhShallowWrapWhisper, List.isEmpty_nil,
    simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    sim_logDrv_bhShallowQueryTarget, bind_assoc, pure_bind];
  exact hopB_bob_discard_both $hInv $i (wrapWhisperWire_nil_or_cons ($ctx).ℓ $arg)
    (fun σ' h' => $hCont none $w $sL $sR σ' $log h')))

local macro "ijB_discard" ctx:ident i:ident c:ident hInv:ident hCont:ident log:ident : tactic => `(tactic| (
  simp only [cliQuery, StateT.run_bind, StateT.run_lift, StateT.run_pure, simulateQ_bind,
    simulateQ_pure, sim_reassoc_query, reassocImpl, map_eq_bind_pure_comp, Function.comp_def,
    bind_assoc, pure_bind, Option.map_none];
  rw [sim_bhL_game_query, sim_logDrv_compQuery_ij _ _ $i .B (E2EPureOp.eval ($ctx).ℓ .wrapWhisperWire $c)
    (by simp [Expr.eval, eval_adapterPureOp, CryptoGames.SM.partyEnc])];
  simp only [bhShallowAdapterGameStep, bhShallowSplitWhisper, bhShallowParsePreKey,
    bhDecodePreKeyMsgE_nil, Option.map_none, bhShallowWrapWhisper, List.isEmpty_nil,
    simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    sim_logDrv_bhShallowQueryTarget, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind];
  exact hopB_bob_discard_both $hInv $i (wrapWhisperWire_nil_or_cons ($ctx).ℓ $c)
    (fun σ' h' => $hCont none σ' $log h')))

local macro "ijB_postacc_close" hCont:ident hInv:ident i:ident hwi:ident hBob:ident : tactic => `(tactic| (
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  refine evalDistEq_bind_support _ fun ⟨optRr, σ₁, log₁⟩ hm => ?_;
  dsimp only
  rw [option_map_recvResultDec_enc]
  have _hwi := $hwi
  exact $hCont optRr σ₁ log₁ (hopBInv_after_sm_same $hInv $i _ hm
    (Or.inr (Or.inl fun im' hw' => by rw [_hwi] at hw'; cases hw'; exact $hBob)))))

private theorem hopB_step_sm_dl_B {ctx : HopBCtx} {b : QueryBudget} {qStart usedOn usedStart : ℕ} {β : Type}
    {w : WkgState ctx.S} {sL : CliAdapterState ctx.S}
    {sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote}
    {σ : BHE2EDrvState ctx.S ctx.ℓ} {log : List (BitVec 512)}
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ) (i : ℕ) (hlt : i < qStart)
    {im : WkgInstMeta} (hwi : w.insts i = some im) (c : Bytes) {contL contR}
    (hCont : ∀ res w' sL' sR' σ' log', HopBInv ctx usedOn usedStart w' sL' sR' σ' →
      contL res w' sL' σ' log' =ᵈ contR res sR' σ' log') :
    HopBStepEq ctx b qStart (β := β) w sL sR σ log (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩) contL contR := by
  rcases hInv.inst_sync i with hN | ⟨im0, instL, d, drvIm, hw, hsL, hsR, hsRo, hd, him,
      hhL, hhd, hrL, hrd, hh1, haL, hAckL, hAckR, hbL, hBobSync⟩
  · rw [hwi] at hN
    cases hN.1
  · rw [hwi] at hw
    injection hw with hEq
    subst hEq
    dsimp only [HopBStepEq, wkgHandle, wkgWithInst, reassocImpl]
    rw [sim_handlerR_game_query]
    simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
      StateT.run_get, hwi, cliAdapterHop1KeygenHandle, cliAdapterSmDispatchKeygen,
      cliAdapterDlArmKeygen, adapterNoneSmRespExpr, e2eBhAdapterCodec, e2eAdapterCodec, smQenc,
      smRdec, partyToBool, comp_eval_caseSum, comp_eval_ite, comp_eval_caseOpt, comp_eval_bind,
      comp_eval_ret, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
      env_get_zero, env_get_succ, hsR, hsRo, eval_adapterPureOp, eval_parsePreKeyWire_eq,
      eval_isEmptyBytesExpr, pure_bind]
    cases hdec : bhDecodePreKeyMsgE c with
    | none =>
      simp only [Option.map_none, StateT.run_bind, StateT.run_lift, StateT.run_pure,
        simulateQ_bind, simulateQ_pure, sim_reassoc_query, reassocImpl, bind_assoc, pure_bind]
      rw [sim_bhL_game_query]
      dsimp only [bhShallowAdapterGameStep, bhShallowParsePreKey]
      rw [hsL, hdec]
      simp only [Option.map_none]
      rw [show E2EPureOp.eval ctx.ℓ .splitWhisperWire c = bhShallowSplitWhisper c by cases c <;> rfl]
      cases bhShallowSplitWhisper c with
      | none =>
        simp only [cliQuery, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
          sim_logDrv_bhShallowQueryTarget, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
          pure_bind, Option.map_none]
        rw [sim_logDrv_compQuery_ij _ _ i .B (E2EPureOp.eval ctx.ℓ .wrapWhisperWire c)
            (by simp [Expr.eval, eval_adapterPureOp, CryptoGames.SM.partyEnc]),
          logDrvImpl_ij_wrapWhisperWire_eq hInv.wire log i .B c]
        simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
        exact evalDistEq_bind_support _ fun ⟨_, σ₁, log₁⟩ hm => hCont none w sL sR σ₁ log₁
          (hopBInv_after_sm_same hInv i _ hm (Or.inr (Or.inr (Or.inr ⟨_, rfl,
            bhDecodePreKeyMsgE_bhShallowWrapWhisper_none c⟩))))
      | some body =>
        dsimp only
        cases hdecB : bhDecodePreKeyMsgE body with
        | none =>
          simp only [Option.map_none]
          cases body with
          | nil =>
            simp only [bhShallowWrapWhisper, bhShallowSplitWhisper, List.isEmpty_nil, ↓reduceIte,
              cliQuery, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
              sim_logDrv_bhShallowQueryTarget, map_eq_bind_pure_comp, Function.comp_def,
              bind_assoc, pure_bind, Option.map_none]
            rw [sim_logDrv_compQuery_ij _ _ i .B (E2EPureOp.eval ctx.ℓ .wrapWhisperWire [])
                (by simp [Expr.eval, eval_adapterPureOp, CryptoGames.SM.partyEnc]),
              logDrvImpl_ij_wrapWhisperWire_eq hInv.wire log i .B []]
            simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
            exact evalDistEq_bind_support _ fun ⟨_, σ₁, log₁⟩ hm => hCont none w sL sR σ₁ log₁
              (hopBInv_after_sm_same hInv i _ hm (Or.inr (Or.inr (Or.inr ⟨_, rfl, rfl⟩))))
          | cons b0 bs =>
            have hne : (wireWhisper == wireWhisper) = true := by decide
            simp only [bhShallowWrapWhisper, bhShallowSplitWhisper, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, hne, cliQuery, simulateQ_bind, simulateQ_pure,
              StateT.run_bind, StateT.run_pure, sim_logDrv_bhShallowQueryTarget,
              map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
            rw [sim_logDrv_compQuery_dl _ _ i .B (b0 :: bs) (by simp [Expr.eval, CryptoGames.SM.partyEnc])]
            simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
            refine evalDistEq_bind_support _ fun ⟨optRr, σ₁, log₁⟩ hm => ?_
            dsimp only
            rw [option_map_recvResultDec_enc]
            exact hCont optRr w sL sR σ₁ log₁
              (hopBInv_after_sm_same hInv i _ hm (Or.inr (Or.inr (Or.inl ⟨_, rfl, hdecB⟩))))
        | some _ =>
          simp only [Option.map_some, cliQuery, simulateQ_bind, simulateQ_pure, StateT.run_bind,
            StateT.run_pure, sim_logDrv_bhShallowQueryTarget, map_eq_bind_pure_comp,
            Function.comp_def, bind_assoc, pure_bind, Option.map_none]
          rw [sim_logDrv_compQuery_ij _ _ i .B c (by simp [Expr.eval, CryptoGames.SM.partyEnc])]
          simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
          exact evalDistEq_bind_support _ fun ⟨_, σ₁, log₁⟩ hm => hCont none w sL sR σ₁ log₁
            (hopBInv_after_sm_same hInv i _ hm (Or.inr (Or.inr (Or.inr ⟨_, rfl, hdec⟩))))
    | some m =>
      simp only [Option.map_some]
      cases hEmpty : m.inner.isEmpty with
      | true =>
        simp only [↓reduceIte, cliQuery, simulateQ_bind, simulateQ_pure, StateT.run_bind,
          StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
          Option.map_none]
        rw [sim_logDrv_compQuery_ij _ _ i .B (E2EPureOp.eval ctx.ℓ .wrapWhisperWire m.inner)
          (by simp [Expr.eval, eval_adapterPureOp, CryptoGames.SM.partyEnc])]
        simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
        cases hPart : bhPartneredInnerBytes im.bobAcc im.randRegIdA im.hdr1 c with
        | none => dlB_discard_lhs hsL hInv i ctx hCont w sL sR log m.inner
        | some inner =>
          have hInEq := bhPartneredInnerBytes_eq_some_inner hdec hPart
          subst hInEq
          simp only [hEmpty, ↓reduceIte]
          dlB_discard_lhs hsL hInv i ctx hCont w sL sR log m.inner
      | false =>
        have hPartEq : E2EPureOp.eval ctx.ℓ .partneredInnerBytes
            (im.bobAcc, (im.randRegIdA, (hdrV (ℓ := ctx.ℓ) im.hdr1, c))) =
            bhPartneredInnerBytes im.bobAcc im.randRegIdA im.hdr1 c := by
          simp only [E2EPureOp.eval, hdrOfV_hdrV, e2ePartneredInnerBytes_eq_bh]
        simp only [Bool.false_eq_true, ↓reduceIte, wkgMetaToR, hPartEq]
        cases hPart : bhPartneredInnerBytes im.bobAcc im.randRegIdA im.hdr1 c with
        | none =>
          simp only [cliQuery, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
            Option.map_none, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
          rw [sim_logDrv_compQuery_ij _ _ i .B (E2EPureOp.eval ctx.ℓ .wrapWhisperWire c)
            (by simp [Expr.eval, eval_adapterPureOp, CryptoGames.SM.partyEnc])]
          simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
          dlB_discard_lhs hsL hInv i ctx hCont w sL sR log c
        | some inner =>
          have hInEq := bhPartneredInnerBytes_eq_some_inner hdec hPart
          subst hInEq
          have hInnerNe : m.inner ≠ [] := fun hnil => by
            rw [hnil] at hEmpty
            cases hEmpty
          let c0 : Bytes := wirePrekey :: (bhExpectedPreKeyMsg im.origRegIdA im.hdr0 m.inner).bytes
          let c0R : Bytes := E2EPureOp.eval ctx.ℓ .wrapPreKeyWire
            (im.origRegIdA, (hdrV (ℓ := ctx.ℓ) im.hdr0, m.inner))
          have hc0REq : c0R = c0.take (32 * (2 * (ctx.ℓ / 32) + 84)) := by
            simp only [c0R, c0, E2EPureOp.eval, hEmpty, Bool.false_eq_true, ↓reduceIte,
              hdrOfV_hdrV, e2eExpectedPreKeyMsg_eq]
          simp only [hEmpty, Bool.false_eq_true, ↓reduceIte, cliQuery, simulateQ_bind,
            simulateQ_pure, StateT.run_bind, StateT.run_pure, map_eq_bind_pure_comp,
            Function.comp_def, bind_assoc, pure_bind]
          rw [sim_logDrv_compQuery_dl _ _ i .B c0R (by
            dsimp only [adapterPureOp, Expr.rename, Function.comp_def]
            simp only [c0R, Expr.eval, e2eAdapterOps, _root_.ReductionDsl.Ops.sum, e2ePureOps,
              wkgMetaToOrig, env_get_zero, env_get_succ, CryptoGames.SM.partyEnc])]
          simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
          have hPostAccDiscardL : im.bobAcc = true →
              ((logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inr (.B, []))⟩))).run (σ, log) >>=
                fun y => contL none w sL y.2.1 y.2.2) =ᵈ contL none w sL σ log := fun hBob => by
            have hL := logDrvImpl_ij_bob_discard_evalDistEq (ctx := ctx) (σ := σ) log i (Or.inl rfl)
              (fun st => contL none w sL st.1 st.2)
            have hσEq : (if !bhE2EDrvInstClean σ i then σ
              else match σ.insts[i]?, σ.instMeta[i]? with
                | some d, some im => if !im.bobAccepted && bhE2EInstIkACorr σ d then
                    { σ with instMeta := σ.instMeta.set i ({ im with bobAccepted := true, ikACorrAtAccept := true }) } else σ
                | _, _ => σ) = σ := by
              cases hCl : bhE2EDrvInstClean σ i with
              | false => simp
              | true => simp [hd, him, hopB_clean_bob_sync hCl hd him (by rw [hBob] at hBobSync; exact hBobSync)]
            rwa [hσEq] at hL
          by_cases hLen : m.inner.length ≤ 32 * (ctx.ℓ / 32) + 512
          · have hc0Eq : c0R = c0 := by
              simpa only [c0R, c0, e2ePureOps, hEmpty, Bool.false_eq_true, ↓reduceIte,
                hdrOfV_hdrV, e2eExpectedPreKeyMsg_eq] using
                e2ePureOps_eval_wrapPreKeyWire_lossless ctx.ℓ im.origRegIdA (hdrV (ℓ := ctx.ℓ) im.hdr0) m.inner hLen
            rw [hc0Eq]
            cases hBob : im.bobAcc with
            | false =>
              have hC0In : (bhExpectedPreKeyMsg im.origRegIdA im.hdr0 m.inner).inner = m.inner := rfl
              have hww : (wireWhisper == wireWhisper) = true := by decide
              simp only [Bool.not_false, ↓reduceIte, StateT.run_bind, StateT.run_lift,
                simulateQ_bind, sim_reassoc_query, reassocImpl, bind_assoc, pure_bind]
              rw [sim_bhL_game_query]
              dsimp only [bhShallowAdapterGameStep, bhShallowParsePreKey]
              rw [hsL, bhDecodePreKeyMsgE_wirePrekey]
              simp only [Option.map_some, hC0In, bhShallowWrapWhisper, bhShallowSplitWhisper,
                hEmpty, Bool.false_eq_true, ↓reduceIte, hww, simulateQ_bind, simulateQ_pure,
                StateT.run_bind, StateT.run_pure, sim_logDrv_bhShallowQueryTarget, bind_assoc, pure_bind]
              refine evalDistEq_bind_support _ fun ⟨optRr, σ₁, log₁⟩ hm => ?_
              have hBobUp := hopBInv_after_sm_bob_preacc hInv hwi hsL hBob c0 m.regId hm
              rw [eval_cliBobUpdateStateKeygenExpr (im := im) (mRegId := m.regId)
                (hInst := by simp [wkgMetaToR, hBob]) (hReg := by simp), option_map_recvResultDec_enc]
              simp only [env_get_zero, env_get_succ, hBob, Bool.not_false, ↓reduceIte]
              cases optRr with
              | none =>
                simp only [StateT.run_pure, simulateQ_pure, pure_bind]
                exact hCont none w _ sR σ₁ log₁ hBobUp
              | some rr =>
                cases rr with
                | rejected =>
                  simp only [StateT.run_pure, simulateQ_pure, pure_bind]
                  exact hCont (some .rejected) w _ sR σ₁ log₁ hBobUp
                | accepted t k msg =>
                  simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure, pure_bind]
                  exact hCont (some (.accepted t k msg)) _ _ _ σ₁ log₁ hBobUp
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hBobSyncT : drvIm.ikACorrAtAccept = false → true = drvIm.bobAccepted := by
                simpa [hBob] using hBobSync
              have hC0Hdr : bhHdrOfPreKeyMsg (bhExpectedPreKeyMsg im.origRegIdA im.hdr0 m.inner) = d.hdr := by
                rw [hhd]
                exact bhHdrOfPreKeyMsg_expected_of_match im.origRegIdA im.hdr0 m m.inner
                  (hh1 ▸ bhPartneredInnerBytes_true_hdr hdec (by rwa [hBob] at hPart))
              have hSRSame : ((fun j => if j = i then some (wkgMetaToR (ℓ := ctx.ℓ)
                  { im with bobRemoteRegId := im.bobRemoteRegId, bobAcc := true }) else sR.1 j), sR.2) = sR := by
                have himEq : { im with bobRemoteRegId := im.bobRemoteRegId, bobAcc := true } = im := by
                  cases im
                  cases hBob
                  rfl
                rw [himEq]
                refine Prod.ext ?_ rfl
                funext j
                by_cases hj : j = i
                · subst hj
                  simp [hsR]
                · simp [hj]
              cases hPkIn : (bhDecodePreKeyMsgE m.inner).isSome with
              | true =>
                simp only [↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_pure,
                  simulateQ_bind, simulateQ_pure, sim_reassoc_query, reassocImpl, bind_assoc, pure_bind]
                rw [sim_bhL_game_query]
                simp only [bhShallowAdapterGameStep, hsL, bhShallowParsePreKey,
                  bhDecodePreKeyMsgE_nil, Option.map_none, bhShallowSplitWhisper,
                  bhShallowWrapWhisper, List.isEmpty_nil, simulateQ_bind, simulateQ_pure,
                  StateT.run_bind, StateT.run_pure, sim_logDrv_bhShallowQueryTarget, bind_assoc, pure_bind]
                have hRNone := logDrvImpl_dl_bob_postacc_none (ctx := ctx) log i hd him hBobSyncT c0 fun gs hgs => by
                  rw [bhDecodePreKeyMsgE_wirePrekey]
                  intro _
                  obtain ⟨mIn, hmIn⟩ := Option.isSome_iff_exists.mp hPkIn
                  change gs.inTransit .A m.inner = none
                  rw [bhDecodePreKeyMsgE_eq_bytes hmIn]
                  exact inTransit_eq_none_of_wirePrekey (hInv.wire d (List.mem_of_getElem? hd) gs hgs) _
                have hL := hPostAccDiscardL hBob
                rw [hRNone]
                simp only [pure_bind, Option.map_none]
                bob_eval_none_close_hL contR im m log hCont w sL sR hL hBob, hInv
              | false =>
                have hDecInNone : bhDecodePreKeyMsgE m.inner = none :=
                  Option.not_isSome_iff_eq_none.mp (by rw [hPkIn]; decide)
                have hww : (wireWhisper == wireWhisper) = true := by decide
                simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
                  StateT.run_pure, simulateQ_bind, simulateQ_pure, sim_reassoc_query, reassocImpl,
                  bind_assoc, pure_bind]
                rw [sim_bhL_game_query]
                dsimp only [bhShallowAdapterGameStep, bhShallowParsePreKey]
                rw [hsL, bhDecodePreKeyMsgE_wireWhisper_cons]
                simp only [Option.map_none, bhShallowSplitWhisper, hww, ↓reduceIte, hDecInNone]
                cases hmi : m.inner with
                | nil => exact absurd hmi hInnerNe
                | cons b0 bs =>
                  simp only [bhShallowWrapWhisper, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                    hww, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
                    sim_logDrv_bhShallowQueryTarget, bind_assoc, pure_bind]
                  have hQueryEq :
                      (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inl (.inr (.B, c0)))⟩))).run (σ, log) =
                      (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inl (.inr (.B, b0 :: bs)))⟩))).run (σ, log) := by
                    cases hCl : bhE2EDrvInstClean σ i with
                    | false =>
                      rw [logDrvImpl_sm_unclean hCl _, logDrvImpl_sm_unclean hCl _]
                      rfl
                    | true =>
                      exact logDrvImpl_dl_bob_postacc_unwrap_eq log i hCl hd him
                        (hopB_clean_bob_sync hCl hd him hBobSyncT) (bhDecodePreKeyMsgE_wirePrekey _)
                        hC0Hdr hmi (by rwa [hmi] at hDecInNone)
                  rw [hQueryEq]
                  refine evalDistEq_bind_support _ fun ⟨optRr, σ₁, log₁⟩ hm => ?_
                  rw [eval_cliBobUpdateStateKeygenExpr (im := im) (mRegId := m.regId)
                    (hInst := by simp [wkgMetaToR, hBob]) (hReg := by simp), option_map_recvResultDec_enc]
                  simp only [env_get_zero, env_get_succ, hBob, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  have hInv1 := hopBInv_after_sm_same hInv i _ hm
                    (Or.inr (Or.inl fun im' hw' => by rw [hwi] at hw'; cases hw'; exact hBob))
                  cases optRr with
                  | none => exact hCont none w sL sR σ₁ log₁ hInv1
                  | some rr =>
                    cases rr with
                    | rejected => exact hCont (some .rejected) w sL sR σ₁ log₁ hInv1
                    | accepted t k msg =>
                      rw [hSRSame]
                      exact hCont (some (.accepted t k msg)) w sL sR σ₁ log₁ hInv1
          · have hLenGt : 32 * (ctx.ℓ / 32) + 450 < m.inner.length := by omega
            have hC0RHead : ∃ rest, c0R = wirePrekey :: rest := by
              rw [hc0REq]
              obtain ⟨k, hk⟩ : ∃ k, 32 * (2 * (ctx.ℓ / 32) + 84) = k + 1 := ⟨32 * (2 * (ctx.ℓ / 32) + 84) - 1, by omega⟩
              rw [hk, List.take_succ_cons]
              exact ⟨_, rfl⟩
            have hC0RDec : ∀ m', bhDecodePreKeyMsgE c0R = some m' → m'.inner = m.inner := fun m' hm' => by
              rw [hc0REq] at hm'
              rw [bhDecodePreKeyMsgE_take_eq hm']
              rfl
            cases hBob : im.bobAcc with
            | false =>
              have hC0In : (bhExpectedPreKeyMsg im.origRegIdA im.hdr0 m.inner).inner = m.inner := rfl
              have hww : (wireWhisper == wireWhisper) = true := by decide
              simp only [Bool.not_false, ↓reduceIte, StateT.run_bind, StateT.run_lift,
                simulateQ_bind, sim_reassoc_query, reassocImpl, bind_assoc, pure_bind]
              rw [sim_bhL_game_query]
              dsimp only [bhShallowAdapterGameStep, bhShallowParsePreKey]
              rw [hsL, bhDecodePreKeyMsgE_wirePrekey]
              simp only [Option.map_some, hC0In, bhShallowWrapWhisper, bhShallowSplitWhisper,
                hEmpty, Bool.false_eq_true, ↓reduceIte, hww, simulateQ_bind, simulateQ_pure,
                StateT.run_bind, StateT.run_pure, sim_logDrv_bhShallowQueryTarget, bind_assoc, pure_bind]
              cases hCl : bhE2EDrvInstClean σ i with
              | false =>
                rw [logDrvImpl_sm_unclean hCl _, logDrvImpl_sm_unclean hCl _]
                simp only [bhShallowBobUpdate, pure_bind]
                bob_eval_none_close contR im m log hCont w sL sR hBob, hInv
              | true =>
                have hDrvF := hopB_clean_bob_sync hCl hd him (by rw [hBob] at hBobSync; exact hBobSync)
                cases hCorr : bhE2EInstIkACorr σ d with
                | true =>
                  rw [logDrvImpl_dl_bob_corr_abort log i hCl hd him hDrvF hCorr c0,
                    logDrvImpl_dl_bob_corr_abort log i hCl hd him hDrvF hCorr c0R]
                  simp only [bhShallowBobUpdate, StateT.run_pure, simulateQ_pure, pure_bind, Option.map_none]
                  have hInv' := hopBInv_after_bob_discard hInv i
                  simp only [hCl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd, him,
                    hDrvF, hCorr, Bool.not_false, Bool.and_true] at hInv'
                  bob_eval_none_close contR im m log hCont w sL sR hBob, hInv'
                | false =>
                  have hPreNone : ∀ c' (hc' : ∀ m', bhDecodePreKeyMsgE c' = some m' → m'.inner = m.inner),
                      (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inl (.inr (.B, c')))⟩))).run (σ, log) =
                        pure (none, (σ, log)) := fun c' hc' => by
                    cases hgs : d.gs with
                    | none => exact logDrvImpl_dl_bob_gs_none log i hCl hd him hgs (by simp [hCorr]) c'
                    | some gs =>
                      refine logDrvImpl_dl_bob_preacc_none log i hCl hd him hgs hDrvF hCorr c' fun m' hm' => ?_
                      rw [hc' m' hm']
                      exact inTransit_eq_none_of_len_gt (hInv.wire d (List.mem_of_getElem? hd) gs hgs) hLenGt
                  rw [hPreNone c0 (fun m' hm' => by
                        rw [bhDecodePreKeyMsgE_wirePrekey] at hm'; injection hm' with he; rw [← he]; rfl),
                    hPreNone c0R hC0RDec]
                  simp only [bhShallowBobUpdate, StateT.run_pure, simulateQ_pure, pure_bind, Option.map_none]
                  bob_eval_none_close contR im m log hCont w sL sR hBob, hInv
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hBobSyncT : drvIm.ikACorrAtAccept = false → true = drvIm.bobAccepted := by
                simpa [hBob] using hBobSync
              have hRNone := logDrvImpl_dl_bob_postacc_none (ctx := ctx) log i hd him hBobSyncT c0R fun gs hgs => by
                cases hdecR : bhDecodePreKeyMsgE c0R with
                | none =>
                  rcases hC0RHead with ⟨rest, hrest⟩
                  rw [hrest]
                  exact inTransit_eq_none_of_wirePrekey (hInv.wire d (List.mem_of_getElem? hd) gs hgs) rest
                | some m' =>
                  intro _
                  rw [hC0RDec m' hdecR]
                  exact inTransit_eq_none_of_len_gt (hInv.wire d (List.mem_of_getElem? hd) gs hgs) hLenGt
              rw [hRNone]
              simp only [pure_bind, Option.map_none]
              cases hPkIn : (bhDecodePreKeyMsgE m.inner).isSome with
              | true =>
                simp only [↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_pure,
                  simulateQ_bind, simulateQ_pure, sim_reassoc_query, reassocImpl, bind_assoc, pure_bind]
                rw [sim_bhL_game_query]
                simp only [bhShallowAdapterGameStep, hsL, bhShallowParsePreKey,
                  bhDecodePreKeyMsgE_nil, Option.map_none, bhShallowSplitWhisper,
                  bhShallowWrapWhisper, List.isEmpty_nil, simulateQ_bind, simulateQ_pure,
                  StateT.run_bind, StateT.run_pure, sim_logDrv_bhShallowQueryTarget, bind_assoc, pure_bind]
                have hL := hPostAccDiscardL hBob
                bob_eval_none_close_hL contR im m log hCont w sL sR hL hBob, hInv
              | false =>
                have hDecInNone : bhDecodePreKeyMsgE m.inner = none :=
                  Option.not_isSome_iff_eq_none.mp (by rw [hPkIn]; decide)
                have hww : (wireWhisper == wireWhisper) = true := by decide
                simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
                  StateT.run_pure, simulateQ_bind, simulateQ_pure, sim_reassoc_query, reassocImpl,
                  bind_assoc, pure_bind]
                rw [sim_bhL_game_query]
                dsimp only [bhShallowAdapterGameStep, bhShallowParsePreKey]
                rw [hsL, bhDecodePreKeyMsgE_wireWhisper_cons]
                simp only [Option.map_none, bhShallowSplitWhisper, hww, ↓reduceIte, hDecInNone]
                cases hmi : m.inner with
                | nil => exact absurd hmi hInnerNe
                | cons b0 bs =>
                  simp only [bhShallowWrapWhisper, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                    hww, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
                    sim_logDrv_bhShallowQueryTarget, bind_assoc, pure_bind]
                  have hLNone := logDrvImpl_dl_bob_postacc_none (ctx := ctx) log i hd him hBobSyncT
                    (b0 :: bs) fun gs hgs => by
                    rw [← hmi, hDecInNone]
                    exact inTransit_eq_none_of_len_gt (hInv.wire d (List.mem_of_getElem? hd) gs hgs) hLenGt
                  rw [hLNone]
                  simp only [pure_bind]
                  bob_eval_none_close contR im m log hCont w sL sR hBob, hInv

private theorem hopB_step_sm_ij_B {ctx : HopBCtx} {b : QueryBudget} {qStart usedOn usedStart : ℕ} {β : Type}
    {w : WkgState ctx.S} {sL : CliAdapterState ctx.S}
    {sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote}
    {σ : BHE2EDrvState ctx.S ctx.ℓ} {log : List (BitVec 512)}
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ) (i : ℕ) (hlt : i < qStart)
    {im : WkgInstMeta} (hwi : w.insts i = some im) (c : Bytes) {contL contR}
    (hCont : ∀ res σ' log', HopBInv ctx usedOn usedStart w sL sR σ' →
      contL res w sL σ' log' =ᵈ contR res sR σ' log') :
    HopBStepEq ctx b qStart (β := β) w sL sR σ log (.inr ⟨i, .inl (.inr (.B, c))⟩) contL contR := by
  rcases hInv.inst_sync i with hN | ⟨im0, instL, d, drvIm, hw, hsL, hsR, hsRo, _⟩
  · rw [hwi] at hN
    cases hN.1
  · rw [hwi] at hw
    injection hw with hEq
    subst hEq
    dsimp only [HopBStepEq, wkgHandle, wkgWithInst, reassocImpl]
    rw [sim_handlerR_game_query]
    simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
      StateT.run_get, hwi, cliAdapterHop1KeygenHandle, cliAdapterSmDispatchKeygen,
      cliAdapterIjArmKeygen, adapterNoneSmRespExpr, e2eBhAdapterCodec, e2eAdapterCodec, smQenc,
      smRdec, partyToBool, comp_eval_caseSum, comp_eval_ite, comp_eval_caseOpt, comp_eval_bind,
      comp_eval_ret, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
      env_get_zero, env_get_succ, eval_adapterPureOp, eval_isEmptyBytesExpr, eval_capOkBytesExpr,
      pure_bind]
    rw [show E2EPureOp.eval ctx.ℓ .splitWhisperWire c = bhShallowSplitWhisper c by cases c <;> rfl]
    cases hdec : bhDecodePreKeyMsgE c with
    | none =>
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, simulateQ_bind,
        simulateQ_pure, sim_reassoc_query, reassocImpl, bind_assoc, pure_bind]
      rw [sim_bhL_game_query]
      dsimp only [bhShallowAdapterGameStep, bhShallowParsePreKey]
      cases bhShallowSplitWhisper c with
      | none =>
        simp only [eval_parsePreKeyWire_eq, hdec, Option.map_none, cliQuery, simulateQ_bind,
          simulateQ_pure, StateT.run_bind, StateT.run_pure, sim_logDrv_bhShallowQueryTarget,
          map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
        rw [sim_logDrv_compQuery_ij _ _ i .B (E2EPureOp.eval ctx.ℓ .wrapWhisperWire c)
            (by simp [Expr.eval, eval_adapterPureOp, CryptoGames.SM.partyEnc]),
          logDrvImpl_ij_wrapWhisperWire_eq hInv.wire log i .B c]
        simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
        exact evalDistEq_bind_support _ fun ⟨_, σ₁, log₁⟩ hm => hCont none σ₁ log₁
          (hopBInv_after_sm_same hInv i _ hm (Or.inr (Or.inr (Or.inr ⟨_, rfl,
            bhDecodePreKeyMsgE_bhShallowWrapWhisper_none c⟩))))
      | some body =>
        rw [show E2EPureOp.eval ctx.ℓ .checkShortCiphertext (c, none) = shortCiphertext c by simp [E2EPureOp.eval],
          decide_le_eq_ble]
        by_cases hcap : (Nat.ble c.length stdinCapBytes && shortCiphertext c) = true
        · simp only [hcap, ↓reduceIte, eval_parsePreKeyWire_eq]
          cases hdecB : bhDecodePreKeyMsgE body with
          | none =>
            simp only [Option.map_none]
            cases body with
            | nil =>
              simp only [bhShallowWrapWhisper, bhShallowSplitWhisper, List.isEmpty_nil, ↓reduceIte,
                cliQuery, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
                sim_logDrv_bhShallowQueryTarget, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
              rw [sim_logDrv_compQuery_ij _ _ i .B (E2EPureOp.eval ctx.ℓ .wrapWhisperWire c)
                  (by simp [Expr.eval, eval_adapterPureOp, CryptoGames.SM.partyEnc]),
                logDrvImpl_ij_wrapWhisperWire_eq hInv.wire log i .B c]
              simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
              refine evalDistEq_bind_support _ fun ⟨optRr, σ₁, log₁⟩ hm => ?_
              dsimp only
              rw [option_map_recvResultDec_enc]
              exact hCont optRr σ₁ log₁ (hopBInv_after_sm_same hInv i _ hm
                (Or.inr (Or.inr (Or.inr ⟨_, rfl, bhDecodePreKeyMsgE_bhShallowWrapWhisper_none c⟩))))
            | cons b0 bs =>
              have hww : (wireWhisper == wireWhisper) = true := by decide
              simp only [bhShallowWrapWhisper, bhShallowSplitWhisper, List.isEmpty_cons,
                Bool.false_eq_true, ↓reduceIte, hww, cliQuery, simulateQ_bind, simulateQ_pure,
                StateT.run_bind, StateT.run_pure, sim_logDrv_bhShallowQueryTarget,
                map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
              rw [sim_logDrv_compQuery_ij _ _ i .B (b0 :: bs) (by simp [Expr.eval, CryptoGames.SM.partyEnc])]
              simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
              refine evalDistEq_bind_support _ fun ⟨optRr, σ₁, log₁⟩ hm => ?_
              dsimp only
              rw [option_map_recvResultDec_enc]
              exact hCont optRr σ₁ log₁ (hopBInv_after_sm_same hInv i _ hm (Or.inr (Or.inr (Or.inr ⟨_, rfl, hdecB⟩))))
          | some _ =>
            simp only [Option.map_some, cliQuery, simulateQ_bind, simulateQ_pure, StateT.run_bind,
              StateT.run_pure, sim_logDrv_bhShallowQueryTarget, map_eq_bind_pure_comp,
              Function.comp_def, bind_assoc, pure_bind]
            rw [sim_logDrv_compQuery_ij _ _ i .B (E2EPureOp.eval ctx.ℓ .wrapWhisperWire body)
                (by simp [Expr.eval, eval_adapterPureOp, CryptoGames.SM.partyEnc]),
              logDrvImpl_ij_wrapWhisperWire_eq hInv.wire log i .B body]
            simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
            refine evalDistEq_bind_support _ fun ⟨optRr, σ₁, log₁⟩ hm => ?_
            dsimp only
            rw [option_map_recvResultDec_enc]
            exact hCont optRr σ₁ log₁ (hopBInv_after_sm_same hInv i _ hm
              (Or.inr (Or.inr (Or.inr ⟨_, rfl, bhDecodePreKeyMsgE_bhShallowWrapWhisper_none body⟩))))
        · simp only [hcap, Bool.false_eq_true, ↓reduceIte, cliQuery, simulateQ_bind, simulateQ_pure,
            StateT.run_bind, StateT.run_pure, sim_logDrv_bhShallowQueryTarget,
            map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, Option.map_none]
          rw [sim_logDrv_compQuery_ij _ _ i .B (E2EPureOp.eval ctx.ℓ .wrapWhisperWire c)
              (by simp [Expr.eval, eval_adapterPureOp, CryptoGames.SM.partyEnc]),
            logDrvImpl_ij_wrapWhisperWire_eq hInv.wire log i .B c]
          simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
          exact evalDistEq_bind_support _ fun ⟨_, σ₁, log₁⟩ hm => hCont none σ₁ log₁
            (hopBInv_after_sm_same hInv i _ hm (Or.inr (Or.inr (Or.inr ⟨_, rfl,
              bhDecodePreKeyMsgE_bhShallowWrapWhisper_none c⟩))))
    | some m =>
      have hcBytes := bhDecodePreKeyMsgE_eq_bytes hdec
      have hSpNone : bhShallowSplitWhisper c = none := by
        rw [hcBytes]
        simp [bhShallowSplitWhisper, show (wirePrekey == wireWhisper) = false by decide]
      have hChk : E2EPureOp.eval ctx.ℓ .checkShortCiphertext (c, some m.inner) =
          (shortCiphertext c && decide (m.inner.length + 2048 < 2 ^ 32)) := rfl
      rw [hSpNone]
      simp only [eval_parsePreKeyWire_eq, hdec, Option.map_some, hChk, ← Bool.and_assoc, decide_le_eq_ble]
      by_cases hcap : (Nat.ble c.length stdinCapBytes && shortCiphertext c &&
          decide (m.inner.length + 2048 < 2 ^ 32)) = true
      · simp only [hcap, ↓reduceIte, hsR, hsRo, wkgMetaToR]
        cases hBob : im.bobAcc with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          ijB_discard ctx i c hInv hCont log
        | true =>
          have hPartEq : E2EPureOp.eval ctx.ℓ .partneredInnerBytes
              (true, (im.randRegIdA, (hdrV (ℓ := ctx.ℓ) im.hdr1, c))) =
              bhPartneredInnerBytes true im.randRegIdA im.hdr1 c := by
            simp only [E2EPureOp.eval, hdrOfV_hdrV, e2ePartneredInnerBytes_eq_bh]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hPartEq]
          cases hPart : bhPartneredInnerBytes true im.randRegIdA im.hdr1 c with
          | none => ijB_discard ctx i c hInv hCont log
          | some inner =>
            have hInEq := bhPartneredInnerBytes_eq_some_inner hdec hPart
            subst hInEq
            have hInLt : m.inner.length < c.length := preKeyMsg_inner_len_lt hdec
            have hCapIn : (decide ((wireWhisper :: m.inner).length ≤ stdinCapBytes) &&
                shortCiphertext (wireWhisper :: m.inner)) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at hcap ⊢
              obtain ⟨⟨hcLe, hcShort⟩, _⟩ := hcap
              simp only [shortCiphertext, decide_eq_true_eq, List.length_cons] at hcShort ⊢
              omega
            have hww : (wireWhisper == wireWhisper) = true := by decide
            simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, simulateQ_bind,
              simulateQ_pure, sim_reassoc_query, reassocImpl, bind_assoc, pure_bind]
            rw [sim_bhL_game_query]
            simp only [bhShallowAdapterGameStep, bhShallowSplitWhisper, hww, ↓reduceIte, hCapIn,
              bhShallowParsePreKey]
            cases m.inner with
            | nil =>
              simp only [List.isEmpty_nil, bhDecodePreKeyMsgE_nil, Option.map_none,
                bhShallowWrapWhisper, ↓reduceIte, cliQuery, simulateQ_bind, simulateQ_pure,
                StateT.run_bind, StateT.run_pure, sim_logDrv_bhShallowQueryTarget,
                map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
              rw [sim_logDrv_compQuery_ij _ _ i .B (E2EPureOp.eval ctx.ℓ .wrapWhisperWire c)
                (by simp [Expr.eval, eval_adapterPureOp, CryptoGames.SM.partyEnc])]
              obtain ⟨rC, hrC⟩ : ∃ r, E2EPureOp.eval ctx.ℓ .wrapWhisperWire c = wireWhisper :: r := by
                rcases wrapWhisperWire_nil_or_cons ctx.ℓ c with hnil | hr
                · rw [hcBytes] at hnil
                  simp only [E2EPureOp.eval, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hnil
                  obtain ⟨k,
                    hk⟩ : ∃ k, 32 * (2 * (ctx.ℓ / 32) + 26) = k + 1 := ⟨32 * (2 * (ctx.ℓ / 32) + 26) - 1, by omega⟩
                  rw [hk, List.take_succ_cons] at hnil
                  cases hnil
                · exact hr
              rw [hrC, logDrvImpl_ij_wireWhisper_irrel hInv.wire log i .B rC [wireWhisper]]
              ijB_postacc_close hCont hInv i hwi hBob
            | cons b0 bs =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
              cases bhDecodePreKeyMsgE (b0 :: bs) with
              | none =>
                simp only [Option.map_none, bhShallowWrapWhisper, List.isEmpty_cons,
                  Bool.false_eq_true, ↓reduceIte, hww, cliQuery, simulateQ_bind, simulateQ_pure,
                  StateT.run_bind, StateT.run_pure, sim_logDrv_bhShallowQueryTarget,
                  map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
                rw [sim_logDrv_compQuery_ij _ _ i .B (b0 :: bs) (by simp [Expr.eval, CryptoGames.SM.partyEnc])]
                ijB_postacc_close hCont hInv i hwi hBob
              | some _ =>
                simp only [Option.map_some, cliQuery, simulateQ_bind, simulateQ_pure,
                  StateT.run_bind, StateT.run_pure, sim_logDrv_bhShallowQueryTarget,
                  map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
                rw [sim_logDrv_compQuery_ij _ _ i .B (E2EPureOp.eval ctx.ℓ .wrapWhisperWire (b0 :: bs))
                    (by simp [Expr.eval, eval_adapterPureOp, CryptoGames.SM.partyEnc]),
                  logDrvImpl_ij_wrapWhisperWire_eq hInv.wire log i .B (b0 :: bs)]
                ijB_postacc_close hCont hInv i hwi hBob
      · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
        cases im.bobAcc <;>
          (simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; ijB_discard ctx i c hInv hCont log)

private def isNonRoKiQuery {S : Setup} {ℓ : ℕ} (q : (cliGameSpec S ℓ (BitVec 512)).Domain) : Bool :=
  (q matches .inl (.inl (.inr _))) && !(q matches .inl (.inl (.inr (.roQuery _))))

private theorem simulateQ_hopB_evalDistEq {ctx : HopBCtx} (hKi : KiFreshKeys ctx.S ctx.ki)
    {b : QueryBudget} {qStart : ℕ} {α : Type}
    (oa : OracleComp (cliGameSpec ctx.S ctx.ℓ (BitVec 512)) α) :
    ∀ {usedOn usedStart remOn : ℕ} {w : WkgState ctx.S} {sL : CliAdapterState ctx.S}
      {sR : (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote}
      {σ : BHE2EDrvState ctx.S ctx.ℓ} {log : List (BitVec 512)},
      HopBInv ctx usedOn usedStart w sL sR σ →
      oa.IsQueryBoundP (fun q => isNonRoKiQuery q = true) remOn →
      usedOn + remOn ≤ M_on b →
      runHopBL ctx qStart oa w sL σ log =ᵈ runHopBR ctx b qStart oa sR σ log := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro _ _ _ _ _ _ _ _ _ _ _
    simp only [runHopBL, runHopBR, simulateQ_pure, StateT.run_pure, map_pure]
    exact EvalDistEq.refl _
  | query_bind q k ih =>
    intro usedOn usedStart remOn w sL sR σ log hInv hBound hOnLe
    rw [isQueryBoundP_query_bind_iff] at hBound
    rw [runHopBL_query_bind, runHopBR_query_bind]
    have hNextSame : isNonRoKiQuery q = false → ∀ r, (k r).IsQueryBoundP (fun q => isNonRoKiQuery q = true) remOn :=
      fun hF r => by simpa [hF] using hBound.2 r
    change HopBStepEq ctx b qStart w sL sR σ log q (fun r => runHopBL ctx qStart (k r)) (fun r =>
      runHopBR ctx b qStart (k r))
    rcases q with ((u | kq) | cq) | ⟨i, sq⟩
    · refine hopB_step_unif (b := b) hInv u ?_
      intro r
      exact ih r hInv (hNextSame rfl r) hOnLe
    · by_cases hRo : ∃ sec, kq = .roQuery sec
      · rcases hRo with ⟨secrets, rfl⟩
        refine hopB_step_ki_ro (b := b) hKi hInv secrets ?_
        intro r _ _ _ _ _ hInv'
        exact ih r hInv' (hNextSame rfl r) hOnLe
      · have hNotRo : ∀ sec, kq ≠ .roQuery sec := fun sec h => hRo ⟨sec, h⟩
        have hIsOn : isNonRoKiQuery (S := ctx.S) (ℓ := ctx.ℓ) (.inl (.inl (.inr kq))) = true := by
          cases kq with | roQuery sec => exact absurd rfl (hNotRo sec) | _ => rfl
        have hPos : 0 < remOn := hBound.1.resolve_left (not_not.mpr hIsOn)
        refine hopB_step_ki_nonro (b := b) hKi hInv (by omega) kq hNotRo ?_
        intro r _ _ _ _ _ hInv'
        exact ih r hInv' (by simpa [hIsOn] using hBound.2 r) (by omega)
    · cases cq with
      | startDR sid =>
        refine hopB_step_ctl (b := b) hKi hInv (by omega) sid ?_
        intro r _ _ _ _ _ hInv'
        exact ih r hInv' (hNextSame rfl r) hOnLe
    · have hNext := hNextSame rfl
      by_cases hlt : i < qStart
      · cases hwi : w.insts i with
        | none =>
          refine hopB_step_sm_none (b := b) hInv i sq (Or.inr hwi) ?_
          intro r
          exact ih r hInv (hNext r) hOnLe
        | some im =>
          rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
          · refine hopB_step_sm_tr (b := b) hInv i hlt hwi p m r ?_
            intro res _ _ hInv'
            exact ih res hInv' (hNext res) hOnLe
          · refine hopB_step_sm_ch (b := b) hInv i hlt hwi p m0 m1 r ?_
            intro res _ _ hInv'
            exact ih res hInv' (hNext res) hOnLe
          · cases p with
            | A =>
              refine hopB_step_sm_dl_A (b := b) hInv i hlt hwi c ?_
              intro res _ _ _ _ _ hInv'
              exact ih res hInv' (hNext res) hOnLe
            | B =>
              refine hopB_step_sm_dl_B (b := b) hInv i hlt hwi c ?_
              intro res _ _ _ _ _ hInv'
              exact ih res hInv' (hNext res) hOnLe
          · cases p with
            | A =>
              refine hopB_step_sm_ij_A (b := b) hInv i hlt hwi c ?_
              intro res _ _ _ _ _ hInv'
              exact ih res hInv' (hNext res) hOnLe
            | B =>
              refine hopB_step_sm_ij_B (b := b) hInv i hlt hwi c ?_
              intro res _ _ hInv'
              exact ih res hInv' (hNext res) hOnLe
          · refine hopB_step_sm_cr (b := b) hInv i hlt hwi p ?_
            intro res _ _ hInv'
            exact ih res hInv' (hNext res) hOnLe
      · refine hopB_step_sm_none (b := b) hInv i sq (Or.inl hlt) ?_
        intro r
        exact ih r hInv (hNext r) hOnLe

end HopBCoupling

/-! ## 5. Headline Hop B coupling theorem (`P03b`) -/

section MainTheorem

private theorem cliE2EExpWithKiCoinLogged_eq_logDrv (secb : Bool) (ctx : HopBCtx)
    (B : OracleComp (unifSpec + bhTargetGameSpec ctx.S ctx.ℓ (BitVec 512)) Bool) :
    cliE2EExpWithKiCoinLogged secb ctx.S ctx.P ctx.ki ctx.C ctx.K ctx.ℓ ctx.qep ctx.decT ctx.encT B =
      (($ᵗ Bool : ProbComp Bool) >>= fun b =>
        (simulateQ (logDrvImpl ctx) B).run ({ b := b, st := KeyIndState.empty ctx.S secb }, []) >>= fun p =>
          if !allTestedSessionsFresh ctx.P p.2.1.st then (fun r => (r, p.2.2)) <$> ($ᵗ Bool : ProbComp Bool)
          else pure (p.1 == b || bhE2EDrvWon p.2.1 b, p.2.2)) := by
  unfold cliE2EExpWithKiCoinLogged
  simp only [WriterT.run_bind, run_liftM_prob_hopB, map_eq_bind_pure_comp, Function.comp_def,
    bind_assoc, pure_bind]
  refine bind_congr fun b => ?_
  have hRun := run_coinLogged_eq_logDrvImpl (ctx := ctx) B { b := b, st := KeyIndState.empty ctx.S secb } []
  simp only [List.nil_append] at hRun
  rw [← hRun]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  refine bind_congr fun x => ?_
  by_cases hf : (!allTestedSessionsFresh ctx.P x.1.2.st) = true
  · simp only [hf, ↓reduceIte, run_liftM_prob_hopB, map_eq_bind_pure_comp, Function.comp_def,
      bind_assoc, pure_bind, List.nil_append, List.append_nil]
  · simp only [hf, Bool.false_eq_true, ↓reduceIte, WriterT.run_pure, pure_bind, List.empty_eq,
      List.nil_append, List.append_nil]

private theorem isQueryBoundP_mono_pred {ι α : Type} {spec : OracleSpec ι}
    {P Q : ι → Prop} [DecidablePred P] [DecidablePred Q]
    (hImp : ∀ q, P q → Q q) {oa : OracleComp spec α} {n : ℕ}
    (h : oa.IsQueryBoundP Q n) : oa.IsQueryBoundP P n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simp
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at h ⊢
    by_cases hp : P q
    · have hq := hImp q hp
      refine ⟨Or.inr (h.1.resolve_left (not_not.mpr hq)), fun r => ?_⟩
      simp only [hp, ↓reduceIte]
      exact ih r (by simpa [hq] using h.2 r)
    · refine ⟨Or.inl hp, fun r => ?_⟩
      simp only [hp, ↓reduceIte]
      by_cases hq : Q q
      · exact (ih r (by simpa [hq] using h.2 r)).mono (Nat.sub_le n 1)
      · exact ih r (by simpa [hq] using h.2 r)

private theorem isQueryBoundP_nonRoKi_M_on {S : Setup} {ℓ : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {A : CliGameAdversary S ℓ (BitVec 512)}
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    A.run.IsQueryBoundP (fun q => isNonRoKiQuery q = true) (M_on b) := by
  have hOn : A.run.IsQueryBoundP (fun q => isNonRoKiQuery q = true) b.q_on :=
    isQueryBoundP_mono_pred (fun q hq => by
      rcases q with ((_ | kq) | _) | _ <;> try simp [isNonRoKiQuery] at hq
      cases kq <;> simp at hq ⊢) hA.1.2.2.2.2.1
  have hTot : A.run.IsQueryBoundP (fun q => isNonRoKiQuery q = true) b.q_total :=
    isQueryBoundP_mono_pred (fun q hq => by
      rcases q with ((_ | kq) | _) | _ <;> simp [isNonRoKiQuery] at hq ⊢) hA.1.2.2.2.1
  unfold M_on
  rcases le_total b.q_on b.q_total with hle | hle
  · rwa [Nat.min_eq_left hle]
  · rwa [Nat.min_eq_right hle]

private theorem cliGameAdversaryReassoc_eq_reassocImpl {S : Setup} {ℓ : ℕ}
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    cliGameAdversaryReassoc A = simulateQ reassocImpl A.run := by
  unfold cliGameAdversaryReassoc
  congr 1
  funext q
  rcases q with ((_ | _) | _) | _ <;> rfl

/-- Hop B: running `L_bh` on `wkgAdv S ℓ qStart A` inside `cliE2EExpWithKiCoinLogged` has the exact
same distribution as running `cliDslBA_hop1Keygen S ℓ b qStart A`. -/
theorem hopB_Lbh_wkg_eq_hop1Keygen (S : Setup) (ℓ : ℕ)
    (hSetup : SetupMatchesKeygen S)
    (hP : CryptoWellFormedPrimitivesδ
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
    (cliE2EExpWithKiCoinLogged true S P (pqxdhKeyIndImpl1KeyReal S P)
        realPEParams.C realPEParams.Q.K ℓ qep x25519DecT x25519EncT
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
          (fun _ => cliGameAdversaryReassoc (wkgAdv S ℓ qStart A)) ())) =ᵈ
      (cliE2EExpWithKiCoinLogged true S P (pqxdhKeyIndImpl1KeyReal S P)
        realPEParams.C realPEParams.Q.K ℓ qep x25519DecT x25519EncT
        (cliDslBA_hop1Keygen S ℓ b qStart A)) := by
  let _ := hSetup
  let _ := hP
  let _ := hℓ
  dsimp only
  let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
  let ctx : HopBCtx :=
    { S := S, ℓ := ℓ, Pt := X25519Pt, P := P, ki := pqxdhKeyIndImpl1KeyReal S P,
      C := realPEParams.C, K := realPEParams.Q.K, qep := qep, decT := x25519DecT, encT := x25519EncT }
  rw [cliE2EExpWithKiCoinLogged_eq_logDrv true ctx, cliE2EExpWithKiCoinLogged_eq_logDrv true ctx]
  refine EvalDistEq.bind_right _ fun secb => ?_
  have hLHS :
      (simulateQ (logDrvImpl ctx)
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
          (fun _ => cliGameAdversaryReassoc (wkgAdv S ℓ qStart A)) ())).run
        ({ b := secb, st := KeyIndState.empty S true }, []) =
      runHopBL ctx qStart A.run {} (cliAdapterInitState S)
        { b := secb, st := KeyIndState.empty S true } [] := by
    unfold runHopBL L_bh CryptoVerification.E2E.BhShallowRed.eval
    rw [cliGameAdversaryReassoc_eq_reassocImpl]
    unfold wkgAdv
    simp only [pure_bind, map_eq_bind_pure_comp, Function.comp_def, simulateQ_bind, simulateQ_pure,
      StateT.run_bind, StateT.run_pure, bind_assoc]; rfl
  have hRHS :
      (simulateQ (logDrvImpl ctx) (cliDslBA_hop1Keygen S ℓ b qStart A)).run
        ({ b := secb, st := KeyIndState.empty S true }, []) =
      runHopBR ctx b qStart A.run (sRInit S ℓ)
        { b := secb, st := KeyIndState.empty S true } [] := by
    unfold runHopBR cliDslBA_hop1Keygen
    rw [cliAdapterHop1KeygenAtomic_eval_eq]
    unfold cliAdapterHop1KeygenProg _root_.ReductionDsl.CostedReduction.eval
      _root_.ReductionDsl.CostedReduction.impl sRInit
    rw [cliGameAdversaryReassoc_eq_reassocImpl]
    simp only [comp_eval_ret, Expr.eval, env_get_zero, env_get_succ, pure_bind,
      map_eq_bind_pure_comp, Function.comp_def, simulateQ_bind, simulateQ_pure, StateT.run_bind,
      StateT.run_pure]; rfl
  rw [hLHS, hRHS]
  exact EvalDistEq.bind_left
    (simulateQ_hopB_evalDistEq (ctx := ctx) (kiFreshKeys_pqxdhKeyIndImpl1KeyReal S P)
      A.run (hopBInv_init ctx true secb) (isQueryBoundP_nonRoKi_M_on hA) (by omega)) _

end MainTheorem

end Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopB
