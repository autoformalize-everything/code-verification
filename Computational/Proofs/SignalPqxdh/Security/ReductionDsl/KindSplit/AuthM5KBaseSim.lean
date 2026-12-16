/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimRo -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5ForgeryA -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5SlotBase -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSharedEval
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableSpec

/-!
# Shared Simulation & Invariant Layer for Audit M5 Kind-Split Reductions

Exports the common simulation infrastructure reused by all six Audit M5 kind-split reductions
(`AuthM5KSend*` for `ckSend`/`mkSend`/`cpa`, `AuthM5KSlot*` for `ckRecv`/`mkRecv`, and
`AuthM5KInt*` for the 3-arm `prfHmac` multiplexer):
- generic runner couplings (`simulateQ_handlerImpl_eq_runWithPrimStepM5`,
  `simulateQ_handlerImpl_eq_runWithChalStepM5`, `boundedAdv_isQueryBoundP_auth`),
- atomic lift and shadow-RO simulation (`liftM5Comp1_eval`, `liftM5PrimChal1_eval`,
  `roM5ShadowArmC_sim_bind`, `roRootM5ShadowArmC_sim_bind`, `syncM5ShadowRespC_bind_congr`,
  `m5_online_arm_sim_bind`),
- evaluation-equivalence lemmas for every shared `pqxdhOps` block in `AuthM5KBase`
  (`m5InitPrin1KeyB`..`m5RegisterB`, `prepareAuthM5SendKC`, `finishAuthM5SendNoPE`,
  `finishNonIdealSendKC`, `finishUnifSendKC`, `prepareAuthM5RecvKC`, `finishAuthM5RecvKC`,
  `evalIdealRootCacheKC`, `evalMkSaltCacheKC`, `evalCorruptedTailKC`, `finishRecvG3_7TailKC`,
  `evalRecvScheduleG3_7KC`, `finalizeAuthM5HybKC`, `finalizeAuthM5ClosedKC`),
- list-length and `CacheStepAtMostOne` preservation lemmas (`AuthM5ListsBounded`,
  `AuthM5ShadowInv`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget Bytes AuthQuery AuthResponse AuthAdversary BoundedAdv
  SessionId PreKeyBundleInput PreKeyMsg HandshakeHdr DRKey MessageKeys PrincipalEntry
  SpkBundleEntry OpkEntry SentOPKEvent SentNoOPKEvent RecvdOPKEvent RecvdNoOPKEvent
  AuthState authSpec isAuthOnlineQuery isAuthRoQuery isAuthRoRootQuery
  PrimBaseSpec sampleScalar32 sampleCoins32 sampleBytes32 sampleDRKey96
  sampleMessageKeys80 sampleRandom64 firstMsgAD buildSecrets encodeEC encodeKEM
  checkAndMarkKyberBaseKeySeen authMaxMsgLen authMaxWireLen authMaxAdLen)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfMkIface pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqChalIface ChallengerOracle
  PTag PSamp B U32)
open _root_.SignalPqxdh.Security (AuthHybridState IdealAuthSession
  primQ embedUnif findHonestPrincipalPrim koskSenderOkPrim koskBundleOkPrim resolveSigPkPrim
  hasDuplicateBytes hasBadSigAuth hasKemPkCollisionAuth etmBody)
open _root_.Proofs.SignalPqxdh.Security (
  AuthM5State PreparedAuthM5Send PreparedAuthM5Recv AuthM5RecvTag AuthM5RecvScheduleRes
  BKey MkKey evalIdealRootCache evalMkSaltCache
  runWithPrimStepM5 runWithChalStepM5
  runWithPrimStepM5_pure runWithPrimStepM5_query_bind_inl runWithPrimStepM5_query_bind_inr
  runWithChalStepM5_pure runWithChalStepM5_query_bind_inl runWithChalStepM5_query_bind_inr
  finalizeAuthM5Prim stepAuthM5OtherPrim prepareAuthM5RecvOPKPrim prepareAuthM5RecvNoOPKPrim
  finishAuthM5SendNoP sampleSendDrKeyPrim sampleSendRkPrim evalSendDh4Prim
  prepareAuthM5SendPrim finishRecvScheduleG3_7TailPrim evalAuthM5RecvScheduleG3_7Prim
  finishUnifSendPrim finishNonIdealSendPrim evalCorruptedTailMuPrim)
open _root_.SignalPqxdh.Security.AuthSubHops1to3 (
  checkBundleProvenanceExactPrim checkBundleSpkHonIdealPrim matchIdealAuthHandshakePrim
  matchSentOPKPrim matchSentNoOPKPrim consumeFirstMPrim
  allHonestEcPksAuthPrim evalHkdfRoPure evalRootKdfRoPure
  hasBadKemShCrRecordsPure allChallengedCleanPure)
open _root_.SignalPqxdh.Security.FgGapDh (embedPrim findMPrim anyMPrim)
open _root_.ReductionDsl (Ty Var Expr Comp Env Iface handlerImpl pqAtomicSig pqAtomicOps PB drKeyT)
open _root_.SignalPqxdh.Security.ReductionDsl (HoldsOnLeaves)
open _root_.Computational.Proofs.ReductionDsl.StepSim (
  isGamePred bumpPred decPred bumpPred_apply bumpPred_add_decPred_le
  instDecidablePredIsGamePred isQueryBoundP_min
  isQueryBoundP_coin_byPred isQueryBoundP_game_byPred mem_support_simulateQ)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  TagLift AtomicIface embedTy embedVal projVal embedBase embedEnv embedVar
  embedVal_projVal projVal_embedVal
  mapExpr mapComp mapSamp exprRename compRename
  mapExpr_eval mapComp_eval mapSamp_eval exprRename_eval compRename_eval)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels roAvlTy roRootAvlTy roBothAvlTy roListAtomicTy roRootListAtomicTy
  authBaseAtomicTy authRespAtomicTy liftExpr1 liftExpr2
  emptyRoBothAvlE emptyRoBothAvlE_valid
  aNoneAtomicE aDrKeyAtomicE aRootKdfAtomicE
  roShadowStepC roRootShadowStepC syncRoBothC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase (
  authSimPred authSimBounds instDecidablePredAuthSimPred AuthCounterInv
  atomRoCache atomRootRoCache RoBothShadowRel CacheStepAtMostOne)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimRo (
  roShadowStepC_sim roRootShadowStepC_sim syncRoBothC_sim)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV caseSumV findMV anyMV consumeFirstMV
  eLet eCaseOpt eCaseSum eFind eAny eMap litB bytesLen bytesBeq bytesBeqWM u32OfNat u32Beq
  boolOr boolBeq natEq nat2Eq nat3Eq bytes2Eq optU32Eq sidEq kyberEq kyberCheckE
  isSomeE optFst optSnd encEC encKEM firstMsgADE buildSecretsE takeKB catB
  samplePrim queryPrim liftPrimComp
  preKeyBundleTy preKeyBundleToVal preKeyMsgTy preKeyMsgToVal handshakeHdrTy handshakeHdrToVal
  sessionIdTy sessionIdToVal drKeyTy drKeyToVal msgKeysTy msgKeysToVal authRespTy authRespToVal
  principalEntryTy principalEntryToVal spkBundleEntryTy spkBundleEntryToVal
  opkEntryTy opkEntryToVal idealAuthSessionTy idealAuthSessionToVal
  authStateTy authStateToVal authHybridStateTy authHybridStateToVal
  sendQTy recvQTy recvFinishTagTy
  peMk peUpd peSecIKA0 peIkAPk peSecIKAsign peIkSignPk peCorrupted
  sbMk sbSpkSk sbSpkPk sbPqspkSk sbPqspkPk
  oeMk oeUpd oeOpkSk oeOpkPk oeConsumed
  pkbIkB pkbSpkId pkbSpkB pkbSpkSig pkbOpkB? pkbPqspkId pkbPqspkB pkbPqspkSig
  hdrIkAPk hdrEkAPk hdrSpkId hdrOpkId? hdrPqspkId hdrKemCt hdMk
  pkmHdr pkmEphAPk pkmPqRatchetMsg pkmAeadCt pmMk
  buMk seMk soMk snoMk roMk rnoMk soMarkMatched snoMarkMatched ikrMk rkrMk iasMk
  iasSid iasEphAPk iasDrKey iasRk1 iasMkSeed iasCk1_1
  asSecb asHasWonAuth asPrincipals asSpkBundles asOpkEntries asSessions
  asUsedSendSessions asUsedRecvOPK asUsedRecvNoOPK asUsedKyberTriples
  asSentOPKEvents asSentNoOPKEvents asRecvdOPKEvents asRecvdNoOPKEvents
  asRoCache asRootRoCache asAdvKeys stMk stUpd
  ahsBase ahsInitKemRecs ahsRecvKemRecs ahsIdealSessions ahsMk ahsUpd
  aNone aInitPrin aPk aCorr aBundle aSendFresh aSendUnfresh aRecvHonest aRecvUnfresh
  findHonestC isAdvRegC isGameSpkC isGameOpkC koskBundleOkC koskSenderOkC resolveSigPkC
  checkBundleProvenanceExactC checkBundleSpkHonIdealC matchIdealAuthHandshakeC
  matchSentOPKC matchSentNoOPKC hkdfRoC rootRoC
  allHonestEcPksAuthDslK hasDuplicateBytesDsl hasBadSigAuthDsl
  hasKemPkCollisionAuthDsl hasBadKemShCrRecordsDsl notAllChallengedCleanDsl
  eval_letC Ext.step_wk Ext.refl_wk Env.get_succ Env.get_zero queryPrim_eval evalPrimQ evalPrimOp
  valToMsgKeys_msgKeysToVal eval_liftPrimComp
  boolOr_eval boolBeq_eval natEq_eval nat2Eq_eval nat3Eq_eval bytesBeq_eval bytesBeqWM_eval
  bytesLen_eval u32OfNat_eval u32Beq_eval optU32Eq_eval sidEq_eval kyberCheckE_eval
  isSomeE_eval encEC_eval encKEM_eval firstMsgADE_eval buildSecretsE_eval
  samplePrim_bool_eval samplePrim_bytes32_eval samplePrim_random64_eval
  samplePrim_drKey96_eval samplePrim_msgKeys80_eval
  findML_eq_findMPrim anyML_eq_anyMPrim consumeFirstML_eq_consumeFirstMPrim mapML_eq_mapMPrim
  findMPrim_map anyMPrim_map consumeFirstMPrim_map mapMPrim_map
  findMPrim_map_congr consumeFirstMPrim_map_congr
  list_any_beq_eq_contains take_min_of_le take_min_map_of_le
  findHonestC_eval koskSenderOkC_eval koskBundleOkC_eval resolveSigPkC_eval
  hkdfRoC_eval rootRoC_eval checkBundleProvenanceExactC_eval checkBundleSpkHonIdealC_eval
  matchSentOPKC_eval matchSentNoOPKC_eval matchIdealAuthHandshakeC_eval
  mapMPrim_length_le_take
  hasDuplicateBytesDsl_eval hasBadSigAuthDsl_eval hasKemPkCollisionAuthDsl_eval
  hasBadKemShCrRecordsDsl_eval notAllChallengedCleanDsl_eval
  evalHkdfRoPure_length_le evalRootKdfRoPure_length_le checkAndMarkKyberUsed_length_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  roCacheLegTy rootRoCacheLegTy idealRootCacheTy m5MkSaltCacheTy authM5StateTy RSM5 bKeyTy mkKeyTy
  idealRootCacheToVal m5MkSaltCacheToVal authM5StateToVal bKeyToVal mkKeyToVal
  m5Hyb m5Irc m5Mkc m5Base m5Upd m5SetBase m5EraseEventsE bKeyEq mkKeyEq isTargetB2RootKeyE
  authM5AtomicTy authM5ShadowStTy m5RoCacheE m5RootRoCacheE m5HasWonE m5SetRoCacheE
  m5SetRootRoCacheE roM5ShadowArmC roRootM5ShadowArmC syncM5ShadowRespC liftM5Comp1
  liftM5PrimChal1 m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB
  preparedM5SendTy preparedM5SendToVal pmsSid pmsUEntry pmsPeer? pmsFlags pmsIsFresh pmsIsIdeal
  pmsSpkHon pmsOpkHon pmsPqspkHon pmsBundle pmsM01 pmsKeys7 pmsEkASk pmsEkAPk pmsSs pmsKemCt
  pmsEphASk pmsEphAPk pmsSpqrCoins pmsDrKey pmsRkCk pmsRk1 pmsCk1_0 pmsMsgPlain pmsCaches
  pmsRoCache pmsRootRoCache m5PersistPreparedSendE finishAuthM5SendNoPE prepareAuthM5SendKC
  finishNonIdealSendKC finishUnifSendKC m5RecvSchedResTy preparedM5RecvTy m5RecvTagToVal
  preparedM5RecvToVal m5RecvSchedResToVal pmrMsg pmrMatched? pmrHstDec prepareAuthM5RecvKC
  finishAuthM5RecvKC evalIdealRootCacheKC evalMkSaltCacheKC evalCorruptedTailKC
  finishRecvG3_7TailKC evalRecvScheduleG3_7KC finalizeAuthM5BodyKC finalizeAuthM5HybKC
  finalizeAuthM5ClosedKC)

/-! ## Section 1: Generic Value Injectivity, Coupling, and Runner Simulation -/

theorem embedVal_inj {t : PT} : Function.Injective (embedVal t) :=
  fun _ _ h => by simpa [projVal_embedVal] using congrArg (projVal t) h

theorem drKeyToVal_inj : Function.Injective drKeyToVal := by
  intro a b h
  cases a; cases b
  simp only [drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

theorem rdec_embed_authResp (S : Setup) (t : AuthQuery S) (r : AuthResponse) :
    (authCodec S).rdec t (embedVal authRespTy (authRespToVal r)) = r := by
  cases r with
  | bundleResp b =>
    cases b with | mk _ _ _ _ opkB? _ _ _ =>
      cases opkB? <;>
        simp [authCodec, _root_.SignalPqxdh.Costed.authRdec, _root_.ReductionDsl.bundleOfV,
          embedVal, authRespToVal]
  | sendFreshResp m =>
    cases m with | mk h _ _ _ =>
      cases h with | mk _ _ _ opkId? _ _ =>
        cases opkId? <;>
          simp [authCodec, _root_.SignalPqxdh.Costed.authRdec,
            _root_.SignalPqxdh.Costed.preKeyMsgOfV, _root_.ReductionDsl.hdrOfV,
            embedVal, authRespToVal]
  | sendUnfreshResp dk rk ck m =>
    cases dk; cases m with | mk h _ _ _ =>
      cases h with | mk _ _ _ opkId? _ _ =>
        cases opkId? <;>
          simp [authCodec, _root_.SignalPqxdh.Costed.authRdec,
            _root_.SignalPqxdh.Costed.preKeyMsgOfV, _root_.ReductionDsl.hdrOfV,
            _root_.ReductionDsl.drKeyOfV, embedVal, authRespToVal]
  | dhSecretsResp l1 l2 l3 l4 =>
    simp [authCodec, _root_.SignalPqxdh.Costed.authRdec, embedVal, authRespToVal]
  | noneResp | initPrinResp _ _ | pkResp _ | corrResp _ _
  | recvHonestResp | recvUnfreshResp _ _ _ _ | drKeyResp _ | rootKdfResp _ _ => rfl

private theorem mem_support_map_iff' {ι : Type} {Sp : OracleSpec ι} {α β : Type}
    (f : α → β) (oa : OracleComp Sp α) {y : β} :
    y ∈ support (f <$> oa) ↔ ∃ x ∈ support oa, f x = y := by
  simp only [map_eq_bind_pure_comp, mem_support_bind_iff, Function.comp_apply,
    mem_support_pure_iff, eq_comm]

theorem bind_congr_of_map_eq_inj {ι : Type} {spec : OracleSpec ι} {α β γ δ : Type}
    {ma : OracleComp spec α} {mb : OracleComp spec β}
    {f : α → γ} {g : β → γ}
    (hMap : f <$> ma = g <$> mb)
    (hInj : ∀ b1 ∈ support mb, ∀ b2 ∈ support mb, g b1 = g b2 → b1 = b2)
    {kA : α → OracleComp spec δ} {kB : β → OracleComp spec δ}
    (hK : ∀ a ∈ support ma, ∀ b ∈ support mb, f a = g b → kA a = kB b) :
    ma >>= kA = mb >>= kB := by
  classical
  let kMid : γ → OracleComp spec δ := fun c =>
    if h : ∃ b ∈ support mb, g b = c then kB (Classical.choose h) else ma >>= kA
  have hL : ma >>= kA = (f <$> ma) >>= kMid := by
    rw [bind_map_left]
    refine bind_congr_of_forall_mem_support ma fun a ha => ?_
    have hMem : f a ∈ support (g <$> mb) := hMap ▸ (mem_support_map_iff' f ma).mpr ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hgb⟩ := (mem_support_map_iff' g mb).mp hMem
    have hex : ∃ b ∈ support mb, g b = f a := ⟨b, hb, hgb⟩
    change kA a = if h : ∃ b ∈ support mb, g b = f a then kB (Classical.choose h) else ma >>= kA
    simp only [hex, ↓reduceDIte]
    exact hK a ha (Classical.choose hex) (Classical.choose_spec hex).1
      (Classical.choose_spec hex).2.symm
  have hR : mb >>= kB = (g <$> mb) >>= kMid := by
    rw [bind_map_left]
    refine bind_congr_of_forall_mem_support mb fun b hb => ?_
    have hex : ∃ b' ∈ support mb, g b' = g b := ⟨b, hb, rfl⟩
    change kB b = if h : ∃ b' ∈ support mb, g b' = g b then kB (Classical.choose h) else ma >>= kA
    simp only [hex, ↓reduceDIte]
    exact congrArg kB (hInj b hb (Classical.choose hex) (Classical.choose_spec hex).1
      (Classical.choose_spec hex).2.symm)
  rw [hL, hMap, ← hR]

private theorem isQueryBoundP_of_imp {ι₀ : Type} {spec : OracleSpec ι₀} {α : Type}
    {oa : OracleComp spec α} {p p₀ : ι₀ → Prop} [DecidablePred p] [DecidablePred p₀]
    (himp : ∀ q, p q → p₀ q) {m : ℕ} (h₀ : oa.IsQueryBoundP p₀ m) :
    oa.IsQueryBoundP p m := by
  induction oa using OracleComp.inductionOn generalizing m with
  | pure x => exact isQueryBoundP_pure p x m
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at h₀ ⊢
    refine ⟨?_, fun u => ?_⟩
    · by_cases hp : p t
      · exact Or.inr (h₀.1.resolve_left (not_not.mpr (himp t hp)))
      · exact Or.inl hp
    · refine (ih u (h₀.2 u)).mono ?_
      by_cases hp : p t
      · have hp₀ : p₀ t := himp t hp
        simp only [hp, hp₀, ite_true]
        exact Nat.le_refl _
      · simp only [hp, ite_false]
        split <;> omega

/-- Converts a `BoundedAdv (AuthAdversary S) b` into the four `AuthCoreKSimBase` query bounds. -/
theorem boundedAdv_isQueryBoundP_auth (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ∀ j : Fin 4,
      A.1.run.IsQueryBoundP
        (isGamePred (G := authSpec S) (authSimPred S j))
        (authSimBounds b j) := by
  intro j
  obtain ⟨hRo, _, _, hRoRoot, hTot, hOn⟩ := A.2
  have hTotSub : ∀ (p : AuthQuery S → Prop) [DecidablePred p],
      A.1.run.IsQueryBoundP (isGamePred (G := authSpec S) p) b.q_total := by
    intro p _
    refine isQueryBoundP_of_imp (fun q hq => ?_) hTot
    cases q with
    | inl _ => exact False.elim hq
    | inr _ => rfl
  match j with
  | ⟨0, _⟩ =>
    refine isQueryBoundP_min ?_ (hTotSub (authSimPred S ⟨0, by omega⟩))
    refine isQueryBoundP_of_imp (fun q hq => ?_) hOn
    cases q with | inl _ => exact False.elim hq | inr _ => exact hq
  | ⟨1, _⟩ =>
    refine isQueryBoundP_min ?_ (hTotSub (authSimPred S ⟨1, by omega⟩))
    refine isQueryBoundP_of_imp (fun q hq => ?_) hRo
    cases q with | inl _ => exact False.elim hq | inr _ => exact hq
  | ⟨2, _⟩ =>
    refine isQueryBoundP_min ?_ (hTotSub (authSimPred S ⟨2, by omega⟩))
    refine isQueryBoundP_of_imp (fun q hq => ?_) hRoRoot
    cases q with | inl _ => exact False.elim hq | inr _ => exact hq
  | ⟨3, _⟩ =>
    exact hTotSub (authSimPred S ⟨3, by omega⟩)

private theorem simulateQ_handlerImpl_eq_runM5 {S : Setup} {b : QueryBudget}
    {ιT : Type} {T : OracleSpec.{0, 0} ιT} {I : Iface pqAtomicSig T}
    {σ : Ty pqAtomicSig} {St α β : Type}
    (h : Comp pqAtomicOps I [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (step : (q : AuthQuery S) → St → OracleComp T (AuthResponse × St))
    (runM5 : {γ : Type} → OracleComp (unifSpec + authSpec S) γ → St → OracleComp T (γ × St))
    (hPure : ∀ {γ} (a : γ) s, runM5 (pure a) s = pure (a, s))
    (hInl : ∀ {γ} uq (k : (unifSpec + authSpec S).Range (.inl uq) → OracleComp (unifSpec + authSpec S) γ) s,
      runM5 (liftM (OracleSpec.query (spec := unifSpec + authSpec S)
          (.inl uq)) >>= k) s = I.fwdU uq >>= fun u => runM5 (k u) s)
    (hInr : ∀ {γ} t (k : (unifSpec + authSpec S).Range (.inr t) → OracleComp (unifSpec + authSpec S) γ) s,
      runM5 (liftM (OracleSpec.query (spec := unifSpec + authSpec S)
          (.inr t)) >>= k) s = step t s >>= fun p => runM5 (k p.1) p.2)
    (Inv : (Fin 4 → ℕ) → σ.denote → St → Prop)
    (hStep : ∀ (c : Fin 4 → ℕ) (sA : σ.denote) (sS : St) (t : AuthQuery S),
      (∀ j, c j ≤ authSimBounds b j) → (∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j) →
      Inv c sA sS →
      ∀ (kA : (authCodec S).R.denote × σ.denote → OracleComp T β) (kS : AuthResponse × St → OracleComp T β),
        (∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 → Inv (bumpPred (authSimPred S) c t) pA.2 pS.2 → kA pA = kS pS) →
        (h.eval (.cons sA (.cons ((authCodec S).qenc t) .nil)) >>= kA) = (step t sS >>= kS))
    (oa : OracleComp (unifSpec + authSpec S) α) :
    ∀ (c : Fin 4 → ℕ) (sA : σ.denote) (sS : St),
      (∀ j, c j ≤ authSimBounds b j) →
      (∀ j, oa.IsQueryBoundP (isGamePred (G := authSpec S) (authSimPred S j)) (authSimBounds b j - c j)) →
      Inv c sA sS →
      ∀ (fA : α × σ.denote → OracleComp T β) (fS : α × St → OracleComp T β),
        (∀ c' a sA' sS', (∀ j, c' j ≤ authSimBounds b j) → Inv c' sA' sS' → fA (a, sA') = fS (a, sS')) →
        ((simulateQ (handlerImpl h) oa).run sA >>= fA) = (runM5 oa sS >>= fS) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro c sA sS hc _ hInv fA fS hf
    simp only [simulateQ_pure, StateT.run_pure, hPure, pure_bind]
    exact hf c a sA sS hc hInv
  | query_bind q k ih =>
    intro c sA sS hc hRem hInv fA fS hf
    rcases q with uq | t
    · rw [hInl]
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        monadLift_self, handlerImpl, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, id_eq]
      exact bind_congr fun u => ih u c sA sS hc (isQueryBoundP_coin_byPred hRem u) hInv fA fS hf
    · obtain ⟨hpos, hcont⟩ := isQueryBoundP_game_byPred hRem
      have hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j := fun j hp => by
        have := hc j; have := hpos j hp; omega
      have hc' : ∀ j, bumpPred (authSimPred S) c t j ≤ authSimBounds b j := fun j => by
        simp only [bumpPred_apply]
        split_ifs with hp
        · exact hroom j hp
        · simpa using hc j
      have hRem' : ∀ u j, (k u).IsQueryBoundP (isGamePred (G := authSpec S) (authSimPred S j))
          (authSimBounds b j - bumpPred (authSimPred S) c t j) := fun u j =>
        (hcont u j).mono (by simp only [decPred, bumpPred_apply]; split_ifs <;> omega)
      rw [hInr]
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        monadLift_self, handlerImpl, StateT.run_bind, StateT.run_mk, bind_assoc, pure_bind, id_eq]
      exact hStep c sA sS t hc hroom hInv _ _ (fun pA pS hR hInv' => by
        rw [hR]; exact ih pS.1 (bumpPred (authSimPred S) c t) pA.2 pS.2 hc' (hRem' pS.1) hInv' fA fS hf)

/-- Generic coupling between `simulateQ (handlerImpl h)` (over any `Iface pqAtomicSig T`) and
    `runWithPrimStepM5` (when `T = PrimBaseSpec` and `I = pqAuthPrimIface`) under the 4-slot
    `authSimBounds` query budget. -/
theorem simulateQ_handlerImpl_eq_runWithPrimStepM5 {S : Setup} {b : QueryBudget}
    {σ : Ty pqAtomicSig} {St α β : Type}
    (h : Comp pqAtomicOps pqAuthPrimIface [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (step : (q : AuthQuery S) → St → OracleComp PrimBaseSpec (AuthResponse × St))
    (Inv : (Fin 4 → ℕ) → σ.denote → St → Prop)
    (hStep : ∀ (c : Fin 4 → ℕ) (sA : σ.denote) (sS : St) (t : AuthQuery S),
      (∀ j, c j ≤ authSimBounds b j) →
      (∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j) →
      Inv c sA sS →
      ∀ (kA : (authCodec S).R.denote × σ.denote → OracleComp PrimBaseSpec β)
        (kS : AuthResponse × St → OracleComp PrimBaseSpec β),
        (∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 →
          Inv (bumpPred (authSimPred S) c t) pA.2 pS.2 → kA pA = kS pS) →
        (h.eval (.cons sA (.cons ((authCodec S).qenc t) .nil)) >>= kA) = (step t sS >>= kS))
    (oa : OracleComp (unifSpec + authSpec S) α) :
    ∀ (c : Fin 4 → ℕ) (sA : σ.denote) (sS : St),
      (∀ j, c j ≤ authSimBounds b j) →
      (∀ j, oa.IsQueryBoundP (isGamePred (G := authSpec S) (authSimPred S j))
        (authSimBounds b j - c j)) →
      Inv c sA sS →
      ∀ (fA : α × σ.denote → OracleComp PrimBaseSpec β)
        (fS : α × St → OracleComp PrimBaseSpec β),
        (∀ c' a sA' sS', (∀ j, c' j ≤ authSimBounds b j) → Inv c' sA' sS' →
          fA (a, sA') = fS (a, sS')) →
        ((simulateQ (handlerImpl h) oa).run sA >>= fA) = (runWithPrimStepM5 step oa sS >>= fS) :=
  simulateQ_handlerImpl_eq_runM5 h step (runWithPrimStepM5 step)
    (fun _ _ => runWithPrimStepM5_pure _ _ _)
    (fun _ _ _ => runWithPrimStepM5_query_bind_inl _ _ _ _)
    (fun _ _ _ => runWithPrimStepM5_query_bind_inr _ _ _ _) Inv hStep oa

/-- Generic coupling between `simulateQ (handlerImpl h)` (over any `PrimBaseSpec + CSpec` interface
    with matching `fwdU`, such as `pqPrfMkIface` or `pqPrfHmacIface`) and `runWithChalStepM5`. -/
theorem simulateQ_handlerImpl_eq_runWithChalStepM5 {S : Setup} {b : QueryBudget}
    {ιC : Type} {CSpec : OracleSpec.{0, 0} ιC}
    {I : Iface pqAtomicSig (PrimBaseSpec + CSpec)}
    (hFwdU : ∀ uq, I.fwdU uq = embedPrim (embedUnif (liftM (OracleSpec.query (spec := unifSpec) uq))))
    {σ : Ty pqAtomicSig} {St α β : Type}
    (h : Comp pqAtomicOps I [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (step : (q : AuthQuery S) → St → OracleComp (PrimBaseSpec + CSpec) (AuthResponse × St))
    (Inv : (Fin 4 → ℕ) → σ.denote → St → Prop)
    (hStep : ∀ (c : Fin 4 → ℕ) (sA : σ.denote) (sS : St) (t : AuthQuery S),
      (∀ j, c j ≤ authSimBounds b j) →
      (∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j) →
      Inv c sA sS →
      ∀ (kA : (authCodec S).R.denote × σ.denote → OracleComp (PrimBaseSpec + CSpec) β)
        (kS : AuthResponse × St → OracleComp (PrimBaseSpec + CSpec) β),
        (∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 →
          Inv (bumpPred (authSimPred S) c t) pA.2 pS.2 → kA pA = kS pS) →
        (h.eval (.cons sA (.cons ((authCodec S).qenc t) .nil)) >>= kA) = (step t sS >>= kS))
    (oa : OracleComp (unifSpec + authSpec S) α) :
    ∀ (c : Fin 4 → ℕ) (sA : σ.denote) (sS : St),
      (∀ j, c j ≤ authSimBounds b j) →
      (∀ j, oa.IsQueryBoundP (isGamePred (G := authSpec S) (authSimPred S j))
        (authSimBounds b j - c j)) →
      Inv c sA sS →
      ∀ (fA : α × σ.denote → OracleComp (PrimBaseSpec + CSpec) β)
        (fS : α × St → OracleComp (PrimBaseSpec + CSpec) β),
        (∀ c' a sA' sS', (∀ j, c' j ≤ authSimBounds b j) → Inv c' sA' sS' →
          fA (a, sA') = fS (a, sS')) →
        ((simulateQ (handlerImpl h) oa).run sA >>= fA) = (runWithChalStepM5 step oa sS >>= fS) :=
  simulateQ_handlerImpl_eq_runM5 h step (runWithChalStepM5 step)
    (fun _ _ => runWithChalStepM5_pure _ _ _)
    (fun uq _ _ => by rw [hFwdU uq]; exact runWithChalStepM5_query_bind_inl _ _ _ _)
    (fun _ _ _ => runWithChalStepM5_query_bind_inr _ _ _ _) Inv hStep oa

/-! ## Section 2: Atomic Lift & M5 Projection / Setter Eval Lemmas -/

private theorem comp_queries_zero_of_zero {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {w : I.Tag → ℕ} (hw : ∀ g, w g = 0) {Γ : List PT} {t : PT} (c : Comp pqxdhOps I Γ t) :
    c.queries w (fun _ => 0) = 0 := by
  induction c with
  | ret _ | sample _ => rfl
  | query g _ => exact hw g
  | bind _ _ ih1 ih2 => simp [Comp.queries, ih1, ih2]
  | ite _ _ _ ih1 ih2 => simp [Comp.queries, ih1, ih2]
  | caseOpt _ _ _ ih1 ih2 => simp [Comp.queries, ih1, ih2]
  | caseSum _ _ _ ih1 ih2 => simp [Comp.queries, ih1, ih2]
  | iter _ _ _ ih => simp [Comp.queries, ih]
  | findM _ _ _ ih => simp [Comp.queries, ih]
  | anyM _ _ _ ih => simp [Comp.queries, ih]
  | mapM _ _ _ ih => simp [Comp.queries, ih]
  | consumeFirstM _ _ _ _ ih => simp [Comp.queries, ih]
  | foldM _ _ _ _ ih => simp [Comp.queries, ih]

theorem liftExpr1_eval {a b : PT} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a] b) (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftExpr1 e argE).eval ρ = embedVal b (e.eval (.cons (projVal a (argE.eval ρ)) .nil)) := by
  simp only [liftExpr1, Expr.eval]
  rw [exprRename_eval (mapExpr e) AuthCoreK.wk1
    (.cons (argE.eval ρ) .nil) (.cons (argE.eval ρ) ρ)
    (fun v => by cases v with | zero => rfl | succ w => cases w)]
  have hx : argE.eval ρ = embedVal a (projVal a (argE.eval ρ)) :=
    (embedVal_projVal a (argE.eval ρ)).symm
  conv_lhs => rw [hx]
  exact mapExpr_eval e (.cons (projVal a (argE.eval ρ)) .nil)

theorem liftExpr2_eval {a b c : PT} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a, b] c)
    (arg0 : Expr pqAtomicOps Γ (embedTy a))
    (arg1 : Expr pqAtomicOps Γ (embedTy b)) (ρ : Env Γ) :
    (liftExpr2 e arg0 arg1).eval ρ =
      embedVal c (e.eval (.cons (projVal a (arg0.eval ρ))
        (.cons (projVal b (arg1.eval ρ)) .nil))) := by
  simp only [liftExpr2, Expr.eval]
  have harg0 : (exprRename Var.succ arg0).eval (.cons (arg1.eval ρ) ρ) = arg0.eval ρ :=
    exprRename_eval arg0 Var.succ ρ (.cons (arg1.eval ρ) ρ) (fun _ => rfl)
  rw [harg0]
  rw [exprRename_eval (mapExpr e) AuthCoreK.wk2
    (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) .nil))
    (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) ρ))
    (fun v => by cases v with | zero => rfl | succ w => cases w with | zero => rfl | succ u => cases u)]
  have hx0 : arg0.eval ρ = embedVal a (projVal a (arg0.eval ρ)) :=
    (embedVal_projVal a (arg0.eval ρ)).symm
  have hx1 : arg1.eval ρ = embedVal b (projVal b (arg1.eval ρ)) :=
    (embedVal_projVal b (arg1.eval ρ)).symm
  conv_lhs => rw [hx0, hx1]
  exact mapExpr_eval e (.cons (projVal a (arg0.eval ρ)) (.cons (projVal b (arg1.eval ρ)) .nil))

theorem liftM5Comp1_eval {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (hZero : ∀ g, tl.unsupportedW g = 0)
    {a r : PT} (c : Comp pqxdhOps I [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftM5Comp1 tl c e).eval ρ =
      embedVal r <$> c.eval (.cons (projVal a (e.eval ρ)) .nil) := by
  simp only [liftM5Comp1, Comp.eval, pure_bind]
  refine (compRename_eval (mapComp tl c) (fun v => match v with | .zero => .zero)
    (embedEnv (.cons (projVal a (e.eval ρ)) .nil)) (.cons (e.eval ρ) ρ)
    (fun vr => by
      cases vr with
      | zero => exact (embedVal_projVal a (e.eval ρ)).symm
      | succ v' => nomatch v')).trans ?_
  exact mapComp_eval tl c (comp_queries_zero_of_zero hZero c)
    (.cons (projVal a (e.eval ρ)) .nil)

theorem liftM5PrimChal1_eval {C : ChallengerOracle}
    {A : AtomicIface (PrimBaseSpec + C.spec)}
    (tl : TagLift (pqChalIface C) A) (hZero : ∀ g, tl.unsupportedW g = 0)
    {a r : PT} (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftM5PrimChal1 tl c e).eval ρ =
      embedVal r <$> embedPrim (c.eval (.cons (projVal a (e.eval ρ)) .nil)) := by
  unfold liftM5PrimChal1
  rw [liftM5Comp1_eval tl hZero (liftPrimComp (C := C) c) e ρ, eval_liftPrimComp]

theorem embedVal_roCache (l : List (Bytes × DRKey)) :
    embedVal roCacheLegTy (l.map (Prod.map id drKeyToVal)) = l.map (Prod.map id drKeyToVal) := by
  induction l with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨sec, dk⟩
    cases dk
    simp only [List.map_cons, embedVal, embedBase, Prod.map, id_eq, drKeyToVal,
      _root_.SignalPqxdh.LegacyCosted.drKeyV, List.cons.injEq] at ih ⊢
    exact ⟨trivial, ih⟩

theorem embedVal_rootRoCache (l : List ((Bytes × Bytes) × (Bytes × Bytes))) :
    embedVal rootRoCacheLegTy l = l := by
  induction l with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨⟨rk, dh⟩, ⟨r1, c1⟩⟩
    simp only [embedVal, embedBase, List.map_cons, List.cons.injEq] at ih ⊢
    exact ⟨trivial, ih⟩

theorem embedVal_authM5_roCache {S : Setup} (mst : AuthM5State S) :
    atomRoCache (embedVal authM5StateTy (authM5StateToVal mst)).1.1 =
      mst.hyb.base.roCache.map (Prod.map id drKeyToVal) := by
  simp only [authM5StateToVal, authHybridStateToVal, authStateToVal, embedVal, atomRoCache]
  exact embedVal_roCache mst.hyb.base.roCache

theorem embedVal_authM5_rootRoCache {S : Setup} (mst : AuthM5State S) :
    atomRootRoCache (embedVal authM5StateTy (authM5StateToVal mst)).1.1 =
      mst.hyb.base.rootRoCache := by
  simp only [authM5StateToVal, authHybridStateToVal, authStateToVal, embedVal, atomRootRoCache]
  exact embedVal_rootRoCache mst.hyb.base.rootRoCache

theorem m5RoCacheE_eval {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (ρ : Env Γ) :
    (m5RoCacheE mstE).eval ρ = atomRoCache (mstE.eval ρ).1.1 := by
  simp only [m5RoCacheE, liftExpr1_eval, asRoCache, m5Base, m5Hyb, ahsBase,
    Expr.eval, Env.get, atomRoCache]
  have := embedVal_projVal roCacheLegTy (mstE.eval ρ).1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simpa [projVal] using this

theorem m5RootRoCacheE_eval {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (ρ : Env Γ) :
    (m5RootRoCacheE mstE).eval ρ = atomRootRoCache (mstE.eval ρ).1.1 := by
  simp only [m5RootRoCacheE, liftExpr1_eval, asRootRoCache, m5Base, m5Hyb, ahsBase,
    Expr.eval, Env.get, atomRootRoCache]
  have := embedVal_projVal rootRoCacheLegTy (mstE.eval ρ).1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simpa [projVal] using this

theorem m5HasWonE_eval {S : Setup} {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (ρ : Env Γ) (mst : AuthM5State S)
    (hmst : mstE.eval ρ = embedVal authM5StateTy (authM5StateToVal mst)) :
    (m5HasWonE mstE).eval ρ = mst.hyb.base.hasWonAuth := by
  rw [m5HasWonE, liftExpr1_eval, hmst, projVal_embedVal]
  simp only [asHasWonAuth, m5Base, m5Hyb, ahsBase, authM5StateToVal, authHybridStateToVal,
    authStateToVal, Expr.eval, Env.get, embedVal]

theorem m5SetRoCacheE_eval {S : Setup} {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (roE : Expr pqAtomicOps Γ roListAtomicTy)
    (ρ : Env Γ) (mst : AuthM5State S) (rc' : List (Bytes × DRKey))
    (hmst : mstE.eval ρ = embedVal authM5StateTy (authM5StateToVal mst))
    (hro : roE.eval ρ = rc'.map (Prod.map id drKeyToVal)) :
    (m5SetRoCacheE mstE roE).eval ρ =
      embedVal authM5StateTy (authM5StateToVal
        { mst with hyb := { mst.hyb with base := { mst.hyb.base with roCache := rc' } } }) := by
  have hro' : roE.eval ρ = embedVal roCacheLegTy (rc'.map (Prod.map id drKeyToVal)) :=
    hro.trans (embedVal_roCache rc').symm
  simp only [m5SetRoCacheE, liftExpr2_eval, hmst, hro', projVal_embedVal,
    m5SetBase, m5Upd, m5Base, m5Hyb, m5Irc, m5Mkc,
    ahsUpd, ahsMk, ahsBase, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
    stUpd, stMk, asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
    asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
    asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
    asRootRoCache, asAdvKeys, authM5StateToVal, authHybridStateToVal, authStateToVal,
    Expr.eval, Env.get]

theorem m5SetRootRoCacheE_eval {S : Setup} {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (rootE : Expr pqAtomicOps Γ roRootListAtomicTy)
    (ρ : Env Γ) (mst : AuthM5State S) (rrc' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (hmst : mstE.eval ρ = embedVal authM5StateTy (authM5StateToVal mst))
    (hroot : rootE.eval ρ = rrc') :
    (m5SetRootRoCacheE mstE rootE).eval ρ =
      embedVal authM5StateTy (authM5StateToVal
        { mst with hyb := { mst.hyb with base := { mst.hyb.base with rootRoCache := rrc' } } }) := by
  have hroot' : rootE.eval ρ = embedVal rootRoCacheLegTy rrc' :=
    hroot.trans (embedVal_rootRoCache rrc').symm
  simp only [m5SetRootRoCacheE, liftExpr2_eval, hmst, hroot', projVal_embedVal,
    m5SetBase, m5Upd, m5Base, m5Hyb, m5Irc, m5Mkc,
    ahsUpd, ahsMk, ahsBase, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
    stUpd, stMk, asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
    asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
    asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
    asRoCache, asAdvKeys, authM5StateToVal, authHybridStateToVal, authStateToVal,
    Expr.eval, Env.get]

/-! ## Section 3: `AuthM5ListsBounded`, `AuthM5ShadowInv`, RO Arms & Shadow Sync -/

/-- Separate online (`nOn`) and random-oracle (`nRo`, `nRoot`) list length bounds on `AuthM5State S`. -/
structure AuthM5ListsBounded {S : Setup} (nOn nRo nRoot : ℕ) (mst : AuthM5State S) : Prop where
  principals_le       : mst.hyb.base.principals.length ≤ nOn
  spkBundles_le       : mst.hyb.base.spkBundles.length ≤ nOn
  opkEntries_le       : mst.hyb.base.opkEntries.length ≤ nOn
  sessions_le         : mst.hyb.base.sessions.length ≤ nOn
  usedSendSessions_le : mst.hyb.base.usedSendSessions.length ≤ nOn
  usedRecvOPK_le      : mst.hyb.base.usedRecvOPK.length ≤ nOn
  usedRecvNoOPK_le    : mst.hyb.base.usedRecvNoOPK.length ≤ nOn
  usedKyberTriples_le : mst.hyb.base.seenKyberBaseKeys.length ≤ nOn
  advKeys_le          : mst.hyb.base.advKeys.length ≤ nOn
  initKemRecs_le      : mst.hyb.initKemRecs.length ≤ nOn
  recvKemRecs_le      : mst.hyb.recvKemRecs.length ≤ nOn
  sentOPKEvents_le    : mst.hyb.base.sentOPKEvents.length ≤ nOn
  sentNoOPKEvents_le  : mst.hyb.base.sentNoOPKEvents.length ≤ nOn
  idealSessions_le    : mst.hyb.idealSessions.length ≤ nOn
  irc_le              : mst.idealRootCache.length ≤ nOn
  mkc_le              : mst.mkSaltCache.length ≤ nOn
  roCache_le          : mst.hyb.base.roCache.length ≤ nRo
  rootRoCache_le      : mst.hyb.base.rootRoCache.length ≤ nRoot

theorem AuthM5ListsBounded.empty (S : Setup) (secb : Bool) :
    AuthM5ListsBounded 0 0 0 (AuthM5State.empty S secb) := by
  constructor <;> exact Nat.zero_le _

theorem AuthM5ListsBounded.mono {S : Setup} {nOn nOn' nRo nRo' nRoot nRoot' : ℕ}
    (hOn : nOn ≤ nOn') (hRo : nRo ≤ nRo') (hRt : nRoot ≤ nRoot')
    {mst : AuthM5State S} (h : AuthM5ListsBounded nOn nRo nRoot mst) :
    AuthM5ListsBounded nOn' nRo' nRoot' mst :=
  ⟨Nat.le_trans h.principals_le hOn, Nat.le_trans h.spkBundles_le hOn, Nat.le_trans h.opkEntries_le hOn,
   Nat.le_trans h.sessions_le hOn, Nat.le_trans h.usedSendSessions_le hOn, Nat.le_trans h.usedRecvOPK_le hOn,
   Nat.le_trans h.usedRecvNoOPK_le hOn, Nat.le_trans h.usedKyberTriples_le hOn, Nat.le_trans h.advKeys_le hOn,
   Nat.le_trans h.initKemRecs_le hOn, Nat.le_trans h.recvKemRecs_le hOn, Nat.le_trans h.sentOPKEvents_le hOn,
   Nat.le_trans h.sentNoOPKEvents_le hOn, Nat.le_trans h.idealSessions_le hOn, Nat.le_trans h.irc_le hOn,
   Nat.le_trans h.mkc_le hOn, Nat.le_trans h.roCache_le hRo, Nat.le_trans h.rootRoCache_le hRt⟩

theorem AuthM5ListsBounded.withCaches {S : Setup} {nOn nRo nRo' nRoot nRoot' : ℕ}
    {mst : AuthM5State S} (h : AuthM5ListsBounded nOn nRo nRoot mst)
    {rc' : List (Bytes × DRKey)} {rrc' : List ((Bytes × Bytes) × (Bytes × Bytes))}
    (hRo' : rc'.length ≤ nRo') (hRt' : rrc'.length ≤ nRoot') :
    AuthM5ListsBounded nOn nRo' nRoot'
      { mst with hyb := { mst.hyb with base := { mst.hyb.base with
          roCache := rc', rootRoCache := rrc' } } } :=
  ⟨h.principals_le, h.spkBundles_le, h.opkEntries_le, h.sessions_le, h.usedSendSessions_le,
   h.usedRecvOPK_le, h.usedRecvNoOPK_le, h.usedKyberTriples_le, h.advKeys_le, h.initKemRecs_le,
   h.recvKemRecs_le, h.sentOPKEvents_le, h.sentNoOPKEvents_le, h.idealSessions_le, h.irc_le,
   h.mkc_le, hRo', hRt'⟩

/-- Combined shadow-state invariant linking an atomic `authM5ShadowStTy` value `ms` to an abstract
    `AuthM5State S`, with list-length bounds `(nOn, nRo, nRoot)` and AVL shadow coherence `cap`. -/
structure AuthM5ShadowInv {S : Setup} (cap nOn nRo nRoot : ℕ)
    (mst : AuthM5State S) (ms : authM5ShadowStTy.denote) : Prop where
  val_eq    : ms.1 = embedVal authM5StateTy (authM5StateToVal mst)
  lists     : AuthM5ListsBounded nOn nRo nRoot mst
  ro_shadow : RoBothShadowRel cap ms.1.1.1 ms.2

theorem AuthM5ShadowInv.mono {S : Setup} {cap nOn nOn' nRo nRo' nRoot nRoot' : ℕ}
    (hOn : nOn ≤ nOn') (hRo : nRo ≤ nRo') (hRt : nRoot ≤ nRoot')
    {mst : AuthM5State S} {ms : authM5ShadowStTy.denote}
    (h : AuthM5ShadowInv cap nOn nRo nRoot mst ms) :
    AuthM5ShadowInv cap nOn' nRo' nRoot' mst ms :=
  ⟨h.val_eq, h.lists.mono hOn hRo hRt, h.ro_shadow⟩

theorem AuthM5ShadowInv.empty (S : Setup) (secb : Bool) (cap : ℕ) :
    AuthM5ShadowInv cap 0 0 0 (AuthM5State.empty S secb)
      (embedVal authM5StateTy (authM5StateToVal (AuthM5State.empty S secb)),
        (emptyRoBothAvlE.eval (.nil : Env []))) := by
  refine ⟨rfl, AuthM5ListsBounded.empty S secb, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [embedVal_authM5_roCache, embedVal_authM5_rootRoCache]
    simpa [AuthM5State.empty, AuthHybridState.empty, AuthState.empty] using
      emptyRoBothAvlE_valid cap (.nil : Env [])
  · rw [embedVal_authM5_roCache]
    simp [AuthM5State.empty, AuthHybridState.empty, AuthState.empty]
  · rw [embedVal_authM5_rootRoCache]
    simp [AuthM5State.empty, AuthHybridState.empty, AuthState.empty]

private theorem aDrKeyAtomicE_eval {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (drKeyT (ℓ := 0) (Pt := Empty))) (ρ : Env Γ) (dk : DRKey)
    (he : e.eval ρ = drKeyToVal dk) :
    (aDrKeyAtomicE e).eval ρ = embedVal authRespTy (authRespToVal (.drKeyResp dk)) := by
  have hdk : e.eval ρ = embedVal drKeyTy (drKeyToVal dk) := by
    cases dk; simpa [drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV, embedVal, embedBase] using he
  simp only [aDrKeyAtomicE, liftExpr1_eval, hdk, projVal_embedVal,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.aDrKey, authRespToVal, Expr.eval, Env.get]
  rfl

private theorem aRootKdfAtomicE_eval {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ : Env Γ) (rk ck : Bytes)
    (he : e.eval ρ = (rk, ck)) :
    (aRootKdfAtomicE e).eval ρ = embedVal authRespTy (authRespToVal (.rootKdfResp rk ck)) := by
  have hrc : e.eval ρ = embedVal (.prod (B 32) (B 32)) (rk, ck) := by
    simpa [embedVal, embedBase] using he
  simp only [aRootKdfAtomicE, liftExpr1_eval, hrc, projVal_embedVal,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.aRootKdf, authRespToVal, Expr.eval, Env.get]
  rfl

private theorem cacheStepAtMostOne_roCache_map {l l' : List (Bytes × DRKey)}
    (h : CacheStepAtMostOne l l') :
    CacheStepAtMostOne (l.map (Prod.map id drKeyToVal)) (l'.map (Prod.map id drKeyToVal)) := by
  rcases h with rfl | ⟨k, v, hNone, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨k, drKeyToVal v, ?_, rfl⟩
    simp only [List.find?_map, Function.comp_def, Prod.map, id_eq, Option.isNone_map]
    exact hNone

private theorem eval_bind_ret {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {τ₁ τ₂ : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ τ₁) (e : Expr pqAtomicOps (τ₁ :: Γ) τ₂) (ρ : Env Γ)
    {β : Type} (k : τ₂.denote → OracleComp T β) :
    ((c.bind (.ret e)).eval ρ >>= k) = (c.eval ρ >>= fun q => k (e.eval (.cons q ρ))) := by
  simp only [Comp.eval, bind_assoc, pure_bind]

/-- Direct coupled step simulation for `roM5ShadowArmC` against `evalHkdfRoPure` over ANY
    atomic interface `A` with `A.fwdU = I.fwdU` (`aiAuthPrim`, `aiPrfMk`, `aiPrfHmac`). -/
theorem roM5ShadowArmC_sim_bind {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T} (hfwd : A.fwdU = I.fwdU)
    {S : Setup} (checkAuth : Bool) (cap : ℕ) {nOn nRo nRoot : ℕ}
    {Γ : List (Ty pqAtomicSig)} {β : Type}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) (ρ : Env Γ)
    (mst : AuthM5State S) (ms : authM5ShadowStTy.denote) (sec : Bytes)
    (hmsE : msE.eval ρ = ms) (hsecE : secE.eval ρ = sec)
    (hInv : AuthM5ShadowInv cap nOn nRo nRoot mst ms) (hCap : nRo + 1 ≤ cap)
    (kA : authRespAtomicTy.denote × authM5ShadowStTy.denote → OracleComp T β)
    (kS : AuthResponse × AuthM5State S → OracleComp T β)
    (hK : ∀ pA pS,
      (authCodec S).rdec (.roQuery sec) pA.1 = pS.1 →
      AuthM5ShadowInv cap nOn (nRo + 1) nRoot pS.2 pA.2 →
      kA pA = kS pS) :
    ((roM5ShadowArmC A checkAuth cap msE secE).eval ρ >>= kA) =
      ((if checkAuth && mst.hyb.base.hasWonAuth then pure (.noneResp, mst)
        else I.liftP (evalHkdfRoPure mst.hyb.base.roCache sec) >>= fun p =>
          pure (.drKeyResp p.1,
            { mst with hyb := { mst.hyb with base := { mst.hyb.base with roCache := p.2 } } })) >>= kS) := by
  have hRoList : atomRoCache ms.1.1.1 = mst.hyb.base.roCache.map (Prod.map id drKeyToVal) := by
    rw [hInv.val_eq]; exact embedVal_authM5_roCache mst
  have hCapStep : (atomRoCache ms.1.1.1).length + 1 ≤ cap := by
    rw [hRoList, List.length_map]; exact Nat.le_trans (Nat.add_le_add_right hInv.lists.roCache_le 1) hCap
  have hBranch :
      ∀ (ρ0 : Env (.prod authM5ShadowStTy (PB 192) :: Γ)),
        ρ0 = .cons (ms, sec) ρ →
        ((roShadowStepC A cap (m5RoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0))) (.snd .v0)).bind
          (.ret (.pair (aDrKeyAtomicE (.fst .v0))
            (.pair (m5SetRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0)))
              (.pair (.snd (.snd .v0)) (.snd (.snd (.fst .v1)))))))).eval ρ0 >>= kA =
        (I.liftP (evalHkdfRoPure mst.hyb.base.roCache sec) >>= fun p =>
          kS (.drKeyResp p.1,
            { mst with hyb := { mst.hyb with base := { mst.hyb.base with roCache := p.2 } } })) := by
    intro ρ0 hρ0
    subst hρ0
    have ⟨hStepMap, hStepSup⟩ :=
      roShadowStepC_sim A cap (atomRoCache ms.1.1.1) ms.2.1 sec
        (m5RoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0))) (.snd .v0)
        (.cons (ms, sec) ρ) (.nil : Env [])
        hInv.ro_shadow.both_valid.ro_valid hInv.ro_shadow.ro_nodup hCapStep
        (by rw [m5RoCacheE_eval]; rfl) rfl rfl
    rw [eval_bind_ret]
    generalize (roShadowStepC A cap (m5RoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0))) (.snd .v0)).eval
      (.cons (ms, sec) ρ) = step at hStepMap hStepSup ⊢
    have hMapEq :
        Prod.map id Prod.fst <$> step =
        Prod.map drKeyToVal (List.map (Prod.map id drKeyToVal)) <$>
          I.liftP (evalHkdfRoPure mst.hyb.base.roCache sec) := by
      rw [hStepMap, hRoList, List.find?_map]
      unfold evalHkdfRoPure
      have hPred : ((fun p : Bytes × drKeyTy.denote => p.1 == sec) ∘ Prod.map id drKeyToVal) =
          (fun (k, _) => k == sec) := rfl
      rw [hPred]
      cases mst.hyb.base.roCache.find? (fun (k, _) => k == sec) with
      | some p =>
        rcases p with ⟨k, dk⟩
        simp only [Option.map, Prod.map, id_eq, Iface.liftP, simulateQ_pure, map_pure]
      | none =>
        rw [mapSamp_eval hfwd .drKey96 .nil]
        simp only [Option.map, PSamp.run, Iface.liftP, map_eq_bind_pure_comp, simulateQ_bind,
          simulateQ_pure, bind_assoc, pure_bind, Function.comp_def, Prod.map, id_eq,
          embedVal, embedBase, drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV, List.map_cons]
    refine bind_congr_of_map_eq_inj hMapEq ?_ ?_
    · intro b1 _ b2 _ hEq
      simp only [Prod.map, Prod.mk.injEq] at hEq
      have h1 := drKeyToVal_inj hEq.1
      have h2 : b1.2 = b2.2 := by
        have hInjL : Function.Injective (List.map (Prod.map (id : Bytes → Bytes) drKeyToVal)) := by
          intro l1 l2 hl
          induction l1 generalizing l2 with
          | nil => cases l2 with | nil => rfl | cons _ _ => simp at hl
          | cons x t1 ih =>
            cases l2 with
            | nil => simp at hl
            | cons y t2 =>
              simp only [List.map_cons, List.cons.injEq, Prod.map, id_eq, Prod.mk.injEq] at hl
              exact congrArg₂ List.cons (Prod.ext hl.1.1 (drKeyToVal_inj hl.1.2)) (ih hl.2)
        exact hInjL hEq.2
      exact Prod.ext h1 h2
    · intro q hq b _ hEq
      simp only [Prod.map, id_eq, Prod.mk.injEq] at hEq
      rcases hStepSup q hq with ⟨hLen, hValid', hNodup'⟩
      let ρ1 : Env (.prod (drKeyT (ℓ := 0) (Pt := Empty)) (.prod roListAtomicTy roAvlTy) ::
          .prod authM5ShadowStTy (PB 192) :: Γ) := .cons q (.cons (ms, sec) ρ)
      have hResp : (aDrKeyAtomicE (.fst .v0)).eval ρ1 =
          embedVal authRespTy (authRespToVal (.drKeyResp b.1)) :=
        aDrKeyAtomicE_eval (.fst .v0) ρ1 b.1 hEq.1
      have hMst : (m5SetRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0))).eval ρ1 =
          embedVal authM5StateTy (authM5StateToVal
            { mst with hyb := { mst.hyb with base := { mst.hyb.base with roCache := b.2 } } }) :=
        m5SetRoCacheE_eval (.fst (.fst .v1)) (.fst (.snd .v0)) ρ1
          mst b.2 hInv.val_eq hEq.2
      have hInv' : AuthM5ShadowInv cap nOn (nRo + 1) nRoot
          { mst with hyb := { mst.hyb with base := { mst.hyb.base with roCache := b.2 } } }
          ((m5SetRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0))).eval ρ1,
            (q.2.2, ms.2.2)) := by
        refine ⟨hMst, hInv.lists.withCaches ?_ hInv.lists.rootRoCache_le, ?_⟩
        · have hLen' : (b.2.map (Prod.map id drKeyToVal)).length ≤
              (mst.hyb.base.roCache.map (Prod.map id drKeyToVal)).length + 1 := by
            rw [← hEq.2, ← hRoList]; exact hLen
          simp only [List.length_map] at hLen'
          have := hInv.lists.roCache_le; omega
        · rw [hMst]
          have hRoEq : atomRoCache (embedVal authM5StateTy (authM5StateToVal
              { mst with hyb := { mst.hyb with base := { mst.hyb.base with roCache := b.2 } } })).1.1 =
              q.2.1 := by
            rw [embedVal_authM5_roCache, hEq.2]
          have hRtEq : atomRootRoCache (embedVal authM5StateTy (authM5StateToVal
              { mst with hyb := { mst.hyb with base := { mst.hyb.base with roCache := b.2 } } })).1.1 =
              atomRootRoCache ms.1.1.1 := by
            rw [embedVal_authM5_rootRoCache, hInv.val_eq, embedVal_authM5_rootRoCache]
          exact ⟨⟨hRoEq ▸ hValid', hRtEq ▸ hInv.ro_shadow.both_valid.root_valid⟩,
            hRoEq ▸ hNodup', hRtEq ▸ hInv.ro_shadow.root_nodup⟩
      have hPairEq :
          (Expr.pair (aDrKeyAtomicE (.fst .v0))
            (Expr.pair (m5SetRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0)))
              (Expr.pair (.snd (.snd .v0)) (.snd (.snd (.fst .v1)))))).eval ρ1 =
          (embedVal authRespTy (authRespToVal (.drKeyResp b.1)),
            ((m5SetRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0))).eval ρ1,
              (q.2.2, ms.2.2))) := by
        simp only [Expr.eval, hResp]
        rfl
      rw [hPairEq]
      exact hK _ _ (rdec_embed_authResp S (.roQuery sec) (.drKeyResp b.1)) hInv'
  unfold roM5ShadowArmC
  rw [Comp.eval, Comp.eval, Expr.eval, hmsE, hsecE, pure_bind]
  cases checkAuth with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    exact hBranch (.cons (ms, sec) ρ) rfl
  | true =>
    simp only [Bool.true_and, ↓reduceIte]
    rw [Comp.eval]
    let ρ0 : Env (.prod authM5ShadowStTy (PB 192) :: Γ) := .cons (ms, sec) ρ
    have hWon : (m5HasWonE (.fst (.fst .v0))).eval ρ0 = mst.hyb.base.hasWonAuth :=
      m5HasWonE_eval (.fst (.fst .v0)) ρ0 mst hInv.val_eq
    change (if (m5HasWonE (.fst (.fst .v0))).eval ρ0 = true then _ else _) >>= kA = _
    rw [hWon]
    by_cases hW : mst.hyb.base.hasWonAuth = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hW), ite_eq_left_of_eq_true _ _ (eq_true hW)]
      simp only [Comp.eval, Expr.eval, Env.get, Expr.v0, pure_bind]
      exact hK (aNoneAtomicE.eval ρ0, ms) (.noneResp, mst)
        rfl (hInv.mono (le_refl _) (Nat.le_succ _) (le_refl _))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hW), ite_eq_right_of_eq_false _ _ (eq_false hW), bind_assoc]
      simp only [pure_bind]
      exact hBranch ρ0 rfl

/-- Direct coupled step simulation for `roRootM5ShadowArmC` against `evalRootKdfRoPure` over ANY
    atomic interface `A` with `A.fwdU = I.fwdU` (`aiAuthPrim`, `aiPrfMk`, `aiPrfHmac`). -/
theorem roRootM5ShadowArmC_sim_bind {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T} (hfwd : A.fwdU = I.fwdU)
    {S : Setup} (checkAuth : Bool) (cap : ℕ) {nOn nRo nRoot : ℕ}
    {Γ : List (Ty pqAtomicSig)} {β : Type}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ : Env Γ)
    (mst : AuthM5State S) (ms : authM5ShadowStTy.denote) (rk dh : Bytes)
    (hmsE : msE.eval ρ = ms) (hinpE : inpE.eval ρ = (rk, dh))
    (hInv : AuthM5ShadowInv cap nOn nRo nRoot mst ms) (hCap : nRoot + 1 ≤ cap)
    (kA : authRespAtomicTy.denote × authM5ShadowStTy.denote → OracleComp T β)
    (kS : AuthResponse × AuthM5State S → OracleComp T β)
    (hK : ∀ pA pS,
      (authCodec S).rdec (.roRootQuery rk dh) pA.1 = pS.1 →
      AuthM5ShadowInv cap nOn nRo (nRoot + 1) pS.2 pA.2 →
      kA pA = kS pS) :
    ((roRootM5ShadowArmC A checkAuth cap msE inpE).eval ρ >>= kA) =
      ((if checkAuth && mst.hyb.base.hasWonAuth then pure (.noneResp, mst)
        else I.liftP (evalRootKdfRoPure mst.hyb.base.rootRoCache rk dh) >>= fun p =>
          pure (.rootKdfResp p.1.1 p.1.2,
            { mst with hyb := { mst.hyb with base := { mst.hyb.base with rootRoCache := p.2 } } })) >>= kS) := by
  have hRtList : atomRootRoCache ms.1.1.1 = mst.hyb.base.rootRoCache := by
    rw [hInv.val_eq]; exact embedVal_authM5_rootRoCache mst
  have hCapStep : (atomRootRoCache ms.1.1.1).length + 1 ≤ cap := by
    rw [hRtList]; exact Nat.le_trans (Nat.add_le_add_right hInv.lists.rootRoCache_le 1) hCap
  have hBranch :
      ∀ (ρ0 : Env (.prod authM5ShadowStTy (.prod (PB 32) (PB 32)) :: Γ)),
        ρ0 = .cons (ms, (rk, dh)) ρ →
        ((roRootShadowStepC A cap (m5RootRoCacheE (.fst (.fst .v0))) (.snd (.snd (.fst .v0))) (.snd .v0)).bind
          (.ret (.pair (aRootKdfAtomicE (.fst .v0))
            (.pair (m5SetRootRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0)))
              (.pair (.fst (.snd (.fst .v1))) (.snd (.snd .v0))))))).eval ρ0 >>= kA =
        (I.liftP (evalRootKdfRoPure mst.hyb.base.rootRoCache rk dh) >>= fun p =>
          kS (.rootKdfResp p.1.1 p.1.2,
            { mst with hyb := { mst.hyb with base := { mst.hyb.base with rootRoCache := p.2 } } })) := by
    intro ρ0 hρ0
    subst hρ0
    have ⟨hStepMap, hStepSup⟩ :=
      roRootShadowStepC_sim A cap (atomRootRoCache ms.1.1.1) ms.2.2 (rk, dh)
        (m5RootRoCacheE (.fst (.fst .v0))) (.snd (.snd (.fst .v0))) (.snd .v0)
        (.cons (ms, (rk, dh)) ρ) (.nil : Env []) (fun _ => (.nil : Env []))
        hInv.ro_shadow.both_valid.root_valid hInv.ro_shadow.root_nodup hCapStep
        (by rw [m5RootRoCacheE_eval]; rfl) rfl rfl
    rw [eval_bind_ret]
    generalize (roRootShadowStepC A cap (m5RootRoCacheE (.fst (.fst .v0))) (.snd (.snd (.fst .v0))) (.snd .v0)).eval
      (.cons (ms, (rk, dh)) ρ) = step at hStepMap hStepSup ⊢
    have hMapEq :
        Prod.map id Prod.fst <$> step =
        id <$> I.liftP (evalRootKdfRoPure mst.hyb.base.rootRoCache rk dh) := by
      rw [hStepMap, hRtList, id_map]
      unfold evalRootKdfRoPure
      have hPred : (fun p : (Bytes × Bytes) × (Bytes × Bytes) => p.1.1 == rk && p.1.2 == dh) =
          (fun (k, _) => k == (rk, dh)) := funext fun ⟨⟨_, _⟩, _⟩ => rfl
      rw [hPred]
      cases mst.hyb.base.rootRoCache.find? (fun (k, _) => k == (rk, dh)) with
      | some p =>
        rcases p with ⟨_, out⟩
        simp only [Iface.liftP, simulateQ_pure]
      | none =>
        rw [mapSamp_eval hfwd .bytes32 .nil]
        simp only [PSamp.run, Iface.liftP, map_eq_bind_pure_comp, simulateQ_bind, simulateQ_pure,
          bind_assoc, pure_bind, Function.comp_def, embedVal, embedBase]
    refine bind_congr_of_map_eq_inj hMapEq (fun _ _ _ _ h => h) ?_
    intro q hq b _ hEq
    rcases b with ⟨⟨rk1, ck1⟩, rrc'⟩
    simp only [Prod.map, id_eq, Prod.mk.injEq] at hEq
    rcases hStepSup q hq with ⟨hLen, hValid', hNodup'⟩
    let ρ1 : Env (.prod (.prod (PB 32) (PB 32)) (.prod roRootListAtomicTy roRootAvlTy) ::
        .prod authM5ShadowStTy (.prod (PB 32) (PB 32)) :: Γ) := .cons q (.cons (ms, (rk, dh)) ρ)
    have hResp : (aRootKdfAtomicE (.fst .v0)).eval ρ1 =
        embedVal authRespTy (authRespToVal (.rootKdfResp rk1 ck1)) :=
      aRootKdfAtomicE_eval (.fst .v0) ρ1 rk1 ck1 hEq.1
    have hMst : (m5SetRootRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0))).eval ρ1 =
        embedVal authM5StateTy (authM5StateToVal
          { mst with hyb := { mst.hyb with base := { mst.hyb.base with rootRoCache := rrc' } } }) :=
      m5SetRootRoCacheE_eval (.fst (.fst .v1)) (.fst (.snd .v0)) ρ1
        mst rrc' hInv.val_eq hEq.2
    have hInv' : AuthM5ShadowInv cap nOn nRo (nRoot + 1)
        { mst with hyb := { mst.hyb with base := { mst.hyb.base with rootRoCache := rrc' } } }
        ((m5SetRootRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0))).eval ρ1,
          (ms.2.1, q.2.2)) := by
      refine ⟨hMst, hInv.lists.withCaches hInv.lists.roCache_le ?_, ?_⟩
      · have hLen' : rrc'.length ≤ mst.hyb.base.rootRoCache.length + 1 := by
          rw [← hEq.2, ← hRtList]; exact hLen
        have := hInv.lists.rootRoCache_le; omega
      · rw [hMst]
        have hRoEq : atomRoCache (embedVal authM5StateTy (authM5StateToVal
            { mst with hyb := { mst.hyb with base := { mst.hyb.base with rootRoCache := rrc' } } })).1.1 =
            atomRoCache ms.1.1.1 := by
          rw [embedVal_authM5_roCache, hInv.val_eq, embedVal_authM5_roCache]
        have hRtEq : atomRootRoCache (embedVal authM5StateTy (authM5StateToVal
            { mst with hyb := { mst.hyb with base := { mst.hyb.base with rootRoCache := rrc' } } })).1.1 =
            q.2.1 := by
          rw [embedVal_authM5_rootRoCache, hEq.2]
        exact ⟨⟨hRoEq ▸ hInv.ro_shadow.both_valid.ro_valid, hRtEq ▸ hValid'⟩,
          hRoEq ▸ hInv.ro_shadow.ro_nodup, hRtEq ▸ hNodup'⟩
    have hPairEq :
        (Expr.pair (aRootKdfAtomicE (.fst .v0))
          (Expr.pair (m5SetRootRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0)))
            (Expr.pair (.fst (.snd (.fst .v1))) (.snd (.snd .v0))))).eval ρ1 =
        (embedVal authRespTy (authRespToVal (.rootKdfResp rk1 ck1)),
          ((m5SetRootRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0))).eval ρ1,
            (ms.2.1, q.2.2))) := by
      simp only [Expr.eval, hResp]
      rfl
    rw [hPairEq]
    exact hK _ _ (rdec_embed_authResp S (.roRootQuery rk dh) (.rootKdfResp rk1 ck1)) hInv'
  unfold roRootM5ShadowArmC
  rw [Comp.eval, Comp.eval, Expr.eval, hmsE, hinpE, pure_bind]
  cases checkAuth with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    exact hBranch (.cons (ms, (rk, dh)) ρ) rfl
  | true =>
    simp only [Bool.true_and, ↓reduceIte]
    rw [Comp.eval]
    let ρ0 : Env (.prod authM5ShadowStTy (.prod (PB 32) (PB 32)) :: Γ) := .cons (ms, (rk, dh)) ρ
    have hWon : (m5HasWonE (.fst (.fst .v0))).eval ρ0 = mst.hyb.base.hasWonAuth :=
      m5HasWonE_eval (.fst (.fst .v0)) ρ0 mst hInv.val_eq
    change (if (m5HasWonE (.fst (.fst .v0))).eval ρ0 = true then _ else _) >>= kA = _
    rw [hWon]
    by_cases hW : mst.hyb.base.hasWonAuth = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hW), ite_eq_left_of_eq_true _ _ (eq_true hW)]
      simp only [Comp.eval, Expr.eval, Env.get, Expr.v0, pure_bind]
      exact hK (aNoneAtomicE.eval ρ0, ms) (.noneResp, mst)
        rfl (hInv.mono (le_refl _) (le_refl _) (Nat.le_succ _))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hW), ite_eq_right_of_eq_false _ _ (eq_false hW), bind_assoc]
      simp only [pure_bind]
      exact hBranch ρ0 rfl

/-- Deterministic post-step AVL sync lemma: given any `(resp, mst')` with `CacheStepAtMostOne` on
    both RO caches within capacity `cap`, `syncM5ShadowRespC` evaluates to `pure (respAtom, (mstAtom', avls'))`
    preserving `AuthM5ShadowInv`. -/
theorem syncM5ShadowRespC_eval_pure {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {S : Setup} {Γ : List (Ty pqAtomicSig)} (cap : ℕ) {nOn' nRo' nRoot' : ℕ}
    (mst : AuthM5State S) (ms : authM5ShadowStTy.denote)
    (resp : AuthResponse) (mst' : AuthM5State S)
    (rsmE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ)
    (hRel : RoBothShadowRel cap ms.1.1.1 ms.2)
    (hValPre : ms.1 = embedVal authM5StateTy (authM5StateToVal mst))
    (hRsmE : rsmE.eval ρ = (embedVal authRespTy (authRespToVal resp),
                            embedVal authM5StateTy (authM5StateToVal mst')))
    (hBothE : roBothE.eval ρ = ms.2)
    (hLists' : AuthM5ListsBounded nOn' nRo' nRoot' mst')
    (hRoStep : CacheStepAtMostOne mst.hyb.base.roCache mst'.hyb.base.roCache)
    (hRtStep : CacheStepAtMostOne mst.hyb.base.rootRoCache mst'.hyb.base.rootRoCache)
    (hRoCap : nRo' ≤ cap) (hRtCap : nRoot' ≤ cap) :
    ∃ avls' : roBothAvlTy.denote,
      (syncM5ShadowRespC (I := I) cap rsmE roBothE).eval ρ =
        pure (embedVal authRespTy (authRespToVal resp),
          (embedVal authM5StateTy (authM5StateToVal mst'), avls')) ∧
      AuthM5ShadowInv cap nOn' nRo' nRoot' mst'
        (embedVal authM5StateTy (authM5StateToVal mst'), avls') := by
  have hRoStepAtom : CacheStepAtMostOne (atomRoCache ms.1.1.1)
      (atomRoCache (embedVal authM5StateTy (authM5StateToVal mst')).1.1) := by
    rw [hValPre, embedVal_authM5_roCache, embedVal_authM5_roCache]
    exact cacheStepAtMostOne_roCache_map hRoStep
  have hRtStepAtom : CacheStepAtMostOne (atomRootRoCache ms.1.1.1)
      (atomRootRoCache (embedVal authM5StateTy (authM5StateToVal mst')).1.1) := by
    rw [hValPre, embedVal_authM5_rootRoCache, embedVal_authM5_rootRoCache]
    exact hRtStep
  have hRoCap' : (atomRoCache (embedVal authM5StateTy (authM5StateToVal mst')).1.1).length ≤ cap := by
    rw [embedVal_authM5_roCache, List.length_map]; exact Nat.le_trans hLists'.roCache_le hRoCap
  have hRtCap' : (atomRootRoCache (embedVal authM5StateTy (authM5StateToVal mst')).1.1).length ≤ cap := by
    rw [embedVal_authM5_rootRoCache]; exact Nat.le_trans hLists'.rootRoCache_le hRtCap
  dsimp only [syncM5ShadowRespC, Comp.eval, Expr.eval]
  rw [hRsmE, hBothE, pure_bind]
  obtain ⟨avls', hSync, hRel'⟩ :=
    syncRoBothC_sim (I := I) cap ms.1.1.1 (embedVal authM5StateTy (authM5StateToVal mst')).1.1 ms.2
      (m5RoCacheE (.snd (.fst .v0))) (m5RootRoCacheE (.snd (.fst .v0))) (.snd .v0)
      (.cons ((embedVal authRespTy (authRespToVal resp),
        embedVal authM5StateTy (authM5StateToVal mst')), ms.2) ρ)
      hRel hRoStepAtom hRtStepAtom hRoCap' hRtCap'
      (by rw [m5RoCacheE_eval]; rfl) (by rw [m5RootRoCacheE_eval]; rfl) rfl
  rw [hSync, pure_bind]
  exact ⟨avls', rfl, ⟨rfl, hLists', hRel'⟩⟩

/-- One-stop online arm coupling: combines `liftM5Comp1` + `syncM5ShadowRespC` against ANY
    abstract `OracleComp T (AuthResponse × AuthM5State S)` without needing state injectivity. -/
theorem m5_online_arm_sim_bind {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (hZero : ∀ g, tl.unsupportedW g = 0)
    {S : Setup} {a : PT} {Γ : List (Ty pqAtomicSig)} {β : Type}
    (cap : ℕ) {nOn nRo nRoot nOn' nRo' nRoot' : ℕ}
    (c : Comp pqxdhOps I [a] RSM5)
    (argE : Expr pqAtomicOps Γ (embedTy a))
    (roBothE : Expr pqAtomicOps (.prod authRespAtomicTy authM5AtomicTy :: Γ) roBothAvlTy)
    (ρ : Env Γ) (mst : AuthM5State S) (ms : authM5ShadowStTy.denote)
    (t : AuthQuery S) (mS : OracleComp T (AuthResponse × AuthM5State S))
    (hInv : AuthM5ShadowInv cap nOn nRo nRoot mst ms)
    (hBothE : ∀ rsm, roBothE.eval (.cons rsm ρ) = ms.2)
    (hEval : c.eval (.cons (projVal a (argE.eval ρ)) .nil) =
      Prod.map authRespToVal authM5StateToVal <$> mS)
    (hSup : ∀ pS ∈ support mS,
      AuthM5ListsBounded nOn' nRo' nRoot' pS.2 ∧
      CacheStepAtMostOne mst.hyb.base.roCache pS.2.hyb.base.roCache ∧
      CacheStepAtMostOne mst.hyb.base.rootRoCache pS.2.hyb.base.rootRoCache)
    (hRoCap : nRo' ≤ cap) (hRtCap : nRoot' ≤ cap)
    (kA : authRespAtomicTy.denote × authM5ShadowStTy.denote → OracleComp T β)
    (kS : AuthResponse × AuthM5State S → OracleComp T β)
    (hK : ∀ pA pS,
      (authCodec S).rdec t pA.1 = pS.1 →
      AuthM5ShadowInv cap nOn' nRo' nRoot' pS.2 pA.2 →
      kA pA = kS pS) :
    (((liftM5Comp1 tl c argE).bind (syncM5ShadowRespC (I := A.toIface) cap .v0 roBothE)).eval ρ >>= kA) =
      (mS >>= kS) := by
  simp only [Comp.eval, bind_assoc]
  rw [liftM5Comp1_eval tl hZero c argE ρ, hEval, Functor.map_map, bind_map_left]
  refine bind_congr_of_forall_mem_support mS fun pS hpS => ?_
  rcases hSup pS hpS with ⟨hLists', hRoStep, hRtStep⟩
  obtain ⟨avls', hSync, hInv'⟩ :=
    syncM5ShadowRespC_eval_pure (I := A.toIface) cap mst ms pS.1 pS.2 .v0 roBothE
      (.cons (embedVal RSM5 (Prod.map authRespToVal authM5StateToVal pS)) ρ)
      hInv.ro_shadow hInv.val_eq rfl (hBothE _) hLists' hRoStep hRtStep hRoCap hRtCap
  rw [hSync, pure_bind]
  exact hK _ pS (rdec_embed_authResp S t pS.1) hInv'

/-! ## Section 4: `pqxdhOps` Expression & Base Handler Simulation Lemmas -/

theorem bKeyEq_eval {S : Setup} {Γ : List PT} (a b : Expr pqxdhOps Γ bKeyTy) (env : Env Γ)
    (ka kb : BKey S) (ha : a.eval env = bKeyToVal ka) (hb : b.eval env = bKeyToVal kb) :
    (bKeyEq a b).eval env = (ka == kb) := by
  simp only [bKeyEq, eLet, eCaseSum, Expr.eval, ha, hb]
  cases ka with
  | inl x =>
    rcases x with ⟨sid1, dh1⟩
    cases kb with
    | inl y =>
      rcases y with ⟨sid2, dh2⟩
      simp only [bKeyToVal, Expr.eval, Env.get, v, Ext.wk, bytesBeq_eval]
      let env2 : Env (.prod sessionIdTy (B 32) :: .prod sessionIdTy (B 32) ::
          .prod bKeyTy bKeyTy :: Γ) :=
        .cons (sessionIdToVal sid2, dh2) (.cons (sessionIdToVal sid1, dh1)
          (.cons (Sum.inl (sessionIdToVal sid1, dh1), Sum.inl (sessionIdToVal sid2, dh2)) env))
      have hSid := sidEq_eval (S := S)
        (.fst (.var (.succ .zero))) (.fst (.var .zero)) env2 sid1 sid2 rfl rfl
      simp only [env2] at hSid ⊢
      rw [hSid]
      rfl
    | inr _ => rfl
  | inr x =>
    rcases x with ⟨rk1, dh1⟩
    cases kb with
    | inl _ => rfl
    | inr y =>
      rcases y with ⟨rk2, dh2⟩
      simp only [bKeyToVal, Expr.eval, Env.get, v, Ext.wk, bytesBeq_eval]
      rfl

theorem mkKeyEq_eval {S : Setup} {Γ : List PT} (a b : Expr pqxdhOps Γ mkKeyTy) (env : Env Γ)
    (ka kb : MkKey S) (ha : a.eval env = mkKeyToVal ka) (hb : b.eval env = mkKeyToVal kb) :
    (mkKeyEq a b).eval env = (ka == kb) := by
  rcases ka with ⟨b1, s1⟩
  rcases kb with ⟨b2, s2⟩
  simp only [mkKeyEq, Expr.eval, bytesBeq_eval]
  rw [bKeyEq_eval (.fst a) (.fst b) env b1 b2 (by simp [Expr.eval, ha]) (by simp [Expr.eval, hb])]
  simp only [ha, hb, mkKeyToVal]
  have hVec : (s1.toList == s2.toList) = (s1 == s2) := by
    cases h : (s1 == s2)
    · simp only [beq_eq_false_iff_ne] at h ⊢
      intro hL; exact h (List.Vector.eq s1 s2 hL)
    · simp only [beq_iff_eq] at h ⊢; rw [h]
  rw [hVec]
  rfl

theorem isTargetB2RootKeyE_eval {S : Setup} {Γ : List PT}
    (tk? : Expr pqxdhOps Γ (.opt bKeyTy)) (rk : Expr pqxdhOps Γ (B 32)) (env : Env Γ)
    (target? : Option (BKey S)) (rkVal : Bytes)
    (htk : tk?.eval env = target?.map bKeyToVal) (hrk : rk.eval env = rkVal) :
    (isTargetB2RootKeyE tk? rk).eval env =
      match target? with
      | some (.inr (rkT, _)) => rkT == rkVal
      | _ => false := by
  simp only [isTargetB2RootKeyE, eLet, eCaseOpt, eCaseSum, Expr.eval, Env.get, v, Ext.wk, htk, hrk]
  cases target? with
  | none => rfl
  | some bk =>
    cases bk with
    | inl _ => rfl
    | inr p =>
      rcases p with ⟨rkT, dhT⟩
      simp [bKeyToVal, bytesBeq_eval, Expr.eval]

theorem m5EraseEventsE_eval {S : Setup} {Γ : List PT}
    (m : Expr pqxdhOps Γ authM5StateTy) (env : Env Γ) (mst : AuthM5State S)
    (hm : m.eval env = authM5StateToVal mst) :
    (m5EraseEventsE m).eval env =
      authM5StateToVal
        { mst with hyb := { mst.hyb with base := { mst.hyb.base with
            sentOPKEvents := [], sentNoOPKEvents := [],
            recvdOPKEvents := [], recvdNoOPKEvents := [] } } } := by
  simp only [m5EraseEventsE, m5SetBase, m5Upd, m5Base, m5Hyb, m5Irc, m5Mkc,
    ahsUpd, ahsMk, ahsBase, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
    stUpd, stMk, asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
    asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
    asRoCache, asRootRoCache, asAdvKeys, eLet, v, Ext.wk, Expr.eval, Env.get,
    hm, authM5StateToVal, authHybridStateToVal, authStateToVal, List.map_nil]

theorem m5PersistPreparedSendE_eval {S : Setup} {Γ : List PT}
    (mstE : Expr pqxdhOps Γ authM5StateTy) (pE : Expr pqxdhOps Γ preparedM5SendTy)
    (env : Env Γ) (mst : AuthM5State S) (p : PreparedAuthM5Send S)
    (hm : mstE.eval env = authM5StateToVal mst) (hp : pE.eval env = preparedM5SendToVal p) :
    (m5PersistPreparedSendE mstE pE).eval env =
      authM5StateToVal
        { mst with hyb := { mst.hyb with base := { mst.hyb.base with
            roCache := p.roCache', rootRoCache := p.rootRoCache' } } } := by
  simp only [m5PersistPreparedSendE, m5SetBase, m5Upd, m5Base, m5Hyb, m5Irc, m5Mkc,
    ahsUpd, ahsMk, ahsBase, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
    stUpd, stMk, pmsRoCache, pmsRootRoCache, pmsCaches,
    asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
    asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
    asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents, asAdvKeys,
    eLet, v, Ext.wk, Expr.eval, Env.get, hm, hp,
    authM5StateToVal, authHybridStateToVal, authStateToVal, preparedM5SendToVal]

set_option maxRecDepth 4096 in
theorem finishAuthM5SendNoPE_eval {S : Setup} {Γ : List PT}
    (pE : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeedE ck1_1E : Expr pqxdhOps Γ (B 32))
    (spqrSalt?E : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsgE : Expr pqxdhOps Γ (B authMaxWireLen))
    (mkE : Expr pqxdhOps Γ msgKeysTy)
    (adE : Expr pqxdhOps Γ (B 8318))
    (aeadCtE : Expr pqxdhOps Γ (B authMaxWireLen))
    (msgPlainE : Expr pqxdhOps Γ (B authMaxMsgLen))
    (mstE : Expr pqxdhOps Γ authM5StateTy)
    (env : Env Γ) (p : PreparedAuthM5Send S)
    (mkSeed ck1_1 : Bytes) (spqrSalt? : Option Bytes) (pqMsg : Bytes)
    (mk : MessageKeys) (ad aeadCt msgPlain : Bytes) (mst : AuthM5State S)
    (hp : pE.eval env = preparedM5SendToVal p)
    (hms : mkSeedE.eval env = mkSeed) (hc1 : ck1_1E.eval env = ck1_1)
    (hsalt : spqrSalt?E.eval env = spqrSalt?) (hpq : pqMsgE.eval env = pqMsg)
    (hmk : mkE.eval env = msgKeysToVal mk) (had : adE.eval env = ad)
    (hct : aeadCtE.eval env = aeadCt) (hmp : msgPlainE.eval env = msgPlain)
    (hmst : mstE.eval env = authM5StateToVal mst) :
    (finishAuthM5SendNoPE pE mkSeedE ck1_1E spqrSalt?E pqMsgE mkE adE aeadCtE msgPlainE mstE).eval env =
      Prod.map authRespToVal authM5StateToVal
        (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
          p.isFreshPeer p.isIdealSend p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
          p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
          mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain
          p.roCache' p.rootRoCache' mst) := by
  unfold finishAuthM5SendNoPE finishAuthM5SendNoP
  simp only [m5Hyb, m5Upd, m5Irc, m5Mkc, ahsBase, ahsUpd, ahsMk, ahsInitKemRecs, ahsRecvKemRecs,
    ahsIdealSessions, stUpd, stMk, pmsSid, pmsUEntry, pmsPeer?, pmsFlags, pmsIsFresh, pmsIsIdeal,
    pmsSpkHon, pmsOpkHon, pmsPqspkHon, pmsBundle, pmsM01, pmsKeys7,
    pmsEkASk, pmsEkAPk, pmsSs, pmsKemCt, pmsEphASk, pmsEphAPk, pmsDrKey, pmsRk1, pmsCk1_0,
    pmsRkCk, pmsRoCache, pmsRootRoCache, pmsCaches,
    peIkAPk, pkbIkB, pkbSpkId, pkbSpkB, pkbOpkB?, pkbPqspkId, pkbPqspkB,
    hdMk, pmMk, seMk, soMk, snoMk, ikrMk, iasMk, aSendFresh, aSendUnfresh,
    isSomeE, optFst, optSnd,
    asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
    asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
    asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents, asAdvKeys,
    eLet, eCaseOpt, v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_succ, Env.get_zero,
    bytesBeq_eval, hp, hms, hc1, hsalt, hpq, hmk, had, hct, hmp, hmst,
    preparedM5SendToVal, authM5StateToVal, authHybridStateToVal, authStateToVal,
    principalEntryToVal, preKeyBundleToVal, _root_.SignalPqxdh.LegacyCosted.bundleV,
    msgKeysToVal, drKeyToVal, Prod.map]
  cases p.peerPrincipal? with
  | none =>
    cases p.bundle.opkB? <;> cases p.isIdealSend <;>
      simp [bne, authRespToVal,
        _root_.SignalPqxdh.LegacyCosted.hdrV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authSessionEntryToVal,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.initKemRecordToVal, idealAuthSessionToVal]
  | some pp =>
    rcases pp with ⟨pid, pE⟩
    cases p.bundle.opkB? with
    | none =>
      cases p.isIdealSend <;>
        simp [bne, authRespToVal,
          _root_.SignalPqxdh.LegacyCosted.hdrV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authSessionEntryToVal,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.initKemRecordToVal, idealAuthSessionToVal,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sentNoOPKEventToVal, principalEntryToVal]
    | some op =>
      rcases op with ⟨oid, opk⟩
      cases p.isIdealSend <;>
        simp [bne, authRespToVal,
          _root_.SignalPqxdh.LegacyCosted.hdrV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authSessionEntryToVal,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.initKemRecordToVal, idealAuthSessionToVal,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sentOPKEventToVal, principalEntryToVal]

private theorem m5_checkAuth_gate_rsm5 {S : Setup} (checkAuth : Bool)
    {Γ₁ Δ : List PT} (mst : Var Γ₁ authM5StateTy) [h₁ : Ext Γ₁ Δ]
    (env : Env Δ) (m : AuthM5State S)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal m)
    (body : Comp pqxdhOps pqPrimIface (authStateTy :: Δ) RSM5)
    (rhs : OracleComp PrimBaseSpec (AuthResponse × AuthM5State S))
    (hBody : body.eval (@Env.cons _ _ authStateTy (authStateToVal m.hyb.base) env) =
      Prod.map authRespToVal authM5StateToVal <$> rhs) :
    ((if checkAuth = true then fun b =>
        .ite (asHasWonAuth (v (.zero : Var (authStateTy :: Δ) authStateTy)))
          (.ret (.pair aNone (v mst))) b
      else id) body).eval (@Env.cons _ _ authStateTy (authStateToVal m.hyb.base) env) =
      Prod.map authRespToVal authM5StateToVal <$>
        (if (checkAuth && m.hyb.base.hasWonAuth) = true then pure (.noneResp, m) else rhs) := by
  cases checkAuth with
  | false => simpa using hBody
  | true =>
    simp only [Bool.true_and, ↓reduceIte]
    rw [Comp.eval]
    have hWon : (asHasWonAuth (v (.zero : Var (authStateTy :: Δ) authStateTy))).eval
        (@Env.cons _ _ authStateTy (authStateToVal m.hyb.base) env) = m.hyb.base.hasWonAuth := by
      simp [asHasWonAuth, v, Expr.eval, authStateToVal]
    rw [hWon]
    by_cases hW : m.hyb.base.hasWonAuth = true
    · simp [hW, aNone, v, Comp.eval, Expr.eval, hm,
        authRespToVal, _root_.SignalPqxdh.LegacyCosted.authRenc, Prod.map]
    · simp only [hW]
      exact hBody

private theorem m5_checkAuth_gate_opt {S : Setup} {α : Type} {τ : PT}
    (toVal : α → τ.denote) (checkAuth : Bool)
    {Δ : List PT} (env : Env Δ) (m : AuthM5State S)
    (body : Comp pqxdhOps pqPrimIface (authStateTy :: Δ) (.opt τ))
    (rhs : OracleComp PrimBaseSpec (Option α))
    (hBody : body.eval (@Env.cons _ _ authStateTy (authStateToVal m.hyb.base) env) =
      Option.map toVal <$> rhs) :
    ((if checkAuth = true then fun b =>
        .ite (asHasWonAuth (v (.zero : Var (authStateTy :: Δ) authStateTy))) (.ret .none) b
      else id) body).eval (@Env.cons _ _ authStateTy (authStateToVal m.hyb.base) env) =
      Option.map toVal <$>
        (if (checkAuth && m.hyb.base.hasWonAuth) = true then pure none else rhs) := by
  cases checkAuth with
  | false => simpa using hBody
  | true =>
    simp only [Bool.true_and, ↓reduceIte]
    rw [Comp.eval]
    have hWon : (asHasWonAuth (v (.zero : Var (authStateTy :: Δ) authStateTy))).eval
        (@Env.cons _ _ authStateTy (authStateToVal m.hyb.base) env) = m.hyb.base.hasWonAuth := by
      simp [asHasWonAuth, v, Expr.eval, authStateToVal]
    rw [hWon]
    by_cases hW : m.hyb.base.hasWonAuth = true
    · simp [hW, Comp.eval, Expr.eval]
    · simp only [hW]
      exact hBody

theorem m5InitPrin1KeyB_eval (checkAuth : Bool) (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (m : AuthM5State S) (uv : Fin S.N_id)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal m) (hu : Env.get env (h₂.wk u) = uv.val)
    (hPrin : m.hyb.base.principals.length ≤ K) :
    (m5InitPrin1KeyB checkAuth K mst u (Δ := Δ)).eval env =
      Prod.map authRespToVal authM5StateToVal <$>
        stepAuthM5OtherPrim checkAuth S (.initPrin uv) m := by
  have hTake : (m.hyb.base.principals.map (Prod.map id principalEntryToVal)).take K =
      m.hyb.base.principals.map (Prod.map id principalEntryToVal) :=
    List.take_of_length_le (by simpa using hPrin)
  unfold m5InitPrin1KeyB stepAuthM5OtherPrim
  simp only [letV, eval_letC, m5Base, m5Hyb, ahsBase, v, Expr.eval, hm,
    authM5StateToVal, authHybridStateToVal]
  refine m5_checkAuth_gate_rsm5 checkAuth mst env m hm _ _ ?_
  simp only [eAny, bindV, asPrincipals, peMk, aNone, aInitPrin, m5SetBase, m5Upd, m5Hyb,
    m5Irc, m5Mkc, ahsUpd, ahsMk, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
    stUpd, stMk, asSecb, asHasWonAuth, asSpkBundles, asOpkEntries, asSessions,
    asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
    asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
    asRoCache, asRootRoCache, asAdvKeys,
    Comp.eval, Expr.eval, natEq_eval, samplePrim_bytes32_eval, queryPrim_eval, evalPrimQ, evalPrimOp,
    Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero,
    hm, hu, authM5StateToVal, authHybridStateToVal, authStateToVal, hTake,
    List.any_map, Function.comp_def, Prod.map, id_eq]
  split
  · simp [authRespToVal, _root_.SignalPqxdh.LegacyCosted.authRenc,
      authM5StateToVal, authHybridStateToVal, authStateToVal]
  · simp [sampleScalar32, map_bind, authRespToVal,
      _root_.SignalPqxdh.LegacyCosted.authRenc, authM5StateToVal,
      authHybridStateToVal, authStateToVal, principalEntryToVal]

theorem m5CorruptB_eval (checkAuth : Bool) (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (m : AuthM5State S) (uv : Fin S.N_id)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal m) (hu : Env.get env (h₂.wk u) = uv.val)
    (hPrin : m.hyb.base.principals.length ≤ K) :
    (m5CorruptB checkAuth K mst u (Δ := Δ)).eval env =
      Prod.map authRespToVal authM5StateToVal <$>
        stepAuthM5OtherPrim checkAuth S (.corruptIK uv) m := by
  have hTake : (m.hyb.base.principals.map (Prod.map id principalEntryToVal)).take K =
      m.hyb.base.principals.map (Prod.map id principalEntryToVal) :=
    List.take_of_length_le (by simpa using hPrin)
  unfold m5CorruptB stepAuthM5OtherPrim
  simp only [letV, eval_letC, m5Base, m5Hyb, ahsBase, v, Expr.eval, hm,
    authM5StateToVal, authHybridStateToVal]
  refine m5_checkAuth_gate_rsm5 checkAuth mst env m hm _ _ ?_
  simp only [caseOptV, eFind, eMap, asPrincipals, peUpd, peMk,
    peSecIKA0, peIkAPk, peSecIKAsign, peIkSignPk, aNone, aCorr, m5SetBase, m5Upd, m5Hyb,
    m5Irc, m5Mkc, ahsUpd, ahsMk, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
    stUpd, stMk, asSecb, asHasWonAuth, asSpkBundles, asOpkEntries, asSessions,
    asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
    asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
    asRoCache, asRootRoCache, asAdvKeys,
    Comp.eval, Expr.eval, natEq_eval, Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero,
    hm, hu, authM5StateToVal, authHybridStateToVal, authStateToVal, hTake,
    List.find?_map, Function.comp_def, Prod.map, id_eq]
  cases m.hyb.base.principals.find? (fun (idx, _) => idx == uv.val) with
  | none =>
    simp [authRespToVal, _root_.SignalPqxdh.LegacyCosted.authRenc,
      authM5StateToVal, authHybridStateToVal, authStateToVal]
  | some p =>
    rcases p with ⟨idx, e⟩
    simp only [Option.map, Prod.map, id_eq, principalEntryToVal, map_pure, authRespToVal,
      _root_.SignalPqxdh.LegacyCosted.authRenc, authM5StateToVal,
      authHybridStateToVal, authStateToVal, List.map_map, Function.comp_def]
    congr 2; congr 1; congr 1; congr 1; congr 1; congr 1
    refine List.map_congr_left fun ⟨i, pe⟩ _ => ?_
    dsimp only
    by_cases h : (i == uv.val) = true <;> simp [h]

theorem m5GenSpkB_eval (checkAuth : Bool) (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat .nat)) [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (m : AuthM5State S) (uv : Fin S.N_id) (jv : Fin S.N_recv)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal m)
    (hx : Env.get env (h₂.wk x) = (uv.val, jv.val))
    (hPrin : m.hyb.base.principals.length ≤ K) (hSpk : m.hyb.base.spkBundles.length ≤ K) :
    (m5GenSpkB checkAuth K mst x (Δ := Δ)).eval env =
      Prod.map authRespToVal authM5StateToVal <$>
        stepAuthM5OtherPrim checkAuth S (.genSPK uv jv) m := by
  have hTakeP : (m.hyb.base.principals.map (Prod.map id principalEntryToVal)).take K =
      m.hyb.base.principals.map (Prod.map id principalEntryToVal) :=
    List.take_of_length_le (by simpa using hPrin)
  have hTakeS : (m.hyb.base.spkBundles.map (Prod.map id spkBundleEntryToVal)).take K =
      m.hyb.base.spkBundles.map (Prod.map id spkBundleEntryToVal) :=
    List.take_of_length_le (by simpa using hSpk)
  unfold m5GenSpkB stepAuthM5OtherPrim
  simp only [letV, eval_letC, m5Base, m5Hyb, ahsBase, v, Expr.eval, hm,
    authM5StateToVal, authHybridStateToVal]
  refine m5_checkAuth_gate_rsm5 checkAuth mst env m hm _ _ ?_
  simp only [eAny, eFind, caseOptV, bindV, asPrincipals, asSpkBundles, sbMk, buMk,
    peIkAPk, peSecIKAsign, aNone, aBundle, m5SetBase, m5Upd, m5Hyb, m5Irc, m5Mkc,
    ahsUpd, ahsMk, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
    stUpd, stMk, asSecb, asHasWonAuth, asOpkEntries, asSessions,
    asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
    asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
    asRoCache, asRootRoCache, asAdvKeys,
    Comp.eval, Expr.eval, natEq_eval, nat2Eq_eval, encEC_eval, encKEM_eval, u32OfNat_eval,
    samplePrim_bytes32_eval, samplePrim_random64_eval, queryPrim_eval,
    Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero,
    hm, hx, authM5StateToVal, authHybridStateToVal, authStateToVal, hTakeP, hTakeS,
    List.any_map, List.find?_map, Function.comp_def, Prod.map, id_eq]
  split
  · simp [authRespToVal, _root_.SignalPqxdh.LegacyCosted.authRenc,
      authM5StateToVal, authHybridStateToVal, authStateToVal]
  · cases m.hyb.base.principals.find? (fun (idx, _) => idx == uv.val) with
    | none =>
      simp [authRespToVal, _root_.SignalPqxdh.LegacyCosted.authRenc,
        authM5StateToVal, authHybridStateToVal, authStateToVal]
    | some p =>
      rcases p with ⟨idx, uE⟩
      simp only [Option.map, Prod.map, id_eq, principalEntryToVal, evalPrimQ, evalPrimOp,
        _root_.SignalPqxdh.Security.sampleKemKeyGenPrim, sampleScalar32,
        bind_assoc, map_bind, map_pure, authRespToVal, _root_.SignalPqxdh.LegacyCosted.authRenc,
        _root_.SignalPqxdh.LegacyCosted.bundleV, authM5StateToVal,
        authHybridStateToVal, authStateToVal, spkBundleEntryToVal, List.map_cons]

theorem m5GenOpkB_eval (checkAuth : Bool) (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat (.prod .nat .nat)))
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (m : AuthM5State S) (uv : Fin S.N_id) (jv : Fin S.N_recv) (ov : Fin S.N_opk)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal m)
    (hx : Env.get env (h₂.wk x) = (uv.val, (jv.val, ov.val)))
    (hOpk : m.hyb.base.opkEntries.length ≤ K) :
    (m5GenOpkB checkAuth K mst x (Δ := Δ)).eval env =
      Prod.map authRespToVal authM5StateToVal <$>
        stepAuthM5OtherPrim checkAuth S (.genOPK uv jv ov) m := by
  have hTake : (m.hyb.base.opkEntries.map (Prod.map (fun x => (x.1, x.2.1, x.2.2)) opkEntryToVal)).take K =
      m.hyb.base.opkEntries.map (Prod.map (fun x => (x.1, x.2.1, x.2.2)) opkEntryToVal) :=
    List.take_of_length_le (by simpa using hOpk)
  unfold m5GenOpkB stepAuthM5OtherPrim
  simp only [letV, eval_letC, m5Base, m5Hyb, ahsBase, v, Expr.eval, hm,
    authM5StateToVal, authHybridStateToVal]
  refine m5_checkAuth_gate_rsm5 checkAuth mst env m hm _ _ ?_
  simp only [eAny, bindV, asOpkEntries, oeMk, aNone, aPk, m5SetBase, m5Upd, m5Hyb,
    m5Irc, m5Mkc, ahsUpd, ahsMk, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
    stUpd, stMk, asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asSessions,
    asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
    asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
    asRoCache, asRootRoCache, asAdvKeys,
    Comp.eval, Expr.eval, nat3Eq_eval, samplePrim_bytes32_eval, queryPrim_eval, evalPrimQ, evalPrimOp,
    Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero,
    hm, hx, authM5StateToVal, authHybridStateToVal, authStateToVal, hTake,
    List.any_map, Function.comp_def, Prod.map]
  have hPred : (fun x : (ℕ × ℕ × ℕ) × OpkEntry =>
      ((x.1.1, x.1.2.1, x.1.2.2) == (uv.val, jv.val, ov.val))) =
      (fun (k, _) => k == (uv.val, jv.val, ov.val)) := funext fun ⟨⟨_, _, _⟩, _⟩ => rfl
  rw [hPred]
  split
  · simp [authRespToVal, _root_.SignalPqxdh.LegacyCosted.authRenc,
      authM5StateToVal, authHybridStateToVal, authStateToVal]
  · simp [sampleScalar32, map_bind, authRespToVal,
      _root_.SignalPqxdh.LegacyCosted.authRenc, authM5StateToVal,
      authHybridStateToVal, authStateToVal, opkEntryToVal]

theorem m5RegisterB_eval (checkAuth : Bool) (S : Setup) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (sk : Var Γ₂ (B 32)) [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (m : AuthM5State S) (skv : Bytes)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal m) (hsk : Env.get env (h₂.wk sk) = skv) :
    (m5RegisterB checkAuth mst sk (Δ := Δ)).eval env =
      Prod.map authRespToVal authM5StateToVal <$>
        stepAuthM5OtherPrim checkAuth S (.registerKey skv) m := by
  unfold m5RegisterB stepAuthM5OtherPrim
  simp only [letV, eval_letC, m5Base, m5Hyb, ahsBase, v, Expr.eval, hm,
    authM5StateToVal, authHybridStateToVal]
  refine m5_checkAuth_gate_rsm5 checkAuth mst env m hm _ _ ?_
  simp only [bindV, asAdvKeys, aNone, aPk, m5SetBase, m5Upd, m5Hyb, m5Irc, m5Mkc,
    ahsUpd, ahsMk, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
    stUpd, stMk, asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
    asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
    asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
    asRoCache, asRootRoCache,
    Comp.eval, Expr.eval, natEq_eval, bytesLen_eval, queryPrim_eval,
    Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero,
    hm, hsk, authM5StateToVal, authHybridStateToVal, authStateToVal]
  simp only [evalPrimQ, evalPrimOp]
  cases hLen : (skv.length == 32)
  · simp [bne, hLen, authRespToVal, _root_.SignalPqxdh.LegacyCosted.authRenc,
      authM5StateToVal, authHybridStateToVal, authStateToVal]
  · simp [bne, hLen, map_bind, authRespToVal,
      _root_.SignalPqxdh.LegacyCosted.authRenc, authM5StateToVal,
      authHybridStateToVal, authStateToVal]

/-! ## Section 5: Send, Recv, Cache, Schedule, and Finalize Eval Lemmas -/

set_option maxHeartbeats 800000 in
theorem prepareAuthM5SendKC_eval (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (m : AuthM5State S) (idAeadVal : Bool)
    (uv : Fin S.N_id) (iv : ℕ) (sid : SessionId S)
    (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (hId : idealFreshAead.eval env = idAeadVal)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal m)
    (hx : Env.get env (h₂.wk x) = (uv.val, (iv, (preKeyBundleToVal bu, (m0, m1)))))
    (hSidVal : (if opk then (Sum.inl (uv.val, iv) : sessionIdTy.denote)
                else Sum.inr (Sum.inl (uv.val, iv))) = sessionIdToVal sid)
    (hLists : AuthM5ListsBounded K_on K_ro K_ro m) :
    (prepareAuthM5SendKC checkAuth S K_on K_ro opk idealFreshAead mst x).eval env =
      Option.map preparedM5SendToVal <$>
        prepareAuthM5SendPrim checkAuth idAeadVal S sid uv bu m0 m1 m := by
  have hTakeUsed : (m.hyb.base.usedSendSessions.map sessionIdToVal).take K_on =
      m.hyb.base.usedSendSessions.map sessionIdToVal :=
    List.take_of_length_le (by simpa using hLists.usedSendSessions_le)
  have hTakePrin : (m.hyb.base.principals.map (Prod.map id principalEntryToVal)).take K_on =
      m.hyb.base.principals.map (Prod.map id principalEntryToVal) :=
    List.take_of_length_le (by simpa using hLists.principals_le)
  unfold prepareAuthM5SendKC prepareAuthM5SendPrim
  simp only [letV, eval_letC, m5Base, m5Hyb, ahsBase, v, Expr.eval, Ext.step_wk, Ext.refl_wk,
    Env.get_succ, hId, hm, authM5StateToVal, authHybridStateToVal]
  refine m5_checkAuth_gate_opt preparedM5SendToVal checkAuth
    (@Env.cons _ _ .bool idAeadVal env) m _ _ ?_
  simp only [eval_letC, Env.get_succ,
    Expr.eval, hx]
  have hSidEval :
      (if opk = true then (.inl ((Expr.var (.succ (.succ (.succ (.succ .zero))))).pair
          (Expr.var (.succ (.succ (.succ .zero))))) : Expr pqxdhOps _ sessionIdTy)
       else .inr (.inl ((Expr.var (.succ (.succ (.succ (.succ .zero))))).pair
          (Expr.var (.succ (.succ (.succ .zero))))))).eval
        (@Env.cons _ _ (B authMaxMsgLen) m1
          (@Env.cons _ _ (B authMaxMsgLen) m0
            (@Env.cons _ _ preKeyBundleTy (preKeyBundleToVal bu)
              (@Env.cons _ _ .nat iv
                (@Env.cons _ _ .nat uv.val
                  (@Env.cons _ _ authStateTy (authStateToVal m.hyb.base)
                    (@Env.cons _ _ .bool idAeadVal env))))))) =
      sessionIdToVal sid := by
    cases opk <;> simpa [Expr.eval, Env.get] using hSidVal
  rw [hSidEval]
  simp only [Comp.eval, Expr.eval, natEq_eval, bytesLen_eval, Env.get_succ, Env.get_zero]
  cases hLen : (m0.length == m1.length)
  · simp [bne, hLen]
  · simp only [bne, hLen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [eAny, asUsedSendSessions, Expr.eval, Env.get_succ, Env.get_zero,
      authStateToVal, hTakeUsed]
    have hUsed' : ∀ {Γ' : List PT} (eTail : Env Γ'),
        (m.hyb.base.usedSendSessions.map sessionIdToVal).any
          (fun e => (sidEq (.var .zero) (.var (.succ .zero))).eval
            (@Env.cons _ _ sessionIdTy e
              (@Env.cons _ _ sessionIdTy (sessionIdToVal sid) eTail))) =
        m.hyb.base.usedSendSessions.contains sid := by
      intro Γ' eTail
      rw [List.any_map, ← list_any_beq_eq_contains]
      refine List.any_congr rfl fun s => ?_
      change (sidEq (.var .zero) (.var (.succ .zero))).eval _ = (sid == s)
      rw [sidEq_eval (S := S) (.var .zero) (.var (.succ .zero)) _ s sid rfl rfl]
      cases s <;> cases sid <;> simp [BEq.beq, eq_comm]
    rw [hUsed']
    cases m.hyb.base.usedSendSessions.contains sid
    · simp only [Bool.false_eq_true, ↓reduceIte, caseOptV, eFind, asPrincipals, Comp.eval,
        Expr.eval, natEq_eval, Env.get_succ, Env.get_zero, hTakePrin,
        List.find?_map, Function.comp_def, Prod.map, id_eq]
      cases m.hyb.base.principals.find? (fun (idx, _) => idx == uv.val) with
      | none => simp
      | some up =>
        rcases up with ⟨idx, uE⟩
        simp only [Option.map, eval_letC, bindV, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero,
          pkbIkB, preKeyBundleToVal, _root_.SignalPqxdh.LegacyCosted.bundleV]
        rw [findHonestC_eval S (.zero : Var (authStateTy :: .bool :: Δ) authStateTy) _ _
          m.hyb.base rfl hLists.principals_le]
        simp only [Expr.eval, Env.get_succ, Env.get_zero,
          map_bind, bind_map_left]
        refine bind_congr fun peer? => ?_
        have hFreshEq : ∀ {Γ' : List PT} (eTail : Env Γ'),
            (eCaseOpt (.var .zero) (.bool false) fun pP => (peCorrupted (Expr.var pP).snd).not).eval
              (@Env.cons _ _ (.opt (.prod .nat principalEntryTy))
                (Option.map (Prod.map id principalEntryToVal) peer?) eTail) =
            match peer? with | some (_, pE) => !pE.corrupted | none => false := by
          intro Γ' eTail
          cases peer? with
          | none => rfl
          | some pp => rcases pp with ⟨_, pE⟩; rfl
        simp only [Expr.eval, Env.get_succ, Env.get_zero, bytesBeq_eval]
        rw [hFreshEq]
        clear hFreshEq
        set isFreshPeer := match peer? with | some (_, pE) => !pE.corrupted | none => false
        by_cases hM01 : (!isFreshPeer && !(m0 == m1)) = true
        · simp only [hM01, ↓reduceIte]
          exact (map_pure _ none).symm.trans
            (congrArg (Option.map preparedM5SendToVal <$> ·)
              (ite_eq_left_of_eq_true _ _ (eq_true hM01)).symm)
        · have hM01f : (!isFreshPeer && !(m0 == m1)) = false := Bool.eq_false_iff.mpr hM01
          simp only [hM01f, Bool.false_eq_true, ↓reduceIte]
          refine Eq.trans ?_
            (congrArg (Option.map preparedM5SendToVal <$> ·)
              (ite_eq_right_of_eq_false _ _ (eq_false hM01)).symm)
          simp only [Expr.eval, Env.get_succ, Env.get_zero, asSecb]
          set msgPlain :=
            if isFreshPeer = true then
              if idAeadVal = true then m0 else if m.hyb.base.secb = true then m1 else m0
            else m0
          rw [koskBundleOkC_eval S K_on
            (.zero : Var (authStateTy :: .bool :: Δ) authStateTy)
            (.zero : Var (preKeyBundleTy :: .nat :: .nat :: authStateTy :: .bool :: Δ) preKeyBundleTy)
            _ m.hyb.base bu rfl rfl
            hLists.advKeys_le hLists.principals_le hLists.spkBundles_le hLists.opkEntries_le]
          rw [map_bind]
          refine bind_congr fun koskOk => ?_
          cases koskOk with
          | false => simp
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              samplePrim_bytes32_eval, sampleScalar32, sampleCoins32, map_bind]
            refine bind_congr fun ekASk => ?_
            refine bind_congr fun kemCoins => ?_
            refine bind_congr fun ephASk => ?_
            refine bind_congr fun spqrCoins => ?_
            rw [resolveSigPkC_eval S (.zero : Var (authStateTy :: .bool :: Δ) authStateTy) _ _
              m.hyb.base rfl hLists.principals_le]
            simp only [Expr.eval, Env.get_succ, Env.get_zero]
            refine bind_congr fun sigPkB => ?_
            simp only [queryPrim_eval, encEC_eval, encKEM_eval,
              pkbSpkB, pkbSpkSig, pkbPqspkB, pkbPqspkSig, Expr.eval, Env.get_succ, Env.get_zero]
            simp only [evalPrimQ, evalPrimOp]
            refine bind_congr fun vSpk => ?_
            refine bind_congr fun vPq => ?_
            cases hSig : (vSpk && vPq)
            · simp
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, map_bind]
              refine bind_congr fun enc? => ?_
              cases enc? with
              | none => simp
              | some ssCt =>
                rcases ssCt with ⟨ss, kemCt⟩
                simp only [map_bind]
                refine bind_congr fun ekAPk => ?_
                rw [checkBundleProvenanceExactC_eval S K_on
                  (.zero : Var (authStateTy :: .bool :: Δ) authStateTy)
                  (.zero : Var (preKeyBundleTy :: .nat :: .nat :: authStateTy :: .bool :: Δ) preKeyBundleTy)
                  _ m.hyb.base bu rfl rfl
                  hLists.spkBundles_le hLists.principals_le hLists.opkEntries_le]
                refine bind_congr fun prov => ?_
                rcases prov with ⟨spkHon, opkHon, pqspkHon⟩
                rw [checkBundleSpkHonIdealC_eval S
                  (.zero : Var (authStateTy :: .bool :: Δ) authStateTy)
                  (.zero : Var (preKeyBundleTy :: .nat :: .nat :: authStateTy :: .bool :: Δ) preKeyBundleTy)
                  _ m.hyb.base bu rfl rfl
                  hLists.principals_le hLists.spkBundles_le]
                refine bind_congr fun spkHonIdeal => ?_
                have hIsSomePeer :
                    (Option.map (Prod.map id principalEntryToVal) peer?).isSome =
                    peer?.isSome := by cases peer? <;> rfl
                simp only [boolOr_eval, isSomeE_eval, hIsSomePeer,
                  peSecIKA0, pkbOpkB?, Expr.eval, Env.get_succ, Env.get_zero]
                set isIdealSend := isFreshPeer || (peer?.isSome && spkHonIdeal && pqspkHon)
                refine bind_congr fun dh1 => ?_
                refine bind_congr fun dh2 => ?_
                refine bind_congr fun dh3 => ?_
                refine (congrArg (· >>= _) (show _ = evalSendDh4Prim ekASk bu.opkB? by
                  unfold evalSendDh4Prim
                  cases bu.opkB? with
                  | none => rfl
                  | some op =>
                    rcases op with ⟨oid, opk⟩
                    simp [map_eq_bind_pure_comp])).trans (bind_congr fun dh4? => ?_)
                simp only [buildSecretsE_eval, Expr.eval, Env.get_succ, Env.get_zero]
                set secrets := buildSecrets dh1 dh2 dh3 dh4? ss
                refine (congrArg (· >>= _) (show _ =
                    Prod.map drKeyToVal (List.map (Prod.map id drKeyToVal)) <$>
                      sampleSendDrKeyPrim isIdealSend m.hyb.base.roCache secrets by
                  unfold sampleSendDrKeyPrim
                  cases isIdealSend with
                  | true =>
                    simp only [Expr.eval, Env.get_succ, Env.get_zero, ↓reduceIte,
                      samplePrim_drKey96_eval, asRoCache,
                      map_bind, map_pure, bind_map_left, Prod.map, id_eq]
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    exact hkdfRoC_eval S K_ro (.zero : Var (authStateTy :: .bool :: Δ) authStateTy)
                      (.var .zero) _ m.hyb.base rfl hLists.roCache_le)).trans ?_
                rw [bind_map_left]
                refine bind_congr fun drPair => ?_
                refine bind_congr fun ephAPk => ?_
                refine bind_congr fun dhR => ?_
                refine (congrArg (· >>= _) (show _ =
                    sampleSendRkPrim isIdealSend m.hyb.base.rootRoCache drPair.1.rootKey dhR by
                  unfold sampleSendRkPrim
                  cases isIdealSend with
                  | true =>
                    simp only [Expr.eval, Env.get_succ, Env.get_zero, ↓reduceIte, asRootRoCache]
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [rootRoC_eval S K_ro (.zero : Var (authStateTy :: .bool :: Δ) authStateTy)
                      _ _ _ m.hyb.base rfl hLists.rootRoCache_le]
                    simp only [Expr.eval, Env.get_succ, Env.get_zero, Prod.map, drKeyToVal,
                      _root_.SignalPqxdh.LegacyCosted.drKeyV])).trans
                  (bind_congr fun rkPair => ?_)
                simp only [map_pure, Option.map,
                  preparedM5SendToVal, Prod.map, id_eq,
                  principalEntryToVal, preKeyBundleToVal, _root_.SignalPqxdh.LegacyCosted.bundleV,
                  drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV]
                rfl
    · simp

theorem finishNonIdealSendKC_eval {S : Setup} {Γ₁ Γ₂ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (pv : PreparedAuthM5Send S) (mv : AuthM5State S)
    (hp : Env.get env (h₁.wk p) = preparedM5SendToVal pv)
    (hm : Env.get env (h₂.wk mst) = authM5StateToVal mv)
    (hNonIdeal : pv.isIdealSend = false) :
    (finishNonIdealSendKC p mst (Δ := Δ)).eval env =
      Prod.map authRespToVal authM5StateToVal <$> finishNonIdealSendPrim pv mv := by
  unfold finishNonIdealSendKC finishNonIdealSendPrim
  simp only [bindV, letV, caseOptV, Comp.eval, queryPrim_eval,
    pmsCk1_0, pmsRkCk, pmsDrKey, pmsSpqrCoins, pmsKeys7, pmsUEntry, pmsBundle, pmsEphAPk,
    pmsMsgPlain, peIkAPk, pkbIkB, v, Expr.eval, Ext.step_wk, Ext.refl_wk,
    Env.get_succ, Env.get_zero, hp, preparedM5SendToVal, drKeyToVal,
    _root_.SignalPqxdh.LegacyCosted.drKeyV, map_bind]
  simp only [evalPrimQ, evalPrimOp]
  refine congrArg (_ >>= ·) (funext fun mkSeed => ?_)
  refine congrArg (_ >>= ·) (funext fun ck1_1 => ?_)
  refine congrArg (_ >>= ·) (funext fun sp? => ?_)
  cases sp? with
  | none =>
    simp only [Expr.eval, map_pure, aNone, authRespToVal,
      _root_.SignalPqxdh.LegacyCosted.authRenc, Prod.map]
    rw [m5PersistPreparedSendE_eval (.var (.succ (.succ (.succ (h₂.wk mst)))))
      (.var (.succ (.succ (.succ (h₁.wk p))))) _ mv pv
      (by simp [Expr.eval, Env.get_succ, hm]) (by simp [Expr.eval, Env.get_succ, hp])]
  | some sp =>
    rcases sp with ⟨pqrStA, spqrSalt?, pqMsg⟩
    simp only [eval_letC, firstMsgADE_eval, Comp.eval, queryPrim_eval,
      Expr.eval, Env.get_succ, Env.get_zero, hp, preparedM5SendToVal, principalEntryToVal,
      preKeyBundleToVal, _root_.SignalPqxdh.LegacyCosted.bundleV, map_bind]
    simp only [evalPrimQ, evalPrimOp, bind_map_left, valToMsgKeys_msgKeysToVal]
    refine congrArg (_ >>= ·) (funext fun mk => ?_)
    refine congrArg (_ >>= ·) (funext fun aeadCt => ?_)
    simp only [map_pure]
    congr 1
    rw [← hNonIdeal]
    exact finishAuthM5SendNoPE_eval
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (h₁.wk p)))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
      (.fst (.snd (.var (.succ (.succ (.succ .zero))))))
      (.snd (.snd (.var (.succ (.succ (.succ .zero))))))
      (.var (.succ .zero)) (.var (.succ (.succ .zero))) (.var .zero)
      (pmsMsgPlain (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (h₁.wk p))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (h₂.wk mst)))))))))
      _ pv mkSeed ck1_1 spqrSalt? pqMsg mk
      (firstMsgAD pv.uEntry.ikAPk pv.bundle.ikB pv.ephAPk pqMsg) aeadCt pv.msgPlain mv
      (by simp [Expr.eval, Env.get_succ, hp]) rfl rfl rfl rfl rfl rfl rfl
      (by simp [Expr.eval, Env.get_succ, hp, preparedM5SendToVal])
      (by simp [Expr.eval, Env.get_succ, hm])

theorem finishUnifSendKC_eval {S : Setup} {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (nonB2 : Var Γ₃ (.list (B 32)))
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (env : Env Δ) (pv : PreparedAuthM5Send S) (mv : AuthM5State S) (nb : List Bytes)
    (hp : Env.get env (h₁.wk p) = preparedM5SendToVal pv)
    (hm : Env.get env (h₂.wk mst) = authM5StateToVal mv)
    (hnb : Env.get env (h₃.wk nonB2) = nb) :
    (finishUnifSendKC p mst nonB2 (Δ := Δ)).eval env =
      (fun r => ((authRespToVal r.1, authM5StateToVal r.2.1), r.2.2)) <$>
        finishUnifSendPrim pv mv nb := by
  unfold finishUnifSendKC finishUnifSendPrim
  simp only [letV, bindV, caseOptV, eval_letC, firstMsgADE_eval, Comp.eval, Expr.eval,
    pmsIsIdeal, pmsFlags, pmsDrKey, pmsCk1_0, pmsRkCk, pmsKeys7, pmsSpqrCoins,
    pmsUEntry, pmsBundle, pmsEphAPk, pmsMsgPlain, peIkAPk, pkbIkB, v,
    Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero, hp, hnb,
    preparedM5SendToVal, drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV,
    principalEntryToVal, preKeyBundleToVal, _root_.SignalPqxdh.LegacyCosted.bundleV,
    samplePrim_bytes32_eval, samplePrim_msgKeys80_eval, queryPrim_eval, map_bind, bind_map_left]
  simp only [evalPrimQ, evalPrimOp, bind_map_left, valToMsgKeys_msgKeysToVal]
  set nonB2' := if pv.isIdealSend = true then nb else pv.drKey.rootKey :: nb
  refine congrArg (_ >>= ·) (funext fun ckP => ?_)
  refine congrArg (_ >>= ·) (funext fun sp? => ?_)
  cases sp? with
  | none =>
    simp only [Expr.eval, map_pure, aNone, authRespToVal,
      _root_.SignalPqxdh.LegacyCosted.authRenc]
    rw [m5PersistPreparedSendE_eval (.var (.succ (.succ (.succ (h₂.wk mst)))))
      (.var (.succ (.succ (.succ (h₁.wk p))))) _ mv pv
      (by simp [Expr.eval, Env.get_succ, hm]) (by simp [Expr.eval, Env.get_succ, hp])]
  | some sp =>
    rcases sp with ⟨pqrStA, spqrSalt?, pqMsg⟩
    cases hId : pv.isIdealSend with
    | true =>
      simp only [↓reduceIte, map_bind]
      refine congrArg (_ >>= ·) (funext fun mk => ?_)
      refine congrArg (_ >>= ·) (funext fun ct0 => ?_)
      refine congrArg (_ >>= ·) (funext fun t => ?_)
      have hCt : ∀ {Γ' : List PT} (eTail : Env Γ'),
          (catB 8184 8
            (Expr.op (O := pqxdhOps) (Sum.inl (.take 8184))
              (.pair (.sub (bytesLen 8184 (.var (.succ .zero))) (.nat 8)) (.var (.succ .zero))))
            (takeKB 32 8 (.var .zero))).eval
              (@Env.cons _ _ (B 32) t (@Env.cons _ _ (B 8184) ct0 eTail)) =
          etmBody ct0 ++ t.take 8 := by
        intro Γ' eTail
        simp [catB, takeKB, bytesLen, etmBody, Expr.eval, pqxdhOps,
          _root_.ReductionDsl.Ops.sum, _root_.SignalPqxdh.LegacyCosted.pqBytesOps]
      simp only [hCt, map_pure]
      congr 1
      refine Prod.ext ?_ rfl
      rw [← hId]
      exact finishAuthM5SendNoPE_eval
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (h₁.wk p)))))))))))
        (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
        (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
        (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
        (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
        (.var (.succ (.succ (.succ .zero)))) (.var (.succ (.succ (.succ (.succ .zero))))) (.var .zero)
        (pmsMsgPlain (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (h₁.wk p))))))))))))
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (h₂.wk mst)))))))))))
        _ pv ckP.1 ckP.2 spqrSalt? pqMsg mk
        (firstMsgAD pv.uEntry.ikAPk pv.bundle.ikB pv.ephAPk pqMsg) (etmBody ct0 ++ t.take 8) pv.msgPlain mv
        hp rfl rfl rfl rfl rfl rfl rfl
        (by change (env.get (h₁.wk p)).2.2.2.2.2.2.2.2.2.1 = pv.msgPlain; rw [hp]; rfl) hm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, map_bind]
      refine congrArg (_ >>= ·) (funext fun mk => congrArg (_ >>= ·) (funext fun aeadCt => ?_))
      simp only [map_pure]; congr 1; refine Prod.ext ?_ rfl; rw [← hId]
      exact finishAuthM5SendNoPE_eval
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (h₁.wk p)))))))))
        (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
        (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
        (.fst (.snd (.var (.succ (.succ (.succ .zero))))))
        (.snd (.snd (.var (.succ (.succ (.succ .zero))))))
        (.var (.succ .zero)) (.var (.succ (.succ .zero))) (.var .zero)
        (pmsMsgPlain (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (h₁.wk p))))))))))
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (h₂.wk mst)))))))))
        _ pv ckP.1 ckP.2 spqrSalt? pqMsg mk
        (firstMsgAD pv.uEntry.ikAPk pv.bundle.ikB pv.ephAPk pqMsg) aeadCt pv.msgPlain mv
        hp rfl rfl rfl rfl rfl rfl rfl
        (by change (env.get (h₁.wk p)).2.2.2.2.2.2.2.2.2.1 = pv.msgPlain; rw [hp]; rfl) hm

theorem prepareAuthM5RecvKC_eval_opk (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    {Γ₁ Γ₂ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (m : AuthM5State S)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal m)
    (hx : Env.get env (h₂.wk x) = (k.val, (j.val, (o.val, preKeyMsgToVal msg))))
    {nRo nRoot : ℕ} (hLists : AuthM5ListsBounded K_on nRo nRoot m) :
    (prepareAuthM5RecvKC checkAuth S K_on true mst x (Δ := Δ)).eval env =
      Option.map preparedM5RecvToVal <$>
        prepareAuthM5RecvOPKPrim checkAuth S k j o msg m := by
  have hTakeU : (m.hyb.base.usedRecvOPK.map (fun (a, b, c) => (a, (b, c)))).take K_on =
      m.hyb.base.usedRecvOPK.map (fun (a, b, c) => (a, (b, c))) :=
    List.take_of_length_le (by simpa using hLists.usedRecvOPK_le)
  have hTakeP : (m.hyb.base.principals.map (Prod.map id principalEntryToVal)).take K_on =
      m.hyb.base.principals.map (Prod.map id principalEntryToVal) :=
    List.take_of_length_le (by simpa using hLists.principals_le)
  have hTakeS : (m.hyb.base.spkBundles.map (Prod.map id spkBundleEntryToVal)).take K_on =
      m.hyb.base.spkBundles.map (Prod.map id spkBundleEntryToVal) :=
    List.take_of_length_le (by simpa using hLists.spkBundles_le)
  have hTakeO : (m.hyb.base.opkEntries.map (Prod.map (fun x => (x.1, x.2.1, x.2.2)) opkEntryToVal)).take K_on =
      m.hyb.base.opkEntries.map (Prod.map (fun x => (x.1, x.2.1, x.2.2)) opkEntryToVal) :=
    List.take_of_length_le (by simpa using hLists.opkEntries_le)
  unfold prepareAuthM5RecvKC prepareAuthM5RecvOPKPrim
  simp only [letV, eval_letC, m5Hyb, ahsBase, v, Expr.eval, Ext.step_wk, Ext.refl_wk,
    Env.get_zero, hm, authM5StateToVal, authHybridStateToVal]
  refine m5_checkAuth_gate_opt preparedM5RecvToVal checkAuth
    (@Env.cons _ _ authHybridStateTy (authHybridStateToVal m.hyb) env) m _ _ ?_
  simp only [eval_letC, pkmHdr, hdrSpkId, hdrPqspkId, hdrOpkId?, hdrIkAPk, hdrEkAPk,
    pkmEphAPk, Env.get_succ, Env.get_zero, Comp.eval, Expr.eval,
    ↓reduceIte, u32Beq_eval, u32OfNat_eval, optU32Eq_eval, natEq_eval, bytesLen_eval,
    hx, preKeyMsgToVal, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV,
    _root_.SignalPqxdh.LegacyCosted.hdrV]
  cases hHdr : (msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
      msg.hdr.opkId? == some (UInt32.ofNat o.val) &&
      msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, eAny, asUsedRecvOPK,
      Expr.eval, Env.get_succ, Env.get_zero, authStateToVal, hTakeU, List.any_map,
      Function.comp_def, nat3Eq_eval]
    have hPredU : (fun x : ℕ × ℕ × ℕ => ((x.1, x.2.1, x.2.2) == (k.val, j.val, o.val))) =
        (fun x => (k.val, j.val, o.val) == x) := by
      funext ⟨a, b, c⟩
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact eq_comm
    rw [hPredU, list_any_beq_eq_contains]
    cases m.hyb.base.usedRecvOPK.contains (k.val, j.val, o.val)
    · simp only [Bool.false_eq_true, ↓reduceIte, bindV, Comp.eval]
      rw [koskSenderOkC_eval S K_on (.zero : Var (authStateTy :: authHybridStateTy :: Δ) authStateTy)
        _ _ m.hyb.base rfl hLists.advKeys_le hLists.principals_le]
      simp only [Expr.eval, Env.get_succ, Env.get_zero,
        map_bind]
      refine bind_congr fun koskOk => ?_
      cases koskOk with
      | false => simp
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, caseOptV, eFind,
          asPrincipals, asSpkBundles, asOpkEntries, Comp.eval, Expr.eval,
          natEq_eval, nat2Eq_eval, Env.get_succ, Env.get_zero,
          hTakeP, hTakeS, List.find?_map, Function.comp_def,
          Prod.map, id_eq, hx]
        cases m.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
        | none => simp
        | some kp =>
          rcases kp with ⟨_, kEntry⟩
          cases m.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
          | none => simp
          | some bp =>
            rcases bp with ⟨_, bEntry⟩
            have hKybMap : List.map (fun x : ℕ × SignalPqxdh.KeyId × SignalPqxdh.KeyId × Bytes =>
                (x.1, x.2.1, x.2.2.1, x.2.2.2)) m.hyb.base.seenKyberBaseKeys =
                m.hyb.base.seenKyberBaseKeys := List.map_id' _
            dsimp only [Option.map]
            rw [eval_letC, eval_letC, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
              Comp.eval, Comp.eval]
            rw [kyberCheckE_eval K_on _ _ _
              (by simpa [asUsedKyberTriples, Expr.eval, Env.get, authStateToVal] using hLists.usedKyberTriples_le)]
            simp only [asUsedKyberTriples, Expr.eval, Env.get_succ, Env.get_zero,
              Prod.map, id_eq, hKybMap, hx,
              _root_.SignalPqxdh.LegacyCosted.hdrV, preKeyMsgToVal,
              _root_.SignalPqxdh.LegacyCosted.preKeyMsgV, pure_bind]
            simp only [Comp.eval, Expr.eval, Env.get_succ, Env.get_zero,
              nat3Eq_eval, hTakeO, List.find?_map,
              Function.comp_def, Prod.map]
            cases m.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
            | none => simp
            | some op =>
              rcases op with ⟨_, oEntry⟩
              simp only [Option.map, eval_letC, oeConsumed, Comp.eval, Expr.eval,
                Env.get_succ, Env.get_zero, Prod.map, opkEntryToVal]
              by_cases hCons : oEntry.consumed = true
              · simp [hCons]
              · simp only [hCons, Bool.false_eq_true, ↓reduceIte, queryPrim_eval,
                  Expr.eval, Env.get_succ, Env.get_zero, boolOr_eval, hx,
                  sbPqspkSk, hdrKemCt, spkBundleEntryToVal,
                  _root_.SignalPqxdh.LegacyCosted.hdrV, preKeyMsgToVal,
                  _root_.SignalPqxdh.LegacyCosted.preKeyMsgV, map_bind]
                simp only [evalPrimQ, evalPrimOp]
                refine bind_congr fun canon => ?_
                refine bind_congr fun canonEph => ?_
                set kc := checkAndMarkKyberBaseKeySeen m.hyb.base.seenKyberBaseKeys k.val
                  msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
                by_cases hCheck : (!kc.1 || !canon || !canonEph) = true
                · simp [hCheck]
                · simp only [hCheck, Bool.false_eq_true, ↓reduceIte,
                    map_bind]
                  refine bind_congr fun ss? => ?_
                  cases ss? with
                  | none => simp
                  | some ss =>
                    simp only [ahsInitKemRecs, ahsRecvKemRecs,
                      ahsIdealSessions, sbPqspkPk, sbSpkSk, peSecIKA0, oeOpkSk,
                      Expr.eval, Env.get_succ, Env.get_zero,
                      authHybridStateToVal, principalEntryToVal,
                      map_bind]
                    refine bind_congr fun dh1 => ?_
                    refine bind_congr fun dh2 => ?_
                    refine bind_congr fun dh3 => ?_
                    refine bind_congr fun dh4 => ?_
                    simp only [buildSecretsE_eval,
                      Expr.eval, Env.get_succ, Env.get_zero
                      ]
                    refine bind_congr fun dhR => ?_
                    rw [findHonestC_eval S (.zero : Var (authStateTy :: authHybridStateTy :: Δ) authStateTy)
                      _ _ m.hyb.base (by simp [authStateToVal]) hLists.principals_le]
                    simp only [Expr.eval, Env.get_succ, Env.get_zero,
                      bind_map_left]
                    refine bind_congr fun sender? => ?_
                    have hUncorr : ∀ {Γ' : List PT} (eTail : Env Γ'),
                        (eCaseOpt (.var .zero) (.bool false) fun sP => (peCorrupted (Expr.var sP).snd).not).eval
                          (@Env.cons _ _ (.opt (.prod .nat principalEntryTy))
                            (Option.map (Prod.map id principalEntryToVal) sender?) eTail) =
                        match sender? with | some (_, sE) => !sE.corrupted | none => false := by
                      intro Γ' eTail
                      cases sender? with
                      | none => rfl
                      | some sp => rcases sp with ⟨_, sE⟩; rfl
                    simp only [peIkAPk, sbSpkPk, oeOpkPk,
                      findMV, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero
                      ]
                    rw [hUncorr, findML_eq_findMPrim, take_min_map_of_le _ _ hLists.idealSessions_le,
                      ← List.map_take, findMPrim_map]
                    simp only [bind_map_left]
                    refine (congrArg (· >>= _) (show _ = _root_.SignalPqxdh.Security.findMPrim
                        (matchIdealAuthHandshakePrim kEntry.ikAPk bEntry.spkPk (some oEntry.opkPk)
                          bEntry.pqspkPk msg.hdr) (m.hyb.idealSessions.take S.N_dh) by
                      refine congrArg (fun p => _root_.SignalPqxdh.Security.findMPrim p (m.hyb.idealSessions.take S.N_dh)) (funext fun s => ?_)
                      exact matchIdealAuthHandshakeC_eval S _ _ _ _ _ .zero _
                        kEntry.ikAPk bEntry.spkPk (some oEntry.opkPk) bEntry.pqspkPk msg.hdr s
                        rfl rfl rfl rfl rfl rfl)).trans (bind_congr fun matched? => ?_)
                    cases matched? with
                    | none =>
                      have hKcMap : List.map (fun x : ℕ × SignalPqxdh.KeyId × SignalPqxdh.KeyId × Bytes =>
                          (x.1, x.2.1, x.2.2.1, x.2.2.2)) kc.2 = kc.2 := List.map_id' _
                      simp only [Option.map, pure_bind, firstMsgADE_eval,
                        Expr.eval, Env.get_succ, Env.get_zero,
                        pkmPqRatchetMsg, map_pure,
                        preparedM5RecvToVal, m5RecvTagToVal, authHybridStateToVal,
                        principalEntryToVal, spkBundleEntryToVal, opkEntryToVal,
                        preKeyMsgToVal, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV,
                        _root_.SignalPqxdh.LegacyCosted.hdrV,
                        List.map_cons, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvKemRecordToVal,
                        hKcMap, Bool.eq_false_iff.mpr hCons]
                      rfl
                    | some s =>
                      have hKcMap : List.map (fun x : ℕ × SignalPqxdh.KeyId × SignalPqxdh.KeyId × Bytes =>
                          (x.1, x.2.1, x.2.2.1, x.2.2.2)) kc.2 = kc.2 := List.map_id' _
                      simp only [Option.map, iasEphAPk, Expr.eval, Env.get_succ, Env.get_zero,
                        bytesBeq_eval, idealAuthSessionToVal, bind_assoc, pure_bind, map_bind]
                      refine bind_congr fun p1 => ?_
                      refine bind_congr fun p2 => ?_
                      simp only [Option.map, firstMsgADE_eval, Expr.eval,
                        Env.get_succ, Env.get_zero, pkmPqRatchetMsg, map_pure,
                        preparedM5RecvToVal, m5RecvTagToVal, authHybridStateToVal,
                        principalEntryToVal, spkBundleEntryToVal, opkEntryToVal,
                        idealAuthSessionToVal, preKeyMsgToVal, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV,
                        _root_.SignalPqxdh.LegacyCosted.hdrV,
                        List.map_cons, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvKemRecordToVal,
                        hKcMap, Bool.eq_false_iff.mpr hCons]
                      rfl
    · simp

theorem prepareAuthM5RecvKC_eval_noOpk (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    {Γ₁ Γ₂ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (m : AuthM5State S)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal m)
    (hx : Env.get env (h₂.wk x) = (k.val, (j.val, (l.val, preKeyMsgToVal msg))))
    {nRo nRoot : ℕ} (hLists : AuthM5ListsBounded K_on nRo nRoot m) :
    (prepareAuthM5RecvKC checkAuth S K_on false mst x (Δ := Δ)).eval env =
      Option.map preparedM5RecvToVal <$>
        prepareAuthM5RecvNoOPKPrim checkAuth S k j l msg m := by
  have hTakeU : (m.hyb.base.usedRecvNoOPK.map (fun (a, b, c) => (a, (b, c)))).take K_on =
      m.hyb.base.usedRecvNoOPK.map (fun (a, b, c) => (a, (b, c))) :=
    List.take_of_length_le (by simpa using hLists.usedRecvNoOPK_le)
  have hTakeP : (m.hyb.base.principals.map (Prod.map id principalEntryToVal)).take K_on =
      m.hyb.base.principals.map (Prod.map id principalEntryToVal) :=
    List.take_of_length_le (by simpa using hLists.principals_le)
  have hTakeS : (m.hyb.base.spkBundles.map (Prod.map id spkBundleEntryToVal)).take K_on =
      m.hyb.base.spkBundles.map (Prod.map id spkBundleEntryToVal) :=
    List.take_of_length_le (by simpa using hLists.spkBundles_le)
  unfold prepareAuthM5RecvKC prepareAuthM5RecvNoOPKPrim
  simp only [letV, eval_letC, m5Hyb, ahsBase, v, Expr.eval, Ext.step_wk, Ext.refl_wk,
    Env.get_zero, hm, authM5StateToVal, authHybridStateToVal,
    Bool.false_eq_true, ↓reduceIte]
  refine m5_checkAuth_gate_opt preparedM5RecvToVal checkAuth
    (@Env.cons _ _ authHybridStateTy (authHybridStateToVal m.hyb) env) m _ _ ?_
  simp only [eval_letC, pkmHdr, hdrSpkId, hdrPqspkId, hdrOpkId?, hdrIkAPk, hdrEkAPk,
    pkmEphAPk, Env.get_succ, Env.get_zero, Comp.eval, Expr.eval,
    u32Beq_eval, u32OfNat_eval, optU32Eq_eval, natEq_eval, bytesLen_eval,
    hx, preKeyMsgToVal, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV,
    _root_.SignalPqxdh.LegacyCosted.hdrV]
  cases hHdr : (msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
      msg.hdr.opkId? == none &&
      msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, eAny, asUsedRecvNoOPK,
      Expr.eval, Env.get_succ, Env.get_zero, authStateToVal, hTakeU, List.any_map,
      Function.comp_def, nat3Eq_eval]
    have hPredU : (fun x : ℕ × ℕ × ℕ => ((x.1, x.2.1, x.2.2) == (k.val, j.val, l.val))) =
        (fun x => (k.val, j.val, l.val) == x) := by
      funext ⟨a, b, c⟩
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact eq_comm
    rw [hPredU, list_any_beq_eq_contains]
    cases m.hyb.base.usedRecvNoOPK.contains (k.val, j.val, l.val)
    · simp only [Bool.false_eq_true, ↓reduceIte, bindV, Comp.eval]
      rw [koskSenderOkC_eval S K_on (.zero : Var (authStateTy :: authHybridStateTy :: Δ) authStateTy)
        _ _ m.hyb.base rfl hLists.advKeys_le hLists.principals_le]
      simp only [Expr.eval, Env.get_succ, Env.get_zero,
        map_bind]
      refine bind_congr fun koskOk => ?_
      cases koskOk with
      | false => simp
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, caseOptV, eFind,
          asPrincipals, asSpkBundles, Comp.eval, Expr.eval, natEq_eval, nat2Eq_eval,
          Env.get_succ, Env.get_zero, hTakeP, hTakeS, List.find?_map,
          Function.comp_def, Prod.map, id_eq, hx]
        cases m.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
        | none => simp
        | some kp =>
          rcases kp with ⟨_, kEntry⟩
          cases m.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
          | none => simp
          | some bp =>
            rcases bp with ⟨_, bEntry⟩
            have hKybMap : List.map (fun x : ℕ × SignalPqxdh.KeyId × SignalPqxdh.KeyId × Bytes =>
                (x.1, x.2.1, x.2.2.1, x.2.2.2)) m.hyb.base.seenKyberBaseKeys =
                m.hyb.base.seenKyberBaseKeys := List.map_id' _
            dsimp only [Option.map]
            rw [eval_letC, eval_letC, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
              Comp.eval, Comp.eval]
            rw [kyberCheckE_eval K_on _ _ _
              (by simpa [asUsedKyberTriples, Expr.eval, Env.get, authStateToVal] using hLists.usedKyberTriples_le)]
            simp only [asUsedKyberTriples, Comp.eval, queryPrim_eval, Expr.eval,
              Env.get_succ, Env.get_zero, Prod.map, id_eq, hKybMap,
              boolOr_eval, hx,
              _root_.SignalPqxdh.LegacyCosted.hdrV, preKeyMsgToVal,
              _root_.SignalPqxdh.LegacyCosted.preKeyMsgV, pure_bind, map_bind]
            simp only [evalPrimQ, evalPrimOp]
            refine bind_congr fun canon => ?_
            refine bind_congr fun canonEph => ?_
            set kc := checkAndMarkKyberBaseKeySeen m.hyb.base.seenKyberBaseKeys k.val
              msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
            cases hCheck : (!kc.1 || !canon || !canonEph)
            · simp only [Bool.false_eq_true, ↓reduceIte,
                sbPqspkSk, hdrKemCt, Expr.eval,
                Env.get_succ, Env.get_zero, spkBundleEntryToVal,
                map_bind]
              refine bind_congr fun ss? => ?_
              cases ss? with
              | none => simp
              | some ss =>
                simp only [eval_letC, ahsUpd, ahsMk, ahsInitKemRecs, ahsRecvKemRecs,
                  ahsIdealSessions, rkrMk, sbPqspkPk, sbSpkSk, peSecIKA0,
                  Comp.eval, queryPrim_eval, Expr.eval, Env.get_succ, Env.get_zero,
                  authHybridStateToVal, principalEntryToVal,
                  _root_.SignalPqxdh.LegacyCosted.hdrV,
                  preKeyMsgToVal, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV, hx, map_bind]
                simp only [evalPrimQ, evalPrimOp]
                refine bind_congr fun dh1 => ?_
                refine bind_congr fun dh2 => ?_
                refine bind_congr fun dh3 => ?_
                simp only [buildSecretsE_eval,
                  Expr.eval, Env.get_succ, Env.get_zero
                  ]
                refine bind_congr fun dhR => ?_
                rw [findHonestC_eval S (.zero : Var (authStateTy :: authHybridStateTy :: Δ) authStateTy)
                  _ _ m.hyb.base (by simp [authStateToVal]) hLists.principals_le]
                simp only [Expr.eval, Env.get_succ, Env.get_zero,
                  bind_map_left]
                refine bind_congr fun sender? => ?_
                have hUncorr : ∀ {Γ' : List PT} (eTail : Env Γ'),
                    (eCaseOpt (.var .zero) (.bool false) fun sP => (peCorrupted (Expr.var sP).snd).not).eval
                      (@Env.cons _ _ (.opt (.prod .nat principalEntryTy))
                        (Option.map (Prod.map id principalEntryToVal) sender?) eTail) =
                    match sender? with | some (_, sE) => !sE.corrupted | none => false := by
                  intro Γ' eTail
                  cases sender? with
                  | none => rfl
                  | some sp => rcases sp with ⟨_, sE⟩; rfl
                simp only [peIkAPk, sbSpkPk,
                  findMV, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero
                  ]
                rw [hUncorr, findML_eq_findMPrim, take_min_map_of_le _ _ hLists.idealSessions_le,
                  ← List.map_take, findMPrim_map]
                simp only [bind_map_left]
                refine (congrArg (· >>= _) (show _ = _root_.SignalPqxdh.Security.findMPrim
                    (matchIdealAuthHandshakePrim kEntry.ikAPk bEntry.spkPk none
                      bEntry.pqspkPk msg.hdr) (m.hyb.idealSessions.take S.N_dh) by
                  refine congrArg (fun p => _root_.SignalPqxdh.Security.findMPrim p (m.hyb.idealSessions.take S.N_dh)) (funext fun s => ?_)
                  exact matchIdealAuthHandshakeC_eval S _ _ _ _ _ .zero _
                    kEntry.ikAPk bEntry.spkPk none bEntry.pqspkPk msg.hdr s
                    rfl rfl rfl rfl rfl rfl)).trans (bind_congr fun matched? => ?_)
                cases matched? with
                | none =>
                  have hKcMap : List.map (fun x : ℕ × SignalPqxdh.KeyId × SignalPqxdh.KeyId × Bytes =>
                      (x.1, x.2.1, x.2.2.1, x.2.2.2)) kc.2 = kc.2 := List.map_id' _
                  simp only [Option.map, pure_bind, firstMsgADE_eval,
                    Expr.eval, Env.get_succ, Env.get_zero,
                    pkmPqRatchetMsg, map_pure,
                    preparedM5RecvToVal, m5RecvTagToVal, authHybridStateToVal,
                    principalEntryToVal, spkBundleEntryToVal,
                    preKeyMsgToVal, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV,
                    _root_.SignalPqxdh.LegacyCosted.hdrV,
                    List.map_cons, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvKemRecordToVal,
                    hKcMap]
                  rfl
                | some s =>
                  have hKcMap : List.map (fun x : ℕ × SignalPqxdh.KeyId × SignalPqxdh.KeyId × Bytes =>
                      (x.1, x.2.1, x.2.2.1, x.2.2.2)) kc.2 = kc.2 := List.map_id' _
                  simp only [Option.map, iasEphAPk, Expr.eval, Env.get_succ, Env.get_zero,
                    bytesBeq_eval, idealAuthSessionToVal, bind_assoc, pure_bind, map_bind]
                  refine bind_congr fun p1 => ?_
                  refine bind_congr fun p2 => ?_
                  simp only [Option.map, firstMsgADE_eval, Expr.eval,
                    Env.get_succ, Env.get_zero, pkmPqRatchetMsg, map_pure,
                    preparedM5RecvToVal, m5RecvTagToVal, authHybridStateToVal,
                    principalEntryToVal, spkBundleEntryToVal,
                    idealAuthSessionToVal, preKeyMsgToVal, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV,
                    _root_.SignalPqxdh.LegacyCosted.hdrV,
                    List.map_cons, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvKemRecordToVal,
                    hKcMap]
                  rfl
            · simp
    · simp

theorem finishAuthM5RecvKC_eval (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    {Γ₁ Δ : List PT} (tag : Var Γ₁ recvFinishTagTy)
    (schedRes : Expr pqxdhOps Δ m5RecvSchedResTy) [h₁ : Ext Γ₁ Δ]
    (env : Env Δ) (tv : AuthM5RecvTag S) (sv : AuthM5RecvScheduleRes S)
    (htag : Env.get env (h₁.wk tag) = m5RecvTagToVal tv)
    (hsched : schedRes.eval env = m5RecvSchedResToVal sv)
    (hPrin : tv.hstDec.base.principals.length ≤ K_on)
    (hOpk : tv.hstDec.base.opkEntries.length ≤ K_on)
    (hSentO : tv.hstDec.base.sentOPKEvents.length ≤ K_on)
    (hSentN : tv.hstDec.base.sentNoOPKEvents.length ≤ K_on) :
    (finishAuthM5RecvKC checkAuth S K_on tag schedRes).eval env =
      Prod.map authRespToVal authM5StateToVal <$>
        tv.finishPrim checkAuth sv := by
  rcases sv with ⟨res?, rc', rrc', irc', mkc'⟩
  unfold finishAuthM5RecvKC AuthM5RecvTag.finishPrim
  simp only [letV, caseSumV, caseOptV, eval_letC, Comp.eval, Expr.eval, v,
    Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero, htag, hsched, m5RecvSchedResToVal]
  cases tv with
  | opk k j o kE bE oE ut msg hstDec =>
    dsimp only [AuthM5RecvTag.hstDec] at hPrin hOpk hSentO hSentN
    have hTakeO : (hstDec.base.opkEntries.map
        (Prod.map (fun x => (x.1, x.2.1, x.2.2)) opkEntryToVal)).take K_on =
        hstDec.base.opkEntries.map
          (Prod.map (fun x => (x.1, x.2.1, x.2.2)) opkEntryToVal) :=
      List.take_of_length_le (by simpa using hOpk)
    simp only [m5RecvTagToVal, ahsBase, Expr.eval, Env.get_zero,
      authHybridStateToVal]
    cases res? with
    | none =>
      simp only [Option.map, aNone, ahsInitKemRecs, ahsRecvKemRecs,
        ahsIdealSessions, asSecb, asHasWonAuth, asPrincipals, asSpkBundles,
        asOpkEntries, asSessions, asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK,
        asUsedKyberTriples, asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
        asAdvKeys, Expr.eval, Env.get_succ, Env.get_zero,
        authHybridStateToVal, authStateToVal, authRespToVal, _root_.SignalPqxdh.LegacyCosted.authRenc,
        authM5StateToVal, map_pure, Prod.map]
    | some tup =>
      rcases tup with ⟨drKey, rk1, ck1_1, pt⟩
      simp only [Option.map, eval_letC, bindV, eMap, asOpkEntries, oeUpd, oeMk, oeOpkSk, oeOpkPk,
        Comp.eval, Expr.eval, nat3Eq_eval, Env.get_succ, Env.get_zero, authStateToVal, hTakeO]
      rw [findHonestC_eval S (.zero : Var _ authStateTy) _ _ hstDec.base rfl hPrin]
      simp only [hdrIkAPk, pkmHdr, Expr.eval, Env.get_succ, Env.get_zero, preKeyMsgToVal,
        _root_.SignalPqxdh.LegacyCosted.preKeyMsgV,
        _root_.SignalPqxdh.LegacyCosted.hdrV, map_bind, bind_map_left]
      refine congrArg (_ >>= ·) (funext fun sender? => ?_)
      have hOpkMap :
          (hstDec.base.opkEntries.map (Prod.map (fun x => (x.1, x.2.1, x.2.2)) opkEntryToVal)).map
            (fun e => if (e.1 == (k.val, j.val, o.val)) = true then
                (e.1, (e.2.1, (e.2.2.1, true))) else e) =
          (hstDec.base.opkEntries.map (fun (idx, e) =>
            if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))).map
            (Prod.map (fun x => (x.1, x.2.1, x.2.2)) opkEntryToVal) := by
        simp only [List.map_map, Function.comp_def, Prod.map]
        refine List.map_congr_left fun ⟨⟨a, b, c⟩, oe⟩ _ => ?_
        cases ((a, b, c) == (k.val, j.val, o.val)) <;> rfl
      cases sender? with
      | none =>
        simp only [Option.map, Expr.eval, Env.get_succ, Env.get_zero, aRecvUnfresh,
          ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
          asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asSessions,
          asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asSentOPKEvents, asSentNoOPKEvents,
          asRecvdOPKEvents, asRecvdNoOPKEvents, asAdvKeys, hOpkMap,
          authHybridStateToVal, authStateToVal, authRespToVal,
          _root_.SignalPqxdh.LegacyCosted.authRenc, authM5StateToVal, drKeyToVal,
          List.map_cons, map_pure, Prod.map]
      | some sp =>
        rcases sp with ⟨_, sE⟩
        simp only [Option.map, Prod.map, id_eq, peCorrupted, Expr.eval,
          Env.get_succ, Env.get_zero, principalEntryToVal]
        cases hCorr : sE.corrupted with
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Expr.eval, Env.get_succ, Env.get_zero, aRecvHonest,
            ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions, asSecb, asHasWonAuth,
            asPrincipals, asSpkBundles, asSessions, asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK,
            asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents, asAdvKeys,
            hOpkMap, authHybridStateToVal, authStateToVal, authRespToVal,
            _root_.SignalPqxdh.LegacyCosted.authRenc, authM5StateToVal,
            List.map_cons, map_pure, Prod.map]
        | false =>
          simp only [Bool.not_false, ↓reduceIte, consumeFirstMV,
            peIkAPk, sbSpkPk, sbPqspkPk, hdrEkAPk, hdrKemCt,
            asSentOPKEvents, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero,
            spkBundleEntryToVal, opkEntryToVal
            ]
          rw [consumeFirstML_eq_consumeFirstMPrim, take_min_map_of_le _ _ hSentO, ← List.map_take]
          set recvEv : RecvdOPKEvent := {
            bCorr := kE.corrupted, a0 := msg.hdr.ikAPk, b0 := kE.ikAPk,
            sb := bE.spkPk, ob := oE.opkPk, a1 := msg.hdr.ekAPk,
            pk1 := bE.pqspkPk, ct := msg.hdr.kemCt, m := pt }
          rw [map_bind]
          refine (congrArg (· >>= _) (consumeFirstMPrim_map_congr
            _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sentOPKEventToVal
            _ (matchSentOPKPrim recvEv) _ (fun s => { s with matched := true })
            (hstDec.base.sentOPKEvents.take S.N_dh) ?_ ?_)).trans ?_
          · intro sv
            exact matchSentOPKC_eval _ _ _ recvEv sv rfl rfl
          · intro sv
            rfl
          · rw [bind_map_left]
            refine bind_congr fun mp => ?_
            rcases mp with ⟨matchedOk, sentOPK'⟩
            cases checkAuth <;> (
              simp [aRecvHonest, boolOr_eval, ahsInitKemRecs,
                ahsRecvKemRecs, ahsIdealSessions, asSecb, asHasWonAuth, asPrincipals,
                asSpkBundles, asSessions, asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK,
                asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents, asAdvKeys,
                Expr.eval, authHybridStateToVal, authStateToVal,
                authRespToVal, authM5StateToVal,
                _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvdOPKEventToVal,
                recvEv, Prod.map]
              intro a a_1 b b_1 _; split_ifs <;> rfl)
  | noOpk k j l kE bE ut msg hstDec =>
    dsimp only [AuthM5RecvTag.hstDec] at hPrin hOpk hSentO hSentN
    simp only [m5RecvTagToVal, ahsBase, Expr.eval, Env.get_zero,
      authHybridStateToVal]
    cases res? with
    | none =>
      simp only [Option.map, aNone, ahsInitKemRecs, ahsRecvKemRecs,
        ahsIdealSessions, asSecb, asHasWonAuth, asPrincipals, asSpkBundles,
        asOpkEntries, asSessions, asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK,
        asUsedKyberTriples, asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
        asAdvKeys, Expr.eval, Env.get_succ, Env.get_zero,
        authHybridStateToVal, authStateToVal, authRespToVal, _root_.SignalPqxdh.LegacyCosted.authRenc,
        authM5StateToVal, map_pure, Prod.map]
    | some tup =>
      rcases tup with ⟨drKey, rk1, ck1_1, pt⟩
      simp only [Option.map, bindV, Comp.eval]
      rw [findHonestC_eval S (.zero : Var _ authStateTy) _ _ hstDec.base rfl hPrin]
      simp only [hdrIkAPk, pkmHdr, Expr.eval, Env.get_succ, Env.get_zero, preKeyMsgToVal,
        _root_.SignalPqxdh.LegacyCosted.preKeyMsgV,
        _root_.SignalPqxdh.LegacyCosted.hdrV, map_bind, bind_map_left]
      refine congrArg (_ >>= ·) (funext fun sender? => ?_)
      cases sender? with
      | none =>
        simp only [Option.map, Expr.eval, Env.get_succ, Env.get_zero, aRecvUnfresh,
          ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
          asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
          asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asSentOPKEvents, asSentNoOPKEvents,
          asRecvdOPKEvents, asRecvdNoOPKEvents, asAdvKeys,
          authHybridStateToVal, authStateToVal, authRespToVal,
          _root_.SignalPqxdh.LegacyCosted.authRenc, authM5StateToVal, drKeyToVal,
          List.map_cons, map_pure, Prod.map]
      | some sp =>
        rcases sp with ⟨_, sE⟩
        simp only [Option.map, Prod.map, id_eq, peCorrupted, Expr.eval,
          Env.get_zero, principalEntryToVal]
        cases hCorr : sE.corrupted with
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Expr.eval, Env.get_succ, Env.get_zero, aRecvHonest,
            ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions, asSecb, asHasWonAuth,
            asPrincipals, asSpkBundles, asOpkEntries, asSessions, asUsedSendSessions, asUsedRecvOPK,
            asUsedRecvNoOPK, asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
            asAdvKeys, authHybridStateToVal, authStateToVal, authRespToVal,
            _root_.SignalPqxdh.LegacyCosted.authRenc, authM5StateToVal,
            List.map_cons, map_pure, Prod.map]
        | false =>
          simp only [Bool.not_false, ↓reduceIte, eval_letC, consumeFirstMV, rnoMk,
            peIkAPk, sbSpkPk, sbPqspkPk, hdrEkAPk, hdrKemCt,
            asSentNoOPKEvents, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero,
            spkBundleEntryToVal,
            authStateToVal]
          rw [consumeFirstML_eq_consumeFirstMPrim, take_min_map_of_le _ _ hSentN, ← List.map_take]
          set recvEv : RecvdNoOPKEvent := {
            bCorr := kE.corrupted, a0 := msg.hdr.ikAPk, b0 := kE.ikAPk,
            sb := bE.spkPk, a1 := msg.hdr.ekAPk,
            pk1 := bE.pqspkPk, ct := msg.hdr.kemCt, m := pt }
          rw [map_bind]
          refine (congrArg (· >>= _) (consumeFirstMPrim_map_congr
            _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sentNoOPKEventToVal
            _ (matchSentNoOPKPrim recvEv) _ (fun s => { s with matched := true })
            (hstDec.base.sentNoOPKEvents.take S.N_dh) ?_ ?_)).trans ?_
          · intro sv
            exact matchSentNoOPKC_eval _ _ _ recvEv sv rfl rfl
          · intro sv
            rfl
          · rw [bind_map_left]
            refine bind_congr fun mp => ?_
            rcases mp with ⟨matchedOk, sentNoOPK'⟩
            cases checkAuth <;>
              simp [aRecvHonest, boolOr_eval, ahsInitKemRecs,
                ahsRecvKemRecs, ahsIdealSessions, asSecb, asHasWonAuth, asPrincipals,
                asSpkBundles, asOpkEntries, asSessions, asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK,
                asSentOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents, asAdvKeys,
                Expr.eval, authHybridStateToVal, authStateToVal,
                authRespToVal, authM5StateToVal,
                _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvdNoOPKEventToVal,
                recvEv, Prod.map]

theorem evalIdealRootCacheKC_eval {S : Setup} (K_on : ℕ) {Γ : List PT}
    (ircE : Expr pqxdhOps Γ idealRootCacheTy) (sidE : Expr pqxdhOps Γ sessionIdTy)
    (dhE : Expr pqxdhOps Γ (B 32)) (env : Env Γ)
    (irc : List ((SessionId S × Bytes) × (Bytes × Bytes))) (sid : SessionId S) (dh : Bytes)
    (hIrc : ircE.eval env = idealRootCacheToVal irc)
    (hSid : sidE.eval env = sessionIdToVal sid)
    (hDh : dhE.eval env = dh) (hLen : irc.length ≤ K_on) :
    (evalIdealRootCacheKC K_on ircE sidE dhE).eval env =
      Prod.map id idealRootCacheToVal <$> embedUnif (evalIdealRootCache irc sid dh) := by
  have hTake : (idealRootCacheToVal irc).take K_on = idealRootCacheToVal irc :=
    List.take_of_length_le (by simpa [idealRootCacheToVal] using hLen)
  unfold evalIdealRootCacheKC evalIdealRootCache
  simp only [letV, caseOptV, bindV, eFind, eval_letC, v, Ext.step_wk, Ext.refl_wk,
    Comp.eval, Expr.eval, Env.get_succ, Env.get_zero, bytesBeq_eval, hIrc, hSid, hDh, hTake]
  simp only [idealRootCacheToVal, List.find?_map, Function.comp_def]
  have hPred : ∀ {Γ' : List PT} (eTail : Env Γ'),
      (fun x : (SessionId S × Bytes) × (Bytes × Bytes) =>
        (sidEq (.fst (.fst (.var .zero))) (.var (.succ (.succ .zero)))).eval
            (@Env.cons _ _ (.prod (.prod sessionIdTy (B 32)) (.prod (B 32) (B 32)))
              ((sessionIdToVal x.1.1, x.1.2), x.2)
              (@Env.cons _ _ (B 32) dh
                (@Env.cons _ _ sessionIdTy (sessionIdToVal sid) eTail))) &&
          (x.1.2 == dh)) =
      (fun (k, _) => k == (sid, dh)) := by
    intro Γ' eTail
    funext ⟨⟨s, d⟩, out⟩
    rw [sidEq_eval (S := S) (.fst (.fst (.var .zero))) (.var (.succ (.succ .zero))) _ s sid rfl rfl]
    rfl
  rw [hPred]
  cases irc.find? (fun (k, _) => k == (sid, dh)) with
  | some p =>
    rcases p with ⟨k, out⟩
    simp [embedUnif, liftComp, idealRootCacheToVal, Prod.map]
  | none =>
    simp [samplePrim_bytes32_eval, embedUnif, liftComp, idealRootCacheToVal,
      map_bind, Prod.map]

theorem evalMkSaltCacheKC_eval {S : Setup} (K_on : ℕ) {Γ : List PT}
    (mkcE : Expr pqxdhOps Γ m5MkSaltCacheTy) (sidE : Expr pqxdhOps Γ sessionIdTy)
    (saltE : Expr pqxdhOps Γ (B 32)) (env : Env Γ)
    (mkc : List ((SessionId S × List.Vector UInt8 32) × MessageKeys))
    (sid : SessionId S) (salt : List.Vector UInt8 32)
    (hMkc : mkcE.eval env = m5MkSaltCacheToVal mkc)
    (hSid : sidE.eval env = sessionIdToVal sid)
    (hSalt : saltE.eval env = salt.toList) (hLen : mkc.length ≤ K_on) :
    (evalMkSaltCacheKC K_on mkcE sidE saltE).eval env =
      Prod.map msgKeysToVal m5MkSaltCacheToVal <$> embedUnif (evalMkSaltCache mkc sid salt) := by
  have hTake : (m5MkSaltCacheToVal mkc).take K_on = m5MkSaltCacheToVal mkc :=
    List.take_of_length_le (by simpa [m5MkSaltCacheToVal] using hLen)
  unfold evalMkSaltCacheKC evalMkSaltCache
  simp only [letV, caseOptV, bindV, eFind, eval_letC, v, Ext.step_wk, Ext.refl_wk,
    Comp.eval, Expr.eval, Env.get_succ, Env.get_zero, bytesBeq_eval, hMkc, hSid, hSalt, hTake]
  simp only [m5MkSaltCacheToVal, List.find?_map, Function.comp_def]
  have hPred : ∀ {Γ' : List PT} (eTail : Env Γ'),
      (fun x : (SessionId S × List.Vector UInt8 32) × MessageKeys =>
        (sidEq (.fst (.fst (.var .zero))) (.var (.succ (.succ .zero)))).eval
            (@Env.cons _ _ (.prod (.prod sessionIdTy (B 32)) msgKeysTy)
              ((sessionIdToVal x.1.1, x.1.2.toList), msgKeysToVal x.2)
              (@Env.cons _ _ (B 32) salt.toList
                (@Env.cons _ _ sessionIdTy (sessionIdToVal sid) eTail))) &&
          (x.1.2.toList == salt.toList)) =
      (fun (k, _) => k == (sid, salt)) := by
    intro Γ' eTail
    funext ⟨⟨s, v32⟩, mk⟩
    rw [sidEq_eval (S := S) (.fst (.fst (.var .zero))) (.var (.succ (.succ .zero))) _ s sid rfl rfl]
    have hV : (v32.toList == salt.toList) = (v32 == salt) := by
      cases h : (v32 == salt)
      · simp only [beq_eq_false_iff_ne] at h ⊢
        intro hL; exact h (List.Vector.eq v32 salt hL)
      · simp only [beq_iff_eq] at h ⊢; rw [h]
    rw [hV]; rfl
  rw [hPred]
  cases mkc.find? (fun (k, _) => k == (sid, salt)) with
  | some p =>
    rcases p with ⟨k, mk⟩
    simp [embedUnif, liftComp, m5MkSaltCacheToVal, Prod.map]
  | none =>
    simp [samplePrim_msgKeys80_eval, embedUnif, liftComp, m5MkSaltCacheToVal,
      Prod.map]

theorem evalCorruptedTailKC_eval {S : Setup} {Γ : List PT}
    (drKeyE : Expr pqxdhOps Γ drKeyTy) (rk1E ck1_0E : Expr pqxdhOps Γ (B 32))
    (adE : Expr pqxdhOps Γ (B 8318)) (pqMsgE aeadCtE : Expr pqxdhOps Γ (B authMaxWireLen))
    (env : Env Γ) (drKey : DRKey) (rk1 ck1_0 : Bytes) (p : PreparedAuthM5Recv S)
    (hdk : drKeyE.eval env = drKeyToVal drKey)
    (hrk : rk1E.eval env = rk1) (hck : ck1_0E.eval env = ck1_0)
    (had : adE.eval env = p.ad) (hpq : pqMsgE.eval env = p.msg.pqRatchetMsg)
    (hct : aeadCtE.eval env = p.msg.aeadCt) :
    (evalCorruptedTailKC drKeyE rk1E ck1_0E adE pqMsgE aeadCtE).eval env =
      Option.map (fun (dk, rk, ck, pt) => (drKeyToVal dk, (rk, (ck, pt)))) <$>
        evalCorruptedTailMuPrim drKey rk1 ck1_0 p := by
  unfold evalCorruptedTailKC evalCorruptedTailMuPrim
  simp only [letV, bindV, caseOptV, eval_letC, Comp.eval, queryPrim_eval, evalPrimQ, evalPrimOp,
    v, Expr.eval, Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero,
    hdk, hrk, hck, had, hpq, hct, drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV, map_bind]
  refine bind_congr fun sp? => ?_
  cases sp? with
  | none => simp
  | some sp =>
    rcases sp with ⟨_, salt?⟩
    simp only [map_bind]
    simp only [bind_map_left, valToMsgKeys_msgKeysToVal]
    refine congrArg (_ >>= ·) (funext fun mkSeed => ?_)
    refine congrArg (_ >>= ·) (funext fun ck1_1 => ?_)
    refine congrArg (_ >>= ·) (funext fun mk => ?_)
    refine congrArg (_ >>= ·) (funext fun pt? => ?_)
    cases pt? <;> simp

theorem finishRecvG3_7TailKC_eval {S : Setup} {Γ : List PT}
    (drKeyE : Expr pqxdhOps Γ drKeyTy) (rk1E mkSeedE ck1_1E : Expr pqxdhOps Γ (B 32))
    (adE : Expr pqxdhOps Γ (B 8318)) (pqMsgE aeadCtE : Expr pqxdhOps Γ (B authMaxWireLen))
    (roCE : Expr pqxdhOps Γ roCacheLegTy) (rootCE : Expr pqxdhOps Γ rootRoCacheLegTy)
    (ircE : Expr pqxdhOps Γ idealRootCacheTy) (mkcE : Expr pqxdhOps Γ m5MkSaltCacheTy)
    (env : Env Γ) (drKey : DRKey) (rk1 mkSeed ck1_1 ad pqMsg aeadCt : Bytes)
    (rc' : List (Bytes × DRKey)) (rrc' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (irc' : List ((SessionId S × Bytes) × (Bytes × Bytes)))
    (mkc' : List ((SessionId S × List.Vector UInt8 32) × MessageKeys))
    (hdk : drKeyE.eval env = drKeyToVal drKey)
    (hrk : rk1E.eval env = rk1) (hms : mkSeedE.eval env = mkSeed) (hc1 : ck1_1E.eval env = ck1_1)
    (had : adE.eval env = ad) (hpq : pqMsgE.eval env = pqMsg) (hct : aeadCtE.eval env = aeadCt)
    (hrc : roCE.eval env = rc'.map (Prod.map id drKeyToVal)) (hrrc : rootCE.eval env = rrc')
    (hirc : ircE.eval env = idealRootCacheToVal irc')
    (hmkc : mkcE.eval env = m5MkSaltCacheToVal mkc') :
    (finishRecvG3_7TailKC drKeyE rk1E mkSeedE ck1_1E adE pqMsgE aeadCtE roCE rootCE ircE mkcE).eval env =
      m5RecvSchedResToVal <$>
        finishRecvScheduleG3_7TailPrim drKey rk1 mkSeed ck1_1 ad pqMsg aeadCt rc' rrc' irc' mkc' := by
  unfold finishRecvG3_7TailKC finishRecvScheduleG3_7TailPrim
  simp only [letV, bindV, caseOptV, eval_letC, Comp.eval, queryPrim_eval, evalPrimQ, evalPrimOp,
    v, Expr.eval, Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero,
    hdk, hrk, hms, hc1, had, hpq, hct, hrc, hrrc, hirc, hmkc,
    drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV, map_bind]
  refine bind_congr fun sp? => ?_
  cases sp? with
  | none => simp [m5RecvSchedResToVal]
  | some sp =>
    rcases sp with ⟨_, salt?⟩
    simp only [map_bind]
    simp only [bind_map_left, valToMsgKeys_msgKeysToVal]
    refine congrArg (_ >>= ·) (funext fun mk => ?_)
    refine congrArg (_ >>= ·) (funext fun pt? => ?_)
    cases pt? <;> simp [m5RecvSchedResToVal, drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV]

theorem evalRecvScheduleG3_7KC_eval {S : Setup} (K_on K_ro : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (m : AuthM5State S) (pv : PreparedAuthM5Recv S)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal m)
    (hp : Env.get env (h₂.wk p) = preparedM5RecvToVal pv)
    (hBase : pv.hstDec.base = m.hyb.base)
    (hIrc : m.idealRootCache.length ≤ K_on)
    (hRo : m.hyb.base.roCache.length ≤ K_ro)
    (hRt : m.hyb.base.rootRoCache.length ≤ K_ro) :
    (evalRecvScheduleG3_7KC K_on K_ro mst p (Δ := Δ)).eval env =
      m5RecvSchedResToVal <$> evalAuthM5RecvScheduleG3_7Prim m pv := by
  unfold evalRecvScheduleG3_7KC evalAuthM5RecvScheduleG3_7Prim
  simp only [letV, caseOptV, eval_letC, ahsBase, pmrHstDec, pmrMatched?,
    v, Ext.step_wk, Ext.refl_wk, Comp.eval, Expr.eval, Env.get_succ,
    hp, preparedM5RecvToVal, authHybridStateToVal, hBase]
  cases pv.matchedSess? with
  | none =>
    simp only [Option.map, bindV, Comp.eval]
    rw [hkdfRoC_eval S K_ro (.zero : Var _ authStateTy) _ _ m.hyb.base rfl hRo]
    simp only [Expr.eval, Env.get_succ, hp, preparedM5RecvToVal,
      map_bind, bind_map_left]
    refine congrArg (_ >>= ·) (funext fun rDr => ?_)
    rw [rootRoC_eval S K_ro (.zero : Var _ authStateTy) _ _ _ m.hyb.base rfl hRt]
    simp only [Expr.eval, Env.get_succ, Env.get_zero, hp, preparedM5RecvToVal,
      Prod.map, drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV]
    refine congrArg (_ >>= ·) (funext fun rRk => ?_)
    simp only [queryPrim_eval, Expr.eval, Env.get_succ, Env.get_zero]
    simp only [evalPrimQ, evalPrimOp]
    refine congrArg (_ >>= ·) (funext fun mkSeed => ?_)
    refine congrArg (_ >>= ·) (funext fun ck1_1 => ?_)
    exact finishRecvG3_7TailKC_eval _ _ _ _ _ _ _ _ _ _ _ _
      rDr.1 rRk.1.1 mkSeed ck1_1 pv.ad pv.msg.pqRatchetMsg pv.msg.aeadCt
      rDr.2 rRk.2 m.idealRootCache m.mkSaltCache
      (by simp [Expr.eval]) rfl rfl rfl
      (by simp [Expr.eval, hp])
      (by simp [pkmPqRatchetMsg, pmrMsg, Expr.eval, hp, preKeyMsgToVal, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV])
      (by simp [pkmAeadCt, pmrMsg, Expr.eval, hp, preKeyMsgToVal, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV])
      (by simp [Expr.eval]) rfl
      (by simp [Expr.eval, hm]) (by simp [Expr.eval, hm])
  | some s =>
    simp only [Option.map
      ]
    cases pv.sameEph with
    | true =>
      simp only [↓reduceIte]
      exact finishRecvG3_7TailKC_eval _ _ _ _ _ _ _ _ _ _ _ _
        s.drKey s.rk1 s.mkSeed s.ck1_1 pv.ad pv.msg.pqRatchetMsg pv.msg.aeadCt
        m.hyb.base.roCache m.hyb.base.rootRoCache m.idealRootCache m.mkSaltCache
        (by simp [iasDrKey, Expr.eval, idealAuthSessionToVal])
        (by simp [iasRk1, Expr.eval, idealAuthSessionToVal])
        (by simp [iasMkSeed, Expr.eval, idealAuthSessionToVal])
        (by simp [iasCk1_1, Expr.eval, idealAuthSessionToVal])
        (by simp [Expr.eval, hp])
        (by simp [pkmPqRatchetMsg, pmrMsg, Expr.eval, hp, preKeyMsgToVal, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV])
        (by simp [pkmAeadCt, pmrMsg, Expr.eval, hp, preKeyMsgToVal, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV])
        (by simp [asRoCache, Expr.eval, authStateToVal])
        (by simp [asRootRoCache, Expr.eval, authStateToVal])
        (by simp [Expr.eval, hm]) (by simp [Expr.eval, hm])
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bindV, Comp.eval]
      rw [evalIdealRootCacheKC_eval K_on _ _ _ _ m.idealRootCache s.sid pv.dhRatchet
        (by simp [Expr.eval, hm])
        (by simp [iasSid, Expr.eval, idealAuthSessionToVal])
        (by simp [Expr.eval, hp]) hIrc]
      simp only [map_bind, bind_map_left]
      refine congrArg (_ >>= ·) (funext fun rIrc => ?_)
      simp only [queryPrim_eval, Expr.eval, Env.get_succ, Env.get_zero,
        Prod.map, id_eq]
      simp only [evalPrimQ, evalPrimOp]
      refine congrArg (_ >>= ·) (funext fun mkSeed => ?_)
      refine congrArg (_ >>= ·) (funext fun ck1_1 => ?_)
      exact finishRecvG3_7TailKC_eval _ _ _ _ _ _ _ _ _ _ _ _
        s.drKey rIrc.1.1 mkSeed ck1_1 pv.ad pv.msg.pqRatchetMsg pv.msg.aeadCt
        m.hyb.base.roCache m.hyb.base.rootRoCache rIrc.2 m.mkSaltCache
        (by simp [iasDrKey, Expr.eval, idealAuthSessionToVal])
        rfl rfl rfl
        (by simp [Expr.eval, hp])
        (by simp [pkmPqRatchetMsg, pmrMsg, Expr.eval, hp, preKeyMsgToVal, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV])
        (by simp [pkmAeadCt, pmrMsg, Expr.eval, hp, preKeyMsgToVal, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV])
        (by simp [asRoCache, Expr.eval, authStateToVal])
        (by simp [asRootRoCache, Expr.eval, authStateToVal])
        (by simp [Expr.eval]) (by simp [Expr.eval, hm])

private theorem authSubHops1to3_mapMPrim_eq_m5 {α β : Type}
    (f : α → OracleComp PrimBaseSpec β) (xs : List α) :
    _root_.SignalPqxdh.Security.AuthSubHops1to3.mapMPrim f xs =
      _root_.SignalPqxdh.Security.mapMPrim f xs := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [_root_.SignalPqxdh.Security.AuthSubHops1to3.mapMPrim,
      _root_.SignalPqxdh.Security.mapMPrim, ih]

private theorem allHonestEcPksAuthPrim_length_le_min_m5 (S : Setup) (K : Nat) (st : AuthState S)
    (hP : st.principals.length ≤ K) (hS : st.spkBundles.length ≤ K)
    (hO : st.opkEntries.length ≤ K) (hSe : st.sessions.length ≤ K) :
    HoldsOnLeaves (fun ecPks => ecPks.length ≤ 4 * min K S.N_dh)
      (allHonestEcPksAuthPrim S st) := by
  unfold allHonestEcPksAuthPrim
  rw [← take_min_of_le (N := S.N_dh) st.principals hP,
      ← take_min_of_le (N := S.N_dh) st.spkBundles hS,
      ← take_min_of_le (N := S.N_dh) st.opkEntries hO,
      ← take_min_of_le (N := S.N_dh) st.sessions hSe]
  refine HoldsOnLeaves.bind (mapMPrim_length_le_take _ (min K S.N_dh) st.principals) (fun p1 hp1 => ?_)
  refine HoldsOnLeaves.bind (mapMPrim_length_le_take _ (min K S.N_dh) st.spkBundles) (fun p2 hp2 => ?_)
  refine HoldsOnLeaves.bind (mapMPrim_length_le_take _ (min K S.N_dh) st.opkEntries) (fun p3 hp3 => ?_)
  refine HoldsOnLeaves.bind (mapMPrim_length_le_take _ (min K S.N_dh) st.sessions) (fun p4 hp4 => ?_)
  exact HoldsOnLeaves.pure (by simp only [List.length_append]; omega)

private theorem allHonestEcPksAuthDslK_eval_m5 (S : Setup) (K : Nat) {Γ : List PT}
    (st : AuthState S) (env : Env Γ)
    (hP : st.principals.length ≤ K) (hS : st.spkBundles.length ≤ K)
    (hO : st.opkEntries.length ≤ K) (hSe : st.sessions.length ≤ K) :
    (allHonestEcPksAuthDslK S K).eval (.cons (authStateToVal st) env) =
      allHonestEcPksAuthPrim S st := by
  simp only [allHonestEcPksAuthPrim, mapML_eq_mapMPrim, authSubHops1to3_mapMPrim_eq_m5,
    Comp.eval, Expr.eval, Env.get,
    asPrincipals, asSpkBundles, asOpkEntries, asSessions,
    peIkAPk, sbSpkPk, oeOpkPk, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aseEkASk,
    authStateToVal, queryPrim_eval, evalPrimQ, evalPrimOp, ← List.map_take, mapMPrim_map,
    Prod.map, id_eq, principalEntryToVal, spkBundleEntryToVal,
    opkEntryToVal, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authSessionEntryToVal]
  rw [take_min_of_le (N := S.N_dh) st.principals hP,
      take_min_of_le (N := S.N_dh) st.spkBundles hS,
      take_min_of_le (N := S.N_dh) st.opkEntries hO,
      take_min_of_le (N := S.N_dh) st.sessions hSe]
  have h1 := mapMPrim_length_le_take
    (fun (x : Nat × PrincipalEntry) => primQ (.pow8 x.2.ikAPk)) (min K S.N_dh) st.principals
  have h2 := mapMPrim_length_le_take
    (fun (x : (Nat × Nat) × SpkBundleEntry) => primQ (.pow8 x.2.spkPk)) (min K S.N_dh) st.spkBundles
  have h3 := mapMPrim_length_le_take
    (fun (x : (Nat × Nat × Nat) × OpkEntry) => primQ (.pow8 x.2.opkPk)) (min K S.N_dh) st.opkEntries
  have h4 := mapMPrim_length_le_take
    (fun (s : _root_.SignalPqxdh.AuthInitiatorEntry S) =>
      primQ (.x25519Base s.ekASk) >>= fun pk => primQ (.pow8 pk))
    (min K S.N_dh) st.sessions
  rw [take_min_of_le (N := S.N_dh) st.principals hP] at h1
  rw [take_min_of_le (N := S.N_dh) st.spkBundles hS] at h2
  rw [take_min_of_le (N := S.N_dh) st.opkEntries hO] at h3
  rw [take_min_of_le (N := S.N_dh) st.sessions hSe] at h4
  rw [authSubHops1to3_mapMPrim_eq_m5] at h1 h2 h3 h4
  refine h1.bind_congr _ _ (fun p1 hp1 => ?_)
  refine h2.bind_congr _ _ (fun p2 hp2 => ?_)
  refine h3.bind_congr _ _ (fun p3 hp3 => ?_)
  refine h4.bind_congr _ _ (fun p4 hp4 => ?_)
  have h12 : (p1 ++ p2).length ≤ 4 * min K S.N_dh := by simp [List.length_append]; omega
  have h123 : (p1 ++ p2 ++ p3).length ≤ 4 * min K S.N_dh := by simp [List.length_append]; omega
  have h1234 : (p1 ++ p2 ++ p3 ++ p4).length ≤ 4 * min K S.N_dh := by simp [List.length_append]; omega
  rw [List.take_of_length_le h12, List.take_of_length_le h123, List.take_of_length_le h1234]

theorem finalizeAuthM5HybKC_eval (checkAuth : Bool) (S : Setup) (K_on : ℕ) {Γ : List PT}
    (secb b' : Bool) (mst : AuthM5State S) (env : Env Γ) {nRo nRoot : ℕ}
    (hLists : AuthM5ListsBounded K_on nRo nRoot mst) :
    (finalizeAuthM5HybKC checkAuth S K_on (Γ := Γ)).eval
      (.cons (authHybridStateToVal mst.hyb) (.cons b' (.cons secb env))) =
    finalizeAuthM5Prim S checkAuth secb b' mst := by
  let env0 : Env (authStateTy :: authHybridStateTy :: .bool :: .bool :: Γ) :=
    .cons (authStateToVal mst.hyb.base)
      (.cons (authHybridStateToVal mst.hyb) (.cons b' (.cons secb env)))
  have hBody : ∀ ecPks : List Bytes, ecPks.length ≤ 4 * min K_on S.N_dh →
      (finalizeAuthM5BodyKC checkAuth S K_on (Γ := Γ)).eval (.cons ecPks env0) =
      (if (hasDuplicateBytes ecPks || hasBadSigAuth mst.hyb || hasKemPkCollisionAuth mst.hyb ||
            hasBadKemShCrRecordsPure mst.hyb.initKemRecs mst.hyb.recvKemRecs) = true then
          embedUnif ($ᵗ Bool)
        else if (checkAuth && mst.hyb.base.hasWonAuth) = true then pure true
        else if (!allChallengedCleanPure mst.hyb.base) = true then embedUnif ($ᵗ Bool)
        else pure (b' == secb)) := by
    intro ecPks hEcLen
    let env1 : Env (.list (B 32) :: authStateTy :: authHybridStateTy :: .bool :: .bool :: Γ) :=
      .cons ecPks env0
    have hDup := hasDuplicateBytesDsl_eval 32 (4 * min K_on S.N_dh) (.var .zero) env1 hEcLen
    simp only [env1, Expr.eval, Env.get_zero] at hDup
    have hSig := hasBadSigAuthDsl_eval K_on (.var (.succ (.succ .zero))) env1 mst.hyb
      rfl hLists.sessions_le
    have hKem := hasKemPkCollisionAuthDsl_eval K_on (.var (.succ (.succ .zero))) env1 mst.hyb
      rfl hLists.spkBundles_le
    have hShCr := hasBadKemShCrRecordsDsl_eval K_on (.var (.succ (.succ .zero))) env1 mst.hyb rfl
      hLists.initKemRecs_le hLists.recvKemRecs_le
    have hClean := notAllChallengedCleanDsl_eval K_on (.var (.succ .zero)) env1 mst.hyb.base
      rfl hLists.sessions_le
    have hCond :
        (boolOr
          (boolOr
            (boolOr
              (hasDuplicateBytesDsl 32 (4 * min K_on S.N_dh) (.var .zero))
              (hasBadSigAuthDsl K_on (.var (.succ (.succ .zero)))))
            (hasKemPkCollisionAuthDsl K_on (.var (.succ (.succ .zero)))))
          (hasBadKemShCrRecordsDsl K_on (.var (.succ (.succ .zero))))).eval env1 =
        (hasDuplicateBytes ecPks || hasBadSigAuth mst.hyb || hasKemPkCollisionAuth mst.hyb ||
          hasBadKemShCrRecordsPure mst.hyb.initKemRecs mst.hyb.recvKemRecs) := by
      simp only [boolOr_eval]; rw [hDup, hSig, hKem, hShCr]
    cases checkAuth with
    | false =>
      simp only [finalizeAuthM5BodyKC, Bool.false_eq_true, Bool.false_and, ↓reduceIte,
        Comp.eval, samplePrim_bool_eval, boolBeq_eval]
      rw [hCond, hClean]; rfl
    | true =>
      simp only [finalizeAuthM5BodyKC, Bool.true_and, ↓reduceIte,
        Comp.eval, samplePrim_bool_eval, boolBeq_eval]
      rw [hCond, hClean]; rfl
  unfold finalizeAuthM5HybKC finalizeAuthM5Prim
  rw [Comp.eval, Comp.eval]
  simp only [Expr.eval, Env.get_zero, ahsBase, authHybridStateToVal]
  rw [pure_bind, Comp.eval]
  rw [allHonestEcPksAuthDslK_eval_m5 S K_on mst.hyb.base _
    hLists.principals_le hLists.spkBundles_le hLists.opkEntries_le hLists.sessions_le]
  exact (allHonestEcPksAuthPrim_length_le_min_m5 S K_on mst.hyb.base
    hLists.principals_le hLists.spkBundles_le hLists.opkEntries_le hLists.sessions_le).bind_congr
    _ _ hBody

theorem finalizeAuthM5ClosedKC_eval (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    (secb b' : Bool) (mst : AuthM5State S) {nRo nRoot : ℕ}
    (hLists : AuthM5ListsBounded K_on nRo nRoot mst) :
    (finalizeAuthM5ClosedKC checkAuth S K_on).eval
      (@Env.cons _ _ (.prod authM5StateTy (.prod .bool .bool)) (authM5StateToVal mst, (b', secb)) .nil) =
    finalizeAuthM5Prim S checkAuth secb b' mst := by
  unfold finalizeAuthM5ClosedKC
  rw [Comp.eval, Comp.eval]; dsimp only [Expr.eval, Env.get]; rw [pure_bind]
  rw [Comp.eval, Comp.eval]; dsimp only [Expr.eval, Env.get]; rw [pure_bind]
  rw [Comp.eval, Comp.eval]; dsimp only [Expr.eval, Env.get, m5Hyb, authM5StateToVal]; rw [pure_bind]
  exact finalizeAuthM5HybKC_eval checkAuth S K_on secb b' mst
    (@Env.cons _ _ (.prod authM5StateTy (.prod .bool .bool)) (authM5StateToVal mst, (b', secb)) .nil) hLists

/-! ## Section 6: `AuthM5ListsBounded` & `CacheStepAtMostOne` Preservation Lemmas -/

theorem evalHkdfRoPure_cacheStep (roCache : List (Bytes × DRKey)) (sec : Bytes)
    {p : DRKey × List (Bytes × DRKey)} (hp : p ∈ support (evalHkdfRoPure roCache sec)) :
    CacheStepAtMostOne roCache p.2 := by
  unfold evalHkdfRoPure at hp
  cases hFind : roCache.find? (fun (k, _) => k == sec) with
  | some q =>
    rw [hFind] at hp
    rw [support_pure, Set.mem_singleton_iff] at hp
    subst hp; exact Or.inl rfl
  | none =>
    rw [hFind] at hp
    rw [mem_support_bind_iff] at hp
    rcases hp with ⟨dk, _, hp'⟩
    rw [support_pure, Set.mem_singleton_iff] at hp'
    subst hp'
    exact Or.inr ⟨sec, dk, by simp [hFind], rfl⟩

theorem evalRootKdfRoPure_cacheStep (rootRoCache : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (rk dh : Bytes) {p : (Bytes × Bytes) × List ((Bytes × Bytes) × (Bytes × Bytes))}
    (hp : p ∈ support (evalRootKdfRoPure rootRoCache rk dh)) :
    CacheStepAtMostOne rootRoCache p.2 := by
  unfold evalRootKdfRoPure at hp
  cases hFind : rootRoCache.find? (fun (k, _) => k == (rk, dh)) with
  | some q =>
    rw [hFind] at hp
    rw [support_pure, Set.mem_singleton_iff] at hp
    subst hp; exact Or.inl rfl
  | none =>
    rw [hFind] at hp
    rw [mem_support_bind_iff] at hp
    rcases hp with ⟨r1, _, hp1⟩
    rw [mem_support_bind_iff] at hp1
    rcases hp1 with ⟨c1, _, hp2⟩
    rw [support_pure, Set.mem_singleton_iff] at hp2
    subst hp2
    exact Or.inr ⟨(rk, dh), (r1, c1), by
      rw [show (fun p : (Bytes × Bytes) × (Bytes × Bytes) => p.1 == (rk, dh)) =
          (fun (k, _) => k == (rk, dh)) from funext fun ⟨_, _⟩ => rfl, hFind]
      rfl, rfl⟩

theorem stepAuthM5OtherPrim_online_bounded {S : Setup} (checkAuth : Bool)
    {nOn nRo nRoot : ℕ} (q : AuthQuery S) (mst : AuthM5State S)
    (hNotRo : ∀ sec, q ≠ .roQuery sec) (hNotRt : ∀ rk dh, q ≠ .roRootQuery rk dh)
    (hB : AuthM5ListsBounded nOn nRo nRoot mst)
    {p : AuthResponse × AuthM5State S}
    (hp : p ∈ support (stepAuthM5OtherPrim checkAuth S q mst)) :
    AuthM5ListsBounded (nOn + 1) nRo nRoot p.2 ∧
    CacheStepAtMostOne mst.hyb.base.roCache p.2.hyb.base.roCache ∧
    CacheStepAtMostOne mst.hyb.base.rootRoCache p.2.hyb.base.rootRoCache := by
  unfold stepAuthM5OtherPrim at hp
  dsimp only at hp
  split_ifs at hp with hWon
  · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
    exact ⟨hB.mono (Nat.le_succ _) (le_refl _) (le_refl _), Or.inl rfl, Or.inl rfl⟩
  · cases q with
    | roQuery sec => exact absurd rfl (hNotRo sec)
    | roRootQuery rk dh => exact absurd rfl (hNotRt rk dh)
    | revealDhSecrets | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
      rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
      exact ⟨hB.mono (Nat.le_succ _) (le_refl _) (le_refl _), Or.inl rfl, Or.inl rfl⟩
    | initPrin u =>
      dsimp only at hp; split_ifs at hp
      · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
        exact ⟨hB.mono (Nat.le_succ _) (le_refl _) (le_refl _), Or.inl rfl, Or.inl rfl⟩
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
        rcases hp with ⟨_, _, _, _, rfl⟩
        exact ⟨{ hB.mono (Nat.le_succ _) (le_refl _) (le_refl _) with
          principals_le := Nat.succ_le_succ hB.principals_le }, Or.inl rfl, Or.inl rfl⟩
    | corruptIK u =>
      dsimp only at hp
      cases hF : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) <;>
        simp only [hF, support_pure, Set.mem_singleton_iff] at hp <;> subst hp
      · exact ⟨hB.mono (Nat.le_succ _) (le_refl _) (le_refl _), Or.inl rfl, Or.inl rfl⟩
      · exact ⟨{ hB.mono (Nat.le_succ _) (le_refl _) (le_refl _) with
          principals_le := by simpa [List.length_map] using Nat.le_succ_of_le hB.principals_le },
          Or.inl rfl, Or.inl rfl⟩
    | genSPK u j =>
      dsimp only at hp; split_ifs at hp
      · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
        exact ⟨hB.mono (Nat.le_succ _) (le_refl _) (le_refl _), Or.inl rfl, Or.inl rfl⟩
      · cases hF : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
        | none =>
          simp only [hF, support_pure, Set.mem_singleton_iff] at hp; subst hp
          exact ⟨hB.mono (Nat.le_succ _) (le_refl _) (le_refl _), Or.inl rfl, Or.inl rfl⟩
        | some up =>
          simp only [hF, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
          rcases hp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
          exact ⟨{ hB.mono (Nat.le_succ _) (le_refl _) (le_refl _) with
            spkBundles_le := Nat.succ_le_succ hB.spkBundles_le }, Or.inl rfl, Or.inl rfl⟩
    | genOPK u j o =>
      dsimp only at hp; split_ifs at hp
      · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
        exact ⟨hB.mono (Nat.le_succ _) (le_refl _) (le_refl _), Or.inl rfl, Or.inl rfl⟩
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
        rcases hp with ⟨_, _, _, _, rfl⟩
        exact ⟨{ hB.mono (Nat.le_succ _) (le_refl _) (le_refl _) with
          opkEntries_le := Nat.succ_le_succ hB.opkEntries_le }, Or.inl rfl, Or.inl rfl⟩
    | registerKey sk =>
      dsimp only at hp; split_ifs at hp
      · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
        exact ⟨hB.mono (Nat.le_succ _) (le_refl _) (le_refl _), Or.inl rfl, Or.inl rfl⟩
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
        rcases hp with ⟨_, _, _, _, rfl⟩
        exact ⟨{ hB.mono (Nat.le_succ _) (le_refl _) (le_refl _) with
          advKeys_le := Nat.succ_le_succ hB.advKeys_le }, Or.inl rfl, Or.inl rfl⟩

theorem prepareAuthM5SendPrim_cacheStep {S : Setup} (checkAuth idealFreshAead : Bool)
    (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) {p : PreparedAuthM5Send S}
    (hp : some p ∈ support (prepareAuthM5SendPrim checkAuth idealFreshAead S sid u bu m0 m1 mst)) :
    CacheStepAtMostOne mst.hyb.base.roCache p.roCache' ∧
    CacheStepAtMostOne mst.hyb.base.rootRoCache p.rootRoCache' := by
  unfold prepareAuthM5SendPrim at hp
  dsimp only at hp
  by_cases hG1 : (checkAuth && mst.hyb.base.hasWonAuth) = true
  · simp only [hG1, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hp; cases hp
  simp only [hG1, Bool.false_eq_true, ↓reduceIte] at hp
  by_cases hG2 : (m0.length != m1.length) = true
  · simp only [hG2, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hp; cases hp
  simp only [hG2, Bool.false_eq_true, ↓reduceIte] at hp
  by_cases hG3 : mst.hyb.base.usedSendSessions.contains sid = true
  · simp only [hG3, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hp; cases hp
  simp only [hG3, Bool.false_eq_true, ↓reduceIte] at hp
  cases hP : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => simp [hP] at hp
  | some up =>
    rw [hP] at hp; dsimp only at hp
    rw [mem_support_bind_iff] at hp; rcases hp with ⟨peer?, _, hp⟩
    cases peer? <;> dsimp only at hp
    all_goals
      split at hp
      · rw [support_pure, Set.mem_singleton_iff] at hp; cases hp
      · rw [mem_support_bind_iff] at hp; rcases hp with ⟨koskOk, _, hp⟩
        split at hp
        · rw [support_pure, Set.mem_singleton_iff] at hp; cases hp
        · simp only [mem_support_bind_iff] at hp
          rcases hp with ⟨ekASk, _, kemCoins, _, ephASk, _, spqrCoins, _, sigPkB, _,
            vSpk, _, vPq, _, hp⟩
          split at hp
          · rw [support_pure, Set.mem_singleton_iff] at hp; cases hp
          · rw [mem_support_bind_iff] at hp; rcases hp with ⟨enc?, _, hp⟩
            cases enc? with
            | none => rw [support_pure, Set.mem_singleton_iff] at hp; cases hp
            | some ssCt =>
              simp only [mem_support_bind_iff] at hp
              rcases hp with ⟨ekAPk, _, prov, _, spkHonIdeal, _, dh1, _, dh2, _, dh3, _, dh4?, _,
                drPair, hdrPair, ephAPk, _, dhR, _, rkPair, hrkPair, hp⟩
              rw [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hp
              subst hp
              dsimp only
              constructor
              · unfold sampleSendDrKeyPrim at hdrPair
                split_ifs at hdrPair
                · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hdrPair
                  rcases hdrPair with ⟨_, _, rfl⟩; exact Or.inl rfl
                · exact evalHkdfRoPure_cacheStep mst.hyb.base.roCache _
                    (mem_support_simulateQ _ _ hdrPair)
              · unfold sampleSendRkPrim at hrkPair
                split_ifs at hrkPair
                · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hrkPair
                  rcases hrkPair with ⟨_, _, _, _, rfl⟩; exact Or.inl rfl
                · exact evalRootKdfRoPure_cacheStep mst.hyb.base.rootRoCache _ _
                    (mem_support_simulateQ _ _ hrkPair)

theorem finishAuthM5SendNoP_bounded {S : Setup} {nOn nRo nRoot : ℕ}
    (sid : SessionId S) (uEntry : PrincipalEntry)
    (peerPrincipal? : Option (ℕ × PrincipalEntry)) (isFreshPeer isIdealSend : Bool)
    (bundle : PreKeyBundleInput) (m0 m1 ekASk ekAPk ss kemCt ephASk ephAPk : Bytes)
    (spkHon opkHon pqspkHon : Bool) (drKey : DRKey) (rk1 ck1_0 mkSeed ck1_1 : Bytes)
    (spqrSalt? : Option Bytes) (pqRatchetMsg : Bytes) (mk : MessageKeys)
    (ad aeadCt msgPlain : Bytes)
    (roCache' : List (Bytes × DRKey)) (rootRoCache' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (mst : AuthM5State S) (hB : AuthM5ListsBounded nOn nRo nRoot mst)
    (hRo' : roCache'.length ≤ nRo + 1) (hRt' : rootRoCache'.length ≤ nRoot + 1) :
    AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1)
      (finishAuthM5SendNoP sid uEntry peerPrincipal? isFreshPeer isIdealSend bundle m0 m1
        ekASk ekAPk ss kemCt ephASk ephAPk spkHon opkHon pqspkHon drKey rk1 ck1_0
        mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt msgPlain roCache' rootRoCache' mst).2 := by
  unfold finishAuthM5SendNoP; dsimp only
  have hBase := hB.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _)
  cases peerPrincipal?.isSome <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    refine { hBase with
      sessions_le := Nat.succ_le_succ hB.sessions_le
      usedSendSessions_le := Nat.succ_le_succ hB.usedSendSessions_le
      initKemRecs_le := Nat.succ_le_succ hB.initKemRecs_le
      sentOPKEvents_le := ?_
      sentNoOPKEvents_le := ?_
      idealSessions_le := ?_
      roCache_le := hRo'
      rootRoCache_le := hRt' }
    · cases peerPrincipal? <;> cases bundle.opkB? <;> dsimp only
      all_goals first | exact Nat.le_succ_of_le hB.sentOPKEvents_le | exact Nat.succ_le_succ hB.sentOPKEvents_le
    · cases peerPrincipal? <;> cases bundle.opkB? <;> dsimp only
      all_goals first | exact Nat.le_succ_of_le hB.sentNoOPKEvents_le | exact Nat.succ_le_succ hB.sentNoOPKEvents_le
    · cases isIdealSend <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      · exact Nat.le_succ_of_le hB.idealSessions_le
      · exact Nat.succ_le_succ hB.idealSessions_le

theorem finishNonIdealSendPrim_bounded {S : Setup} {nOn nRo nRoot : ℕ}
    (p : PreparedAuthM5Send S) (mst : AuthM5State S)
    (hB : AuthM5ListsBounded nOn nRo nRoot mst)
    (hRoS : CacheStepAtMostOne mst.hyb.base.roCache p.roCache')
    (hRtS : CacheStepAtMostOne mst.hyb.base.rootRoCache p.rootRoCache')
    {r : AuthResponse × AuthM5State S}
    (hr : r ∈ support (finishNonIdealSendPrim p mst)) :
    AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) r.2 ∧
    CacheStepAtMostOne mst.hyb.base.roCache r.2.hyb.base.roCache ∧
    CacheStepAtMostOne mst.hyb.base.rootRoCache r.2.hyb.base.rootRoCache := by
  have hRo' : p.roCache'.length ≤ nRo + 1 := Nat.le_trans hRoS.length_le (Nat.add_le_add_right hB.roCache_le 1)
  have hRt' : p.rootRoCache'.length ≤ nRoot + 1 := Nat.le_trans hRtS.length_le (Nat.add_le_add_right hB.rootRoCache_le 1)
  unfold finishNonIdealSendPrim at hr
  simp only [mem_support_bind_iff] at hr
  rcases hr with ⟨mkSeed, _, ck1_1, _, sp?, _, hr⟩
  cases sp? with
  | none =>
    rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
    exact ⟨(hB.withCaches hRo' hRt').mono (Nat.le_succ _) (le_refl _) (le_refl _), hRoS, hRtS⟩
  | some sp =>
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    rcases hr with ⟨mk, _, aeadCt, _, rfl⟩
    refine ⟨finishAuthM5SendNoP_bounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB hRo' hRt',
      by unfold finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> exact hRoS,
      by unfold finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> exact hRtS⟩

theorem finishUnifSendPrim_bounded {S : Setup} {nOn nRo nRoot : ℕ}
    (p : PreparedAuthM5Send S) (mst : AuthM5State S) (nb : List Bytes)
    (hB : AuthM5ListsBounded nOn nRo nRoot mst)
    (hRoS : CacheStepAtMostOne mst.hyb.base.roCache p.roCache')
    (hRtS : CacheStepAtMostOne mst.hyb.base.rootRoCache p.rootRoCache')
    {r : AuthResponse × AuthM5State S × List Bytes}
    (hr : r ∈ support (finishUnifSendPrim p mst nb)) :
    AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) r.2.1 ∧
    CacheStepAtMostOne mst.hyb.base.roCache r.2.1.hyb.base.roCache ∧
    CacheStepAtMostOne mst.hyb.base.rootRoCache r.2.1.hyb.base.rootRoCache := by
  have hRo' : p.roCache'.length ≤ nRo + 1 := Nat.le_trans hRoS.length_le (Nat.add_le_add_right hB.roCache_le 1)
  have hRt' : p.rootRoCache'.length ≤ nRoot + 1 := Nat.le_trans hRtS.length_le (Nat.add_le_add_right hB.rootRoCache_le 1)
  unfold finishUnifSendPrim at hr
  dsimp only at hr
  simp only [mem_support_bind_iff] at hr
  rcases hr with ⟨ckP, _, sp?, _, hr⟩
  cases sp? with
  | none =>
    rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
    exact ⟨(hB.withCaches hRo' hRt').mono (Nat.le_succ _) (le_refl _) (le_refl _), hRoS, hRtS⟩
  | some sp =>
    split_ifs at hr
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      rcases hr with ⟨_, _, _, _, _, _, rfl⟩
      exact ⟨finishAuthM5SendNoP_bounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB hRo' hRt',
        by unfold finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> exact hRoS,
        by unfold finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> exact hRtS⟩
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      rcases hr with ⟨_, _, _, _, rfl⟩
      exact ⟨finishAuthM5SendNoP_bounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB hRo' hRt',
        by unfold finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> exact hRoS,
        by unfold finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> exact hRtS⟩

theorem prepareAuthM5RecvOPKPrim_props {S : Setup} (checkAuth : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) {p : PreparedAuthM5Recv S}
    (hp : some p ∈ support (prepareAuthM5RecvOPKPrim checkAuth S k j o msg mst)) :
    p.hstDec.base = mst.hyb.base ∧
    p.tag.hstDec = p.hstDec ∧
    p.hstDec.recvKemRecs.length = mst.hyb.recvKemRecs.length + 1 ∧
    p.hstDec.initKemRecs = mst.hyb.initKemRecs ∧
    p.hstDec.idealSessions = mst.hyb.idealSessions ∧
    (match p.tag with | .opk _ _ _ _ _ _ ut _ _ => ut.length ≤ mst.hyb.base.seenKyberBaseKeys.length + 1
                      | .noOpk _ _ _ _ _ ut _ _ => ut.length ≤ mst.hyb.base.seenKyberBaseKeys.length + 1) := by
  unfold prepareAuthM5RecvOPKPrim at hp; dsimp only at hp
  split_ifs at hp
  all_goals try (rw [support_pure, Set.mem_singleton_iff] at hp; cases hp)
  rw [mem_support_bind_iff] at hp; rcases hp with ⟨koskOk, _, hp⟩
  split_ifs at hp
  · rw [support_pure, Set.mem_singleton_iff] at hp; cases hp
  · cases hP : mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) <;>
    cases hS : mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) <;>
    cases hO : mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) <;>
    simp only [hP, hS, hO] at hp
    all_goals try (rw [support_pure, Set.mem_singleton_iff] at hp; cases hp)
    split_ifs at hp
    · rw [support_pure, Set.mem_singleton_iff] at hp; cases hp
    · simp only [mem_support_bind_iff] at hp
      rcases hp with ⟨canon, _, canonEph, _, hp⟩
      split_ifs at hp
      · rw [support_pure, Set.mem_singleton_iff] at hp; cases hp
      · rw [mem_support_bind_iff] at hp; rcases hp with ⟨ss?, _, hp⟩
        cases ss? with
        | none => rw [support_pure, Set.mem_singleton_iff] at hp; cases hp
        | some ss =>
          simp only [mem_support_bind_iff] at hp
          rcases hp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, matched?, _, hp⟩
          cases matched? with
          | none =>
            simp only [pure_bind, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hp
            subst hp
            exact ⟨rfl, rfl, by simp, rfl, rfl, checkAndMarkKyberUsed_length_le _ _ _ _ _ (le_refl _)⟩
          | some _ =>
            simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hp
            rcases hp with ⟨_, _, _, _, _, _, rfl⟩
            exact ⟨rfl, rfl, by simp, rfl, rfl, checkAndMarkKyberUsed_length_le _ _ _ _ _ (le_refl _)⟩

theorem prepareAuthM5RecvNoOPKPrim_props {S : Setup} (checkAuth : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) {p : PreparedAuthM5Recv S}
    (hp : some p ∈ support (prepareAuthM5RecvNoOPKPrim checkAuth S k j l msg mst)) :
    p.hstDec.base = mst.hyb.base ∧
    p.tag.hstDec = p.hstDec ∧
    p.hstDec.recvKemRecs.length = mst.hyb.recvKemRecs.length + 1 ∧
    p.hstDec.initKemRecs = mst.hyb.initKemRecs ∧
    p.hstDec.idealSessions = mst.hyb.idealSessions ∧
    (match p.tag with | .opk _ _ _ _ _ _ ut _ _ => ut.length ≤ mst.hyb.base.seenKyberBaseKeys.length + 1
                      | .noOpk _ _ _ _ _ ut _ _ => ut.length ≤ mst.hyb.base.seenKyberBaseKeys.length + 1) := by
  unfold prepareAuthM5RecvNoOPKPrim at hp; dsimp only at hp
  split_ifs at hp
  all_goals try (rw [support_pure, Set.mem_singleton_iff] at hp; cases hp)
  rw [mem_support_bind_iff] at hp; rcases hp with ⟨koskOk, _, hp⟩
  split_ifs at hp
  · rw [support_pure, Set.mem_singleton_iff] at hp; cases hp
  · cases hP : mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) <;>
    cases hS : mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) <;>
    simp only [hP, hS] at hp
    all_goals try (rw [support_pure, Set.mem_singleton_iff] at hp; cases hp)
    simp only [mem_support_bind_iff] at hp
    rcases hp with ⟨canon, _, canonEph, _, hp⟩
    split_ifs at hp
    · rw [support_pure, Set.mem_singleton_iff] at hp; cases hp
    · rw [mem_support_bind_iff] at hp; rcases hp with ⟨ss?, _, hp⟩
      cases ss? with
      | none => rw [support_pure, Set.mem_singleton_iff] at hp; cases hp
      | some ss =>
        simp only [mem_support_bind_iff] at hp
        rcases hp with ⟨_, _, _, _, _, _, _, _, _, _, matched?, _, hp⟩
        cases matched? with
        | none =>
          simp only [pure_bind, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hp
          subst hp
          exact ⟨rfl, rfl, by simp, rfl, rfl, checkAndMarkKyberUsed_length_le _ _ _ _ _ (le_refl _)⟩
        | some _ =>
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hp
          rcases hp with ⟨_, _, _, _, _, _, rfl⟩
          exact ⟨rfl, rfl, by simp, rfl, rfl, checkAndMarkKyberUsed_length_le _ _ _ _ _ (le_refl _)⟩

theorem evalIdealRootCache_length_le {S : Setup} {n : ℕ}
    (irc : List ((SessionId S × Bytes) × (Bytes × Bytes))) (sid : SessionId S) (dh : Bytes)
    (hLen : irc.length ≤ n) {p : (Bytes × Bytes) × List ((SessionId S × Bytes) × (Bytes × Bytes))}
    (hp : p ∈ support (evalIdealRootCache irc sid dh)) :
    p.2.length ≤ n + 1 := by
  unfold evalIdealRootCache at hp
  cases hF : irc.find? (fun (k, _) => k == (sid, dh)) with
  | some q =>
    rw [hF, support_pure, Set.mem_singleton_iff] at hp; subst hp; dsimp only; omega
  | none =>
    rw [hF] at hp
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
    rcases hp with ⟨_, _, _, _, rfl⟩; simp; omega

theorem evalMkSaltCache_length_le {S : Setup} {n : ℕ}
    (mkc : List ((SessionId S × List.Vector UInt8 32) × MessageKeys))
    (sid : SessionId S) (salt : List.Vector UInt8 32) (hLen : mkc.length ≤ n)
    {p : MessageKeys × List ((SessionId S × List.Vector UInt8 32) × MessageKeys)}
    (hp : p ∈ support (evalMkSaltCache mkc sid salt)) :
    p.2.length ≤ n + 1 := by
  unfold evalMkSaltCache at hp
  cases hF : mkc.find? (fun (k, _) => k == (sid, salt)) with
  | some q =>
    rw [hF, support_pure, Set.mem_singleton_iff] at hp; subst hp; dsimp only; omega
  | none =>
    rw [hF] at hp
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
    rcases hp with ⟨_, _, rfl⟩; simp; omega

theorem evalAuthM5RecvScheduleG3_7Prim_bounded {S : Setup} {nOn nRo nRoot : ℕ}
    (mst : AuthM5State S) (p : PreparedAuthM5Recv S)
    (hB : AuthM5ListsBounded nOn nRo nRoot mst)
    {r : AuthM5RecvScheduleRes S}
    (hr : r ∈ support (evalAuthM5RecvScheduleG3_7Prim mst p)) :
    CacheStepAtMostOne mst.hyb.base.roCache r.2.1 ∧
    CacheStepAtMostOne mst.hyb.base.rootRoCache r.2.2.1 ∧
    r.2.2.2.1.length ≤ nOn + 1 ∧ r.2.2.2.2.length ≤ nOn + 1 := by
  have hTail : ∀ drKey rk1 mkSeed ck1_1 ad pqMsg aeadCt rc' rrc' irc' mkc'
      {res : AuthM5RecvScheduleRes S},
      res ∈ support (finishRecvScheduleG3_7TailPrim drKey rk1 mkSeed ck1_1 ad pqMsg aeadCt
        rc' rrc' irc' mkc') →
      res.2 = (rc', rrc', irc', mkc') := by
    intro drKey rk1 mkSeed ck1_1 ad pqMsg aeadCt rc' rrc' irc' mkc' res hres
    unfold finishRecvScheduleG3_7TailPrim at hres
    rw [mem_support_bind_iff] at hres; rcases hres with ⟨sp?, _, hres⟩
    cases sp? with
    | none => rw [support_pure, Set.mem_singleton_iff] at hres; subst hres; rfl
    | some sp =>
      simp only [mem_support_bind_iff] at hres; rcases hres with ⟨_, _, pt?, _, hres⟩
      cases pt? <;> (rw [support_pure, Set.mem_singleton_iff] at hres; subst hres; rfl)
  unfold evalAuthM5RecvScheduleG3_7Prim at hr; dsimp only at hr
  cases hM : p.matchedSess? with
  | some s =>
    rw [hM] at hr; dsimp only at hr
    split_ifs at hr
    · have h2 := hTail _ _ _ _ _ _ _ _ _ _ _ hr
      rw [h2]; exact ⟨Or.inl rfl, Or.inl rfl, Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le⟩
    · simp only [mem_support_bind_iff] at hr
      rcases hr with ⟨rIrc, hrIrc, _, _, _, _, hres⟩
      have h2 := hTail _ _ _ _ _ _ _ _ _ _ _ hres
      rw [h2]
      refine ⟨Or.inl rfl, Or.inl rfl, ?_, Nat.le_succ_of_le hB.mkc_le⟩
      exact evalIdealRootCache_length_le _ _ _ hB.irc_le (mem_support_simulateQ _ _ hrIrc)
  | none =>
    rw [hM] at hr; dsimp only at hr
    simp only [mem_support_bind_iff] at hr
    rcases hr with ⟨rDr, hrDr, rRk, hrRk, _, _, _, _, hres⟩
    have h2 := hTail _ _ _ _ _ _ _ _ _ _ _ hres
    rw [h2]
    exact ⟨evalHkdfRoPure_cacheStep _ _ (mem_support_simulateQ _ _ hrDr),
      evalRootKdfRoPure_cacheStep _ _ _ (mem_support_simulateQ _ _ hrRk),
      Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le⟩

private theorem consumeFirstMPrim_length_le {α : Type} (p : α → OracleComp PrimBaseSpec Bool)
    (upd : α → α) : ∀ (xs : List α) {r : Bool × List α},
    r ∈ support (consumeFirstMPrim p upd xs) → r.2.length = xs.length
  | [], r, hr => by simp [consumeFirstMPrim] at hr; subst hr; rfl
  | x :: xs, r, hr => by
    unfold consumeFirstMPrim at hr
    rw [mem_support_bind_iff] at hr; rcases hr with ⟨b, _, hr⟩
    cases b with
    | true => simp at hr; subst hr; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hr
      rw [mem_support_bind_iff] at hr; rcases hr with ⟨q, hq, hr⟩
      rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
      simp [consumeFirstMPrim_length_le p upd xs hq]

theorem authM5RecvTag_finishPrim_bounded {S : Setup} (checkAuth : Bool) {nOn nRo nRoot : ℕ}
    (mst : AuthM5State S) (tag : AuthM5RecvTag S)
    (res? : Option (DRKey × Bytes × Bytes × Bytes))
    (rc' : List (Bytes × DRKey)) (rrc' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (irc' : List ((SessionId S × Bytes) × (Bytes × Bytes)))
    (mkc' : List ((SessionId S × List.Vector UInt8 32) × MessageKeys))
    (hB : AuthM5ListsBounded nOn nRo nRoot mst)
    (hBase : tag.hstDec.base = mst.hyb.base)
    (hRecvR : tag.hstDec.recvKemRecs.length ≤ nOn + 1)
    (hInitR : tag.hstDec.initKemRecs.length ≤ nOn + 1)
    (hIdeal : tag.hstDec.idealSessions.length ≤ nOn + 1)
    (hUt : match tag with | .opk _ _ _ _ _ _ ut _ _ => ut.length ≤ nOn + 1
                          | .noOpk _ _ _ _ _ ut _ _ => ut.length ≤ nOn + 1)
    (hRoS : CacheStepAtMostOne mst.hyb.base.roCache rc')
    (hRtS : CacheStepAtMostOne mst.hyb.base.rootRoCache rrc')
    (hIrc' : irc'.length ≤ nOn + 1) (hMkc' : mkc'.length ≤ nOn + 1)
    {out : AuthResponse × AuthM5State S}
    (hout : out ∈ support (tag.finishPrim checkAuth (res?, rc', rrc', irc', mkc'))) :
    AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) out.2 ∧
    CacheStepAtMostOne mst.hyb.base.roCache out.2.hyb.base.roCache ∧
    CacheStepAtMostOne mst.hyb.base.rootRoCache out.2.hyb.base.rootRoCache := by
  have hRo' : rc'.length ≤ nRo + 1 := Nat.le_trans hRoS.length_le (Nat.add_le_add_right hB.roCache_le 1)
  have hRt' : rrc'.length ≤ nRoot + 1 := Nat.le_trans hRtS.length_le (Nat.add_le_add_right hB.rootRoCache_le 1)
  have hBaseM := hB.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _)
  have hMk (hstDec : AuthHybridState S)
      (hBd : hstDec.base = mst.hyb.base)
      (hRR : hstDec.recvKemRecs.length ≤ nOn + 1) (hIR : hstDec.initKemRecs.length ≤ nOn + 1)
      (hId : hstDec.idealSessions.length ≤ nOn + 1)
      (won : Bool) (opks : List ((ℕ × ℕ × ℕ) × OpkEntry))
      (uO uN : List (ℕ × ℕ × ℕ)) (seen : List (ℕ × UInt32 × UInt32 × Bytes))
      (sO : List SentOPKEvent) (sN : List SentNoOPKEvent)
      (rO : List RecvdOPKEvent) (rN : List RecvdNoOPKEvent)
      (hO : opks.length ≤ nOn + 1) (hUO : uO.length ≤ nOn + 1) (hUN : uN.length ≤ nOn + 1)
      (hUK : seen.length ≤ nOn + 1) (hSO : sO.length ≤ nOn + 1) (hSN : sN.length ≤ nOn + 1) :
      AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1)
        { hyb := { hstDec with base := { hstDec.base with
            hasWonAuth := won, opkEntries := opks, usedRecvOPK := uO, usedRecvNoOPK := uN,
            seenKyberBaseKeys := seen, sentOPKEvents := sO, sentNoOPKEvents := sN,
            recvdOPKEvents := rO, recvdNoOPKEvents := rN, roCache := rc', rootRoCache := rrc' } },
          idealRootCache := irc', mkSaltCache := mkc' } ∧
      CacheStepAtMostOne mst.hyb.base.roCache rc' ∧
      CacheStepAtMostOne mst.hyb.base.rootRoCache rrc' :=
    ⟨⟨hBd ▸ hBaseM.principals_le, hBd ▸ hBaseM.spkBundles_le, hO, hBd ▸ hBaseM.sessions_le,
      hBd ▸ hBaseM.usedSendSessions_le, hUO, hUN, hUK, hBd ▸ hBaseM.advKeys_le, hIR, hRR,
      hSO, hSN, hId, hIrc', hMkc', hRo', hRt'⟩, hRoS, hRtS⟩
  cases tag with
  | opk k j o kE bE oE ut msg hstDec =>
    dsimp only [AuthM5RecvTag.hstDec] at hBase hRecvR hInitR hIdeal hUt
    unfold AuthM5RecvTag.finishPrim at hout; dsimp only at hout
    have hOpkM : (hstDec.base.opkEntries.map (fun (idx, e) =>
        if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))).length ≤ nOn + 1 := by
      simpa [List.length_map, hBase] using hBaseM.opkEntries_le
    have hUO' : ((k.val, j.val, o.val) :: hstDec.base.usedRecvOPK).length ≤ nOn + 1 := by
      simpa [hBase] using Nat.succ_le_succ hB.usedRecvOPK_le
    cases res? with
    | none =>
      rw [support_pure, Set.mem_singleton_iff] at hout; subst hout
      exact hMk hstDec hBase hRecvR hInitR hIdeal _ _ _ _ _ _ _ _ _
        (hBase ▸ hBaseM.opkEntries_le) (hBase ▸ hBaseM.usedRecvOPK_le) (hBase ▸ hBaseM.usedRecvNoOPK_le)
        (hBase ▸ hBaseM.usedKyberTriples_le) (hBase ▸ hBaseM.sentOPKEvents_le) (hBase ▸ hBaseM.sentNoOPKEvents_le)
    | some tup =>
      rcases tup with ⟨drKey, rk1, ck1_1, pt⟩
      rw [mem_support_bind_iff] at hout; rcases hout with ⟨sender?, _, hout⟩
      cases sender? with
      | none =>
        rw [support_pure, Set.mem_singleton_iff] at hout; subst hout
        exact hMk hstDec hBase hRecvR hInitR hIdeal _ _ _ _ _ _ _ _ _
          hOpkM hUO' (hBase ▸ hBaseM.usedRecvNoOPK_le) hUt
          (hBase ▸ hBaseM.sentOPKEvents_le) (hBase ▸ hBaseM.sentNoOPKEvents_le)
      | some sp =>
        rcases sp with ⟨_, sE⟩; dsimp only at hout; split_ifs at hout
        · rw [mem_support_bind_iff] at hout; rcases hout with ⟨mp, hmp, hout⟩
          rw [support_pure, Set.mem_singleton_iff] at hout; subst hout
          have hLenS : mp.2.length ≤ nOn + 1 := by
            rw [consumeFirstMPrim_length_le _ _ _ hmp, List.length_take, hBase]
            exact Nat.le_trans (Nat.min_le_right _ _) hBaseM.sentOPKEvents_le
          exact hMk hstDec hBase hRecvR hInitR hIdeal _ _ _ _ _ _ _ _ _
            hOpkM hUO' (hBase ▸ hBaseM.usedRecvNoOPK_le) hUt hLenS (hBase ▸ hBaseM.sentNoOPKEvents_le)
        · rw [support_pure, Set.mem_singleton_iff] at hout; subst hout
          exact hMk hstDec hBase hRecvR hInitR hIdeal _ _ _ _ _ _ _ _ _
            hOpkM hUO' (hBase ▸ hBaseM.usedRecvNoOPK_le) hUt
            (hBase ▸ hBaseM.sentOPKEvents_le) (hBase ▸ hBaseM.sentNoOPKEvents_le)
  | noOpk k j l kE bE ut msg hstDec =>
    dsimp only [AuthM5RecvTag.hstDec] at hBase hRecvR hInitR hIdeal hUt
    unfold AuthM5RecvTag.finishPrim at hout; dsimp only at hout
    have hUN' : ((k.val, j.val, l.val) :: hstDec.base.usedRecvNoOPK).length ≤ nOn + 1 := by
      simpa [hBase] using Nat.succ_le_succ hB.usedRecvNoOPK_le
    cases res? with
    | none =>
      rw [support_pure, Set.mem_singleton_iff] at hout; subst hout
      exact hMk hstDec hBase hRecvR hInitR hIdeal _ _ _ _ _ _ _ _ _
        (hBase ▸ hBaseM.opkEntries_le) (hBase ▸ hBaseM.usedRecvOPK_le) (hBase ▸ hBaseM.usedRecvNoOPK_le)
        (hBase ▸ hBaseM.usedKyberTriples_le) (hBase ▸ hBaseM.sentOPKEvents_le) (hBase ▸ hBaseM.sentNoOPKEvents_le)
    | some tup =>
      rcases tup with ⟨drKey, rk1, ck1_1, pt⟩
      rw [mem_support_bind_iff] at hout; rcases hout with ⟨sender?, _, hout⟩
      cases sender? with
      | none =>
        rw [support_pure, Set.mem_singleton_iff] at hout; subst hout
        exact hMk hstDec hBase hRecvR hInitR hIdeal _ _ _ _ _ _ _ _ _
          (hBase ▸ hBaseM.opkEntries_le) (hBase ▸ hBaseM.usedRecvOPK_le) hUN' hUt
          (hBase ▸ hBaseM.sentOPKEvents_le) (hBase ▸ hBaseM.sentNoOPKEvents_le)
      | some sp =>
        rcases sp with ⟨_, sE⟩; dsimp only at hout; split_ifs at hout
        · rw [mem_support_bind_iff] at hout; rcases hout with ⟨mp, hmp, hout⟩
          rw [support_pure, Set.mem_singleton_iff] at hout; subst hout
          have hLenS : mp.2.length ≤ nOn + 1 := by
            rw [consumeFirstMPrim_length_le _ _ _ hmp, List.length_take, hBase]
            exact Nat.le_trans (Nat.min_le_right _ _) hBaseM.sentNoOPKEvents_le
          exact hMk hstDec hBase hRecvR hInitR hIdeal _ _ _ _ _ _ _ _ _
            (hBase ▸ hBaseM.opkEntries_le) (hBase ▸ hBaseM.usedRecvOPK_le) hUN' hUt
            (hBase ▸ hBaseM.sentOPKEvents_le) hLenS
        · rw [support_pure, Set.mem_singleton_iff] at hout; subst hout
          exact hMk hstDec hBase hRecvR hInitR hIdeal _ _ _ _ _ _ _ _ _
            (hBase ▸ hBaseM.opkEntries_le) (hBase ▸ hBaseM.usedRecvOPK_le) hUN' hUt
            (hBase ▸ hBaseM.sentOPKEvents_le) (hBase ▸ hBaseM.sentNoOPKEvents_le)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim
