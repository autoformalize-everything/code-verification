/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain1 -- proof-setup: allow-public-import relocTransducer1BitsCoinTight appears in public hop2-tight chain theorems
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessionRedsPhaseSpecs, TopPrologue, CoinTopEnv, SessAmbAdvSem, SessCoinTopSem appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynSessionSlices -- proof-setup: allow-public-import DynSessionChainInLeafClasses, dynSessionMapsAt, SessMixMapsPurePreds, SessMapsPurePreds appear in public #61/#67 chain theorems
public import Computational.Proofs.WordRAM.Session.SessChainGuardBridge -- proof-setup: allow-public-import AmbEnvLiftWords, AmbPrimWords, CoinTopEnvLiftWords, guardChainB0, guardQLenMax, guardQWordsMax, s0OfId, s0OfSum appear in public GuardedChainHooks
public import Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard -- proof-setup: allow-public-import CompGuardBudget, GuardClass0Spec, GuardKind, GuardedCoinLeafWitness, GuardedOracleLeafWitness appear in public GuardedChainHooks
public import Computational.Proofs.WordRAM.Session.TightAdviceBudget -- proof-setup: allow-public-import SessChainBudget, SessRedsStaticCapsAt, red1Bits appear in public budget-parametric chain theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy -- proof-setup: allow-public-import StageRelocPolicy, SessRelocBudget, SessRedsRelocCapsAt appear in public policy-parametric chain theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceCoinTight -- proof-setup: allow-public-import withZeroHop2Prg appears in public hop2-tight chain theorems
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Session.AutoSessBankedChain
import Computational.Proofs.WordRAM.Session.PrependIdsSlotCompile
import Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch

/-!
# Full 8-Hop Banked Native Session Chain Linker & `#61` / `#67` Assemblers (`BankedSessionChain`)

**Not trusted.** Assembles the `8`-hop banked native `OracleWordRAM` Session chain linker over
banks `4..11` (Bank-`0..3` external/Stage-2 adversary, Banks `12..13` `PrimHub`, Bank-`14` `32`
shared slots), unifying `#61 SESS-CHAIN-1` (`DynSessionChainInLeafClasses`, L2) and `#67 COMP-SESS-1`
(`SessMixMapsPurePreds`, L3/Main): `§1` geometry/context converters, `§2` `SessionChainEnv` +
`GuardedChainHooks`, `§3` inductive `8`-hop engine, and `§4` L2 / `#61` bridges.
-/

public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open PRGScheme (PRGAdversary)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.RFC7748 (X25519Pt)
open CryptoGames.SM (MakesAtMostQueries)
open CryptoVerification.E2E (Bytes SessAdv SessionMaps fsRatchetCostBudgetN
  prefixAdvAvg prefixPrfAvg prefixPrgAvg ratchetCostBudgetN ratchetFsAdapterBudgetN
  spkHopBudgetN spkLeakRedUBudgetN spkSwapHybridCount)
open CryptoVerification.E2E.Abstract (MultiSlotWireGA SessAdvA SessGA
  SessOracleAdvRAMWithin SessPrgAdvRAMWithin SessPrimBundle SessionGroupAndKemOK
  ckaAnsBudget fsQA fsRatchetCostBudgetA multiSlotWireAnsBudget prngAnsBudget
  ptPrfAnsBudget ratchetCostBudgetA ratchetFsAdapterBudgetA saltPrfAnsBudget sessGameAnsBudget
  sessPrimAnsBudget sessionAdviceBudget sessionAnsSlack sessionCostSum sessionDescH
  sessionGameAnsBound sessionIOBound sessionPrimCap sessionTimeH simSessAdv simSessCoin)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG PrefixCtx PrngG PtPrfG SaltPrfG
  SessG SessPrimArgs SessionRAMReds SlotG WireG advWire advWire2 coinWire coinWire2 fsQ gameOf
  runAdv runAdv2 runCoin runCoin2 sessionWireMin)
open CryptoVerification.E2E.RefuseB0 (refuseCorrB0)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec Fits GameAdvRAMWithinAt LawfulBitCodec
  OracleRAMTransducer OracleRangeCodec RAMCfg RAMMacros RAMPhaseCanonQueriesWhere
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt
  TargetRAMWithin TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum eqOnAnsAt
  evalOracleRAM natFieldBits packBits ramInstrBits ramInstrPreCost ramLinkFactor ramLoad
  ramProgramBits ramQueryPreOK ramRunPhase ramRunWithin ramStep ramStepWithin ramWireMax
  restrictAnsAt specAnsAt stepFuel supportAnsAt unpackWords wordsFor writeWords)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_unit_length)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (sessPrimImpl_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain1 (
  relocTransducer1BitsCoinTight)
open Computational.Proofs.WordRAM.Session.TightAdviceCoinTight (closeCoin1Tight
  dummyEmptyRed1_coinCap guardCloseCoin1Tight relocTransducer1BitsCoinTight_le_coinCap
  withZeroHop2Prg)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (SessMixMapsPurePreds)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_sessG_domain
  lawful_sessPrimDomain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom InitBelow bankSz ctxSlotAddr
  embStage immCapC liftGameToPrim primEnv_l2Adv rChain simulateQ_simPrimAdv_liftGameToPrim
  slotBase)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (CoinTopEnv SubMatchesSkel SubSkel
  TopPrologue advSubWeakenInit ambCoinEval1 ambCoinEval2 capInrChal closeAdvSub closeCoin1
  closeCoin2 coinPhaseCost coinTopEnv_l2 ctxExtendedInitP0 emptyBank0InitP0
  eqOnAnsAt_simPrimAdv_of_short eq_simPrimCoin_of_eqOnAnsAt isQueryBoundP_mono_pred
  isQueryBoundP_restrictAnsAt l2AdvPrologue l2CoinPrologue ramPhaseHaltsStepAt_mono
  shortAnsNonemptyAt_sessPrim shortAnsNonemptyAt_sum skelOfAdvSub subMatchesSkel_self
  targetRAMWithin_mono topChalStepCost topSlot28)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere AmbEnvLiftSupp PhaseQSpec
  StageInSmall Step1Spec Step2Spec advSubToWhere ambEnvLiftSupp_l2Adv ambEnvLiftSupp_l2Coin
  passAInCodeLen relocCallUnit_stage_length stageInCodeLen stagePhaseCost stageUnitLen
  stageUnitLen2_le_desc step1AdvSub step1CodeLen step1RawBridgeOff step2AdvSubCore
  step2AdvSubShared step2CodeLen step2RawBridgeOff)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AmbEnv IsSavedMemBelow PassAInMode
  StageInFits StageInMode advSubOfGameAdvAt ambEnv_l2Adv passAInStepBound stageInBits
  stageInStepBound upGQSlot)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ShortAnsNonemptyAt clsPredOne
  clsPredTwoSum fA linkRegs packBits_length packBits_nil ramInstrBits_ge_six regALen regAOut
  regAPtr regRetIdx regSrcB regTmp1 supportAnsAt_subset_support unpackWords_congr wordsFor_le_self
  wordsFor_mono)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (isQueryBoundP_mono_nat liftPred
  natFieldBits_le_of_lt_pow)
open Computational.Proofs.WordRAM.Link.TransducerCompose (relocCallUnit_length_le_linear simPrimAdv
  simPrimCoin)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux
  compileAdvUnit compileAdvUnit_length_le)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (SessLeafPreds SessMapsPurePreds
  prefixAdvAvg_pure prefixPrfAvg_pure prefixPrgAvg_pure)
open Computational.Proofs.WordRAM.Session.AbstractBridge (sessAbstractLeafPredsEqOn)
open Computational.Proofs.WordRAM.Session.AutoSessBankedChain (SessMixDriver
  chainCloseAdv_time_le chainCloseCoin1_time_le chainCloseCoin2_time_le chainStep1_timeStep_le
  chainStep2_timeStep_le chainTime_add_step le_bufBound_of_le_768 q_lt_pow64_and_immCapC
  refuseStep_time_le_gen sessMixMapsPurePreds_gen_at stage_timeBank_and_wTime_gen wordsFor_512_le_8)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (AdvPhaseOK FalseAnsGame GameAnsOK
  SessAdv1Spec SessAdv2Spec SessAdvUnitSpec SessAmbAdvSem SessCoin1Spec SessCoin2Spec SessCoinTopSem
  SessionRedsPhaseSpecs coin1_isQueryBoundP_restrictAnsAt coin1_sim_eq_runCoin
  coin2_isQueryBoundP_restrictAnsAt coin2_sim_eq_runCoin2 encode_prefixCtx_length eqOnHonest
  eqOnHonest_of_eqOnAnsAt eqOnAnsAt_simPrimAdv_capInrChal_of_isQueryBoundP phaseStep_budgets
  phaseTime_bank_and_mul refuseCorrB0_sim_eqOnHonest_at refuseCorrB0_step1Spec_at sessAllPrimCap
  sessAmbAdvSem_l2Adv sessCoin1Spec_to_coin1Spec sessCoin2Spec_to_coin2Spec sessCoinTopSem_l2
  sessFig8AnsCap sessFig8DFAnsCap sessFig8DFQPred sessFig8QPred sessPhaseTimeMulti
  sessPhaseTimePrg2 sessPhaseTimeStd sessQueryMaxF8 sessQueryMaxPtPrf sessRefuseCtCap sessSlotAnsCap sites_lt_two_pow
  StageStepFuelLe step1_isQueryBoundP_restrictAnsAt step1_sim_eqOnAnsAt_runAdv
  step2Shared_isQueryBoundP_restrictAnsAt step2Shared_sim_eqOnAnsAt_runAdv2 tighten1 tighten2)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynHop2PrfRedKTier1 dynHop2PrgRedKTier1)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8XS dynSessionRAMReds)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSessionMapsAt)
open Computational.Proofs.WordRAM.Session.DynSessionSlices (DynSessionChainInLeafClasses)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq)
open Computational.Proofs.WordRAM.Session.PrependIdsSlotCompile (allGameQueriesShortOn_of_sub_eq
  prependIdsSlotParams_boundsOK prependIdsSlot_sessAdv1Spec runAdv_prependIdsSlot_eqOnAnsAt)
open Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile (RefuseParams SessHonestAns
  refuseCorrB0Transducer refuseCorrB0Transducer_descBits_lt)
open Computational.Proofs.WordRAM.Session.SessChainGuardBridge (AmbEnvLiftWords AmbPrimWords
  CoinTopEnvLiftWords ambEnvLiftWords_l2Adv ambEnvLiftWords_l2Coin ambPrimWords_capInrChal
  ambPrimWords_liftGameToPrim ambPrimWords_mono chainGuard_fits_and_slack_le
  coin1_ambPrimWords_restrictAnsAt coin2_ambPrimWords_restrictAnsAt coinTopEnvLiftWords_l2
  compGuardBudget_of_ambPrimWords_adv compGuardBudget_of_ambPrimWords_coin compressAdvProg_spec
  compressRAMProgram guardChainB0 guardQLenMax guardQWordsMax s0OfId s0OfSum
  sessAdv1Spec_antitone_bPrim sessCoin1Spec_antitone_bPrim sessPrimAllCapBudget_le_specsAllCap
  sessionRedsPhaseSpecs_to_allCapBudget step1_ambPrimWords_restrictAnsAt
  step2Shared_ambPrimWords_restrictAnsAt)
open Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch (sessPrimAllCapBudget
  sessPrimImpl_shortAnsAt_allCapBudget shortAnsNonemptyAt_sessPrimAllCapBudget)
open Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard (CompGuardBudget GuardClass0Spec
  GuardKind GuardedCoinLeafWitness GuardedOracleLeafWitness abortOnceCost compGuardBudget_mono
  guardClass0Spec_l2Adv guardClass0Spec_l2Coin guardCloseAdvSub guardCloseCoin2
  isScannedL2Adv isScannedL2Coin l2_guardCoinLeaf_close l2_guardOracleLeaf_close)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim (mkSpkSessBaseParamsSpqr
  mkSpkSessCoinParamsSpqr)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (red1Bits red1Len red2Bits red2Len)
open Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy (Red1RelocCap
  Red2CoinCap Red2RelocCap SessRelocBudget SessRedsRelocCapsAt StageRelocPolicy
  refuseCorrB0Transducer_len_eq)
open ReductionDsl (extractPtPrfBaseIface)

namespace Computational.Proofs.WordRAM.Session.BankedSessionChain

/-! ## §1. Bank-`14` Slot Geometry, `ShortAnsNonemptyAt` / Sigma Helpers, & Context Converters -/

section GeometryAndHelpers

/-- `ShortAnsNonemptyAt` for any `FalseAnsGame G` whose answer budget is `≥ 1` everywhere. -/
theorem shortAnsNonemptyAt_of_falseAnsGame {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)] [OracleRangeCodec G]
    [FalseAnsGame G] {ansG : G.Domain → ℕ} (hPos : ∀ gq, 1 ≤ ansG gq) :
    ShortAnsNonemptyAt G ansG :=
  AutoSessBankedChain.shortAnsNonemptyAt_of_falseAnsGame G hPos

theorem shortAnsNonemptyAt_ckaG {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) :
    ShortAnsNonemptyAt (CkaG Pt) ckaAnsBudget :=
  AutoSessBankedChain.shortAnsNonemptyAt_ckaG hPt

theorem shortAnsNonemptyAt_prngG {Pt : Type} [BitCodec Pt] [Inhabited Pt] :
    ShortAnsNonemptyAt (PrngG Pt) prngAnsBudget :=
  AutoSessBankedChain.shortAnsNonemptyAt_prngG

theorem shortAnsNonemptyAt_saltPrfG :
    ShortAnsNonemptyAt SaltPrfG saltPrfAnsBudget :=
  AutoSessBankedChain.shortAnsNonemptyAt_saltPrfG

theorem shortAnsNonemptyAt_ptPrfG {Pt : Type} [BitCodec Pt] :
    ShortAnsNonemptyAt (PtPrfG Pt) ptPrfAnsBudget :=
  AutoSessBankedChain.shortAnsNonemptyAt_ptPrfG

theorem sigmaAppend_ckaG {Pt : Type} [BitCodec Pt] :
    ∀ (wq : (CkaG Pt).Domain) (a : (CkaG Pt).Range wq),
      ∃ bs, BitCodec.encode (⟨wq, a⟩ : Σ q', (CkaG Pt).Range q') = BitCodec.encode wq ++ bs :=
  AutoSessBankedChain.sigmaAppend_ckaG

theorem sigmaAppend_prngG {Pt : Type} [BitCodec Pt] :
    ∀ (wq : (PrngG Pt).Domain) (a : (PrngG Pt).Range wq),
      ∃ bs, BitCodec.encode (⟨wq, a⟩ : Σ q', (PrngG Pt).Range q') = BitCodec.encode wq ++ bs :=
  AutoSessBankedChain.sigmaAppend_prngG

theorem sigmaAppend_saltPrfG :
    ∀ (wq : SaltPrfG.Domain) (a : SaltPrfG.Range wq),
      ∃ bs, BitCodec.encode (⟨wq, a⟩ : Σ q', SaltPrfG.Range q') = BitCodec.encode wq ++ bs :=
  AutoSessBankedChain.sigmaAppend_saltPrfG

theorem sigmaAppend_wireG (ℓ : ℕ) :
    ∀ (wq : (WireG ℓ).Domain) (a : (WireG ℓ).Range wq),
      ∃ bs, BitCodec.encode (⟨wq, a⟩ : Σ q', (WireG ℓ).Range q') = BitCodec.encode wq ++ bs :=
  AutoSessBankedChain.sigmaAppend_wireG ℓ

theorem sigmaAppend_ptPrfG {Pt : Type} [BitCodec Pt] :
    ∀ (wq : (PtPrfG Pt).Domain) (a : (PtPrfG Pt).Range wq),
      ∃ bs, BitCodec.encode (⟨wq, a⟩ : Σ q', (PtPrfG Pt).Range q') = BitCodec.encode wq ++ bs :=
  AutoSessBankedChain.sigmaAppend_ptPrfG

/-- Syntactic `.inr (.inr _)` query bound transfers directly across `simulateQ (simPrimAdv impl W)`
because `simPrimAdv` maps `.inl _` and `.inr (.inl _)` to coin-only `ProbComp` computations. -/
theorem isQueryBoundP_simPrimAdv_inr {ιA ιW : Type} {Prim_amb : OracleSpec.{0, 0} ιA}
    {W : OracleSpec.{0, 0} ιW} (impl : QueryImpl Prim_amb ProbComp) {α : Type}
    {X : OracleComp (unifSpec + (Prim_amb + W)) α} {m : ℕ}
    (h : IsQueryBoundP X (fun q => q matches .inr (.inr _)) m) :
    IsQueryBoundP (simulateQ (simPrimAdv impl W) X) (fun q => q.isRight = true) m := by
  have hLift : ∀ {β : Type} (Y : ProbComp β) {k : β → OracleComp (unifSpec + W) α} {c : ℕ},
      (∀ b, IsQueryBoundP (k b) (fun q => q.isRight = true) c) →
      IsQueryBoundP ((liftM Y : OracleComp (unifSpec + W) β) >>= k)
        (fun q => q.isRight = true) c := by
    intro β Y
    induction Y using OracleComp.inductionOn with
    | pure b =>
        intro k c hk
        simpa using hk b
    | query_bind u my ihy =>
        intro k c hk
        change IsQueryBoundP
          (((OracleSpec.query (spec := unifSpec + W) (.inl u) :
              OracleComp (unifSpec + W) (Fin (u + 1))) >>=
            fun v => (liftM (my v) : OracleComp (unifSpec + W) β)) >>= k)
          (fun q => q.isRight = true) c
        rw [bind_assoc, isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp), fun v => ihy v hk⟩
  induction X using OracleComp.inductionOn generalizing m with
  | pure _ => simp
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      rcases q with u | (pq | wq)
      · simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv]
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp), fun v => ih v (by simpa using h.2 v)⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv]
        exact hLift (impl pq) fun a => ih a (by simpa using h.2 a)
      · have hm : 0 < m := h.1.resolve_left (by simp)
        simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv]
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inr hm, fun a => ih a (by simpa using h.2 a)⟩

/-- Dynamic Bank-`14` slot capacity (in `w`-bit words) covering all intermediate and leaf Session
game query/answer buffers across `64 ≤ w ≤ 192` and unbounded `n`. -/
@[expose] def sessionChainSlotWords (w ℓ q nIO : ℕ) : ℕ :=
  wordsFor w (8 * nIO + 256 * ℓ + 2 ^ 29 * (q + 3)) + 16

/-- Post-link time slack reserved for `SC4`'s `PrimCapGuard` (`sessAllPrimCap ℓ → sessPrimAnsBudget ℓ`). -/
@[expose] def sessGuardTimeSlack (ℓ qep qInst n : ℕ) : ℕ :=
  16384 * sessionCostSum ℓ qep qInst +
    150 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) + 2 ^ 21

/-- Post-link description-bits slack reserved for `SC4`'s `PrimCapGuard`. -/
@[expose] def sessGuardDescSlack : ℕ := 2 ^ 21

/-- `sessionCostSum ℓ qep q` simultaneously dominates `102405120 * (q + 3) ^ 2` AND
`323989504 * (q + 3)` across its disjoint `ratchetCostBudgetA`, `ratchetFsAdapterBudgetA`,
and `fsRatchetCostBudgetA` summands (`maxForwardJumps = 25000`). -/
theorem sessionCostSum_ge_quad_and_lin (ℓ qep q : ℕ) :
    102405120 * (q + 3) ^ 2 + 323989504 * (q + 3) ≤ sessionCostSum ℓ qep q :=
  AutoSessBankedChain.sessionCostSum_ge_quad_and_lin ℓ qep q

/-- `sessionCostSum ℓ qep q` dominates `102404096 * (q + 3) ^ 2`. -/
theorem sessionCostSum_ge_quad (ℓ qep q : ℕ) :
    102404096 * (q + 3) ^ 2 ≤ sessionCostSum ℓ qep q :=
  AutoSessBankedChain.sessionCostSum_ge_quad ℓ qep q

/-- Explicit additive lower bound on `sessionTimeH ℓ qep qInst T_base n` separating `T_base`,
`1572864 * sessionCostSum ℓ qep qInst`, and `16384 * (qInst + 3) * (nIO + 1)`. -/
theorem sessionTimeH_ge_parts (ℓ qep qInst T_base n : ℕ) :
    T_base + 1572864 * sessionCostSum ℓ qep qInst +
      16384 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) + 8192 ≤
      sessionTimeH ℓ qep qInst T_base n :=
  AutoSessBankedChain.sessionTimeH_ge_parts ℓ qep qInst T_base n

/-- Universal Bank-`14` geometry, bank/width ceilings, and buffer-fit helper derived directly from
`RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_base n) (sessionIOBound ℓ qep n)` with **zero**
`n ≤ ramWireMax` restriction. -/
private theorem sessionTimeH_quad_parts {w ℓ qep q qInst : ℕ}
    (hw64 : 64 ≤ w) (hqInst : q ≤ qInst) :
    2 ^ w = 16 * bankSz w ∧
    q + 3 ≤ (qInst + 3) ^ 2 ∧
    9 ≤ (qInst + 3) ^ 2 ∧
    161067716050944 * (qInst + 3) ^ 2 ≤ 1572864 * sessionCostSum ℓ qep qInst := by
  have hqS : q + 3 ≤ (qInst + 3) ^ 2 := by
    calc q + 3 ≤ qInst + 3 := by omega
      _ ≤ (qInst + 3) * (qInst + 3) := Nat.le_mul_self _
      _ = (qInst + 3) ^ 2 := (sq (qInst + 3)).symm
  have h9 : 9 ≤ (qInst + 3) ^ 2 :=
    (by norm_num : 9 = 3 ^ 2).trans_le (Nat.pow_le_pow_left (by omega) 2)
  have hTwoW : 2 ^ w = 16 * bankSz w := by
    unfold bankSz; rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← Nat.pow_add]; congr 1; omega
  have hQuad : 161067716050944 * (qInst + 3) ^ 2 ≤ 1572864 * sessionCostSum ℓ qep qInst := by
    rw [show 161067716050944 * (qInst + 3) ^ 2 = 1572864 * (102404096 * (qInst + 3) ^ 2) by ring]
    exact Nat.mul_le_mul_left _ (sessionCostSum_ge_quad ℓ qep qInst)
  exact ⟨hTwoW, hqS, h9, hQuad⟩

theorem sessionChainGeom_of_widthOK {w ℓ qep q qInst T_base n : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hqInst : q ≤ qInst)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_base n) (sessionIOBound ℓ qep n)) :
    let nIO := sessionIOBound ℓ qep n
    let T_H := sessionTimeH ℓ qep qInst T_base n
    let slotWords := sessionChainSlotWords w ℓ q nIO
    BankGeom w slotWords ∧
    T_H < bankSz w ∧
    w * T_H < 2 ^ w ∧
    (∀ L, L ≤ 8 * nIO + 256 * ℓ + 2 ^ 29 * (q + 3) →
      wordsFor w L ≤ slotWords ∧
      Fits w (L + 2) ∧
      1 + wordsFor w (L + 2) ≤ bankSz w) := by
  intro nIO T_H slotWords
  obtain ⟨hw64, hw192⟩ := hWin
  obtain ⟨hTwoW, hq1, h9, hQuad15⟩ := sessionTimeH_quad_parts (ℓ := ℓ) (qep := qep) hw64 hqInst
  have hAddrLt : (16 * T_H + nIO + 1) * (w + 1) < 2 ^ w :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) _) (Nat.pow_le_pow_right (by norm_num) hW)
  have h16w : 16 * T_H + w * T_H ≤ (16 * T_H + nIO + 1) * (w + 1) :=
    le_trans (by calc 16 * T_H + w * T_H = (16 + w) * T_H := by ring
      _ ≤ (16 * (w + 1)) * T_H := Nat.mul_le_mul_right T_H (by omega)
      _ = 16 * T_H * (w + 1) := by ring) (Nat.mul_le_mul_right (w + 1) (by omega))
  have hwTH : w * T_H < 2 ^ w := lt_of_le_of_lt (by omega) hAddrLt
  have hTH_bank : T_H < bankSz w := by omega
  have hParts := sessionTimeH_ge_parts ℓ qep qInst T_base n
  have hℓ1 : ℓ < 1000000 := by norm_num at hℓ; exact hℓ
  have hMaxL_lt_TH : 32 * (8 * nIO + 256 * ℓ + 536870912 * (q + 3) + 18) ≤ T_H := by
    have h1 : 32 * (8 * nIO) ≤ 16384 * ((qInst + 3) * (nIO + 1)) :=
      le_trans (by omega : 32 * (8 * nIO) ≤ 16384 * (3 * (nIO + 1)))
        (Nat.mul_le_mul_left 16384 (Nat.mul_le_mul_right (nIO + 1) (by omega)))
    have hℓ_bound : 8192 * ℓ + 576 ≤ 920000000 * (qInst + 3) ^ 2 :=
      le_trans (by omega : 8192 * ℓ + 576 ≤ 920000000 * 9) (Nat.mul_le_mul_left _ h9)
    have hq_le : 17179869184 * (q + 3) ≤ 17179869184 * (qInst + 3) ^ 2 := Nat.mul_le_mul_left _ hq1
    have h2 : 32 * (256 * ℓ + 536870912 * (q + 3) + 18) ≤ 1572864 * sessionCostSum ℓ qep qInst :=
      le_trans (by linarith : 32 * (256 * ℓ + 536870912 * (q + 3) + 18) ≤ 161067716050944 * (qInst + 3) ^ 2) hQuad15
    dsimp only [T_H, nIO] at *; linarith
  have hGeom : BankGeom w slotWords :=
    { hw_lo := hw64, hw_hi := hw192
      hSlot_lo := le_trans (by decide : 4 ≤ 16) (Nat.le_add_left 16 _)
      hSlot_fit := by
        dsimp only [slotWords]; unfold sessionChainSlotWords; rw [show (2 : ℕ) ^ 29 = 536870912 by norm_num]
        have hWFMax := wordsFor_le_self w (8 * nIO + 256 * ℓ + 536870912 * (q + 3))
        omega }
  refine ⟨hGeom, hTH_bank, hwTH, fun L hL => ?_⟩
  rw [show (2 : ℕ) ^ 29 = 536870912 by norm_num] at hL
  have hSlotL : wordsFor w L ≤ slotWords := by
    dsimp only [slotWords]; unfold sessionChainSlotWords; rw [show (2 : ℕ) ^ 29 = 536870912 by norm_num]
    exact le_trans (wordsFor_mono w hL) (Nat.le_add_right _ 16)
  have hWFL2 := wordsFor_le_self w (L + 2)
  exact ⟨hSlotL, by unfold Fits; omega, by omega⟩

/-- `RefuseParams.BoundsOK` and `stepBudget` bank/width bounds for
`M := ⟨sessRefuseCtCap ℓ, w, n_red, nAns_sess, q⟩` whenever `n_red ≤ nIO` and `nAns_sess ≤ nIO`. -/
theorem refuseBounds_sessionChain {w ℓ qep q qInst T_base n n_red nAns_sess : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hqInst : q ≤ qInst)
    (hnRed : n_red ≤ sessionIOBound ℓ qep n)
    (hnAns : nAns_sess ≤ sessionIOBound ℓ qep n)
    (hnAnsPos : 1 ≤ nAns_sess)
    (hTH_bank : sessionTimeH ℓ qep qInst T_base n < bankSz w)
    (hwTH : w * sessionTimeH ℓ qep qInst T_base n < 2 ^ w) :
    let M : RefuseParams := ⟨sessRefuseCtCap ℓ, w, n_red, nAns_sess, q⟩
    M.BoundsOK (bankSz w) ∧
    M.stepBudget ≤ bankSz w ∧
    w * M.stepBudget < 2 ^ w := by
  intro M
  obtain ⟨hw64, hw192⟩ := hWin
  obtain ⟨hTwoW, hqS, h9, hQuad15⟩ := sessionTimeH_quad_parts (ℓ := ℓ) (qep := qep) hw64 hqInst
  have hParts0 := sessionTimeH_ge_parts ℓ qep qInst T_base n
  have hℓ1 : ℓ < 1000000 := by norm_num at hℓ; exact hℓ
  have hCtCap : sessRefuseCtCap ℓ < 268435456 := by unfold sessRefuseCtCap; omega
  have hWFCt : wordsFor w (sessRefuseCtCap ℓ) ≤ 4194304 := by
    unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
  have hIO_mul : 128 * (sessionIOBound ℓ qep n + 1) ≤ 16384 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) :=
    le_trans (by omega : 128 * (sessionIOBound ℓ qep n + 1) ≤ 16384 * (3 * (sessionIOBound ℓ qep n + 1)))
      (Nat.mul_le_mul_left 16384 (Nat.mul_le_mul_right _ (by omega)))
  have hqMul : ∀ c, q * c ≤ c * (qInst + 3) ^ 2 := fun c =>
    (Nat.mul_comm q c).trans_le (Nat.mul_le_mul_left c (le_trans (by omega) hqS))
  have hStepLeTH : M.stepBudget ≤ sessionTimeH ℓ qep qInst T_base n := by
    dsimp only [M, RefuseParams.stepBudget]
    have hqW : q * (64 + 8 * wordsFor w (sessRefuseCtCap ℓ)) ≤ 33554500 * (qInst + 3) ^ 2 :=
      (Nat.mul_le_mul_left q (by omega : 64 + 8 * wordsFor w (sessRefuseCtCap ℓ) ≤ 33554500)).trans (hqMul _)
    omega
  have hMemLeTH : M.memTop ≤ sessionTimeH ℓ qep qInst T_base n := by
    dsimp only [M]
    unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase
      RefuseParams.scratchCBase RefuseParams.outBufBase RefuseParams.pairBufBase
      RefuseParams.qBufBase RefuseParams.inEnd; dsimp only
    have w1 := wordsFor_le_self w n_red; have w2 := wordsFor_le_self w (1 + n_red)
    have w3 := wordsFor_le_self w (1 + n_red + nAns_sess); have w4 := wordsFor_le_self w nAns_sess
    have hqM : q * (wordsFor w (sessRefuseCtCap ℓ) + 1) ≤ 4194305 * (qInst + 3) ^ 2 :=
      (Nat.mul_le_mul_left q (by omega : wordsFor w (sessRefuseCtCap ℓ) + 1 ≤ 4194305)).trans (hqMul _)
    have h6q : 6 * q ≤ 6 * (qInst + 3) ^ 2 := Nat.mul_le_mul_left 6 (le_trans (by omega) hqS)
    omega
  exact ⟨{ w_ge := hw64, w_le := hw192, nAns_pos := hnAnsPos
           mem_le := le_trans hMemLeTH (Nat.le_of_lt hTH_bank), bank_le := le_rfl
           bits_fit := by dsimp only [M, RefuseParams.stepBudget] at hStepLeTH ⊢; omega },
    le_trans hStepLeTH (Nat.le_of_lt hTH_bank), lt_of_le_of_lt (Nat.mul_le_mul_left w hStepLeTH) hwTH⟩

private theorem length_le_ramInstrBits_sum {r : ℕ} :
    ∀ (p : RAMProgram r), p.length ≤ (p.map ramInstrBits).sum
  | [] => Nat.zero_le _
  | ins :: rest => by
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have h1 := ramInstrBits_ge_six ins
      have h2 := length_le_ramInstrBits_sum rest
      omega

private theorem advQuerySitesAux_len_le {r : ℕ} :
    ∀ k (p : RAMProgram r), (advQuerySitesAux k p).length ≤ p.length := by
  intro k p
  induction p generalizing k with
  | nil => exact Nat.zero_le _
  | cons ins rest ih =>
      cases ins <;> simp only [advQuerySitesAux, List.length_cons] <;>
        (have := ih (k + 1); omega)

/-- Bound `compileAdvUnit` instruction length linearly by `2 * (p_A.map ramInstrBits).sum + 2`. -/
theorem compileAdvUnit_len_le_two_bits {r_A : ℕ}
    (basePC qB hD flt : ℕ) (p_A : RAMProgram r_A) :
    (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut regRetIdx
      regTmp1 regSrcB basePC qB hD flt p_A).length ≤
      2 * (p_A.map ramInstrBits).sum + 2 := by
  have hLen := compileAdvUnit_length_le (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut
    regRetIdx regTmp1 regSrcB basePC qB hD flt p_A
  have hSites : ∀ k (p : RAMProgram r_A),
      p.length + 11 * (advQuerySitesAux k p).length + 3 * (advHaltSitesAux k p).length ≤
        2 * (p.map ramInstrBits).sum := by
    intro k p
    induction p generalizing k with
    | nil => simp [advQuerySitesAux, advHaltSitesAux]
    | cons ins rest ih =>
        have h6 := ramInstrBits_ge_six ins
        have hrec := ih (k + 1)
        cases ins <;>
          simp only [List.length_cons, List.map_cons, List.sum_cons, advQuerySitesAux,
            advHaltSitesAux] <;>
          omega
  have h0 := hSites 0 p_A
  omega

private theorem six_mul_length_le_ramInstrBits_sum {r : ℕ} :
    ∀ (p : RAMProgram r), 6 * p.length ≤ (p.map ramInstrBits).sum
  | [] => by simp
  | instr :: rest => by
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have h1 := ramInstrBits_ge_six instr
      have h2 := six_mul_length_le_ramInstrBits_sum rest
      omega

/-- Bound `stageUnitLen` linearly by `5 * ramProgramBits p₀ + 20` (for `closeCoin1`/`closeCoin2`). -/
theorem stageUnitLen_le_two_bits {r₀ r_A : ℕ} (j : Fin 8) (hr₀ : r₀ ≤ 256)
    (p₀ : RAMProgram r₀) :
    stageUnitLen r_A j hr₀ p₀ ≤ 5 * ramProgramBits p₀ + 20 := by
  rw [← relocCallUnit_stage_length (r_A := r_A) j hr₀ 0 0 0 0 0 0 p₀]
  have hRel := relocCallUnit_length_le_linear (r_A := r_A) (embStage j hr₀) 0 0 0 0 0 0 p₀
  have hLin := six_mul_length_le_ramInstrBits_sum p₀
  unfold ramProgramBits
  omega

section SkelCongr

variable {ιP ιA₁ ιA₂ ιG ιW ιOut₁ ιOut₂ ιT : Type}
  {Prim : OracleSpec ιP} {Prim_amb₁ : OracleSpec ιA₁} {Prim_amb₂ : OracleSpec ιA₂}
  {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
  {spec_out₁ : OracleSpec ιOut₁} {spec_out₂ : OracleSpec ιOut₂} {T : OracleSpec ιT}
  [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
  [BitCodec Prim_amb₁.Domain] [BitCodec (Σ q : Prim_amb₁.Domain, Prim_amb₁.Range q)]
  [BitCodec Prim_amb₂.Domain] [BitCodec (Σ q : Prim_amb₂.Domain, Prim_amb₂.Range q)]
  [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
  [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
  [BitCodec spec_out₁.Domain] [BitCodec (Σ q : spec_out₁.Domain, spec_out₁.Range q)]
  [BitCodec spec_out₂.Domain] [BitCodec (Σ q : spec_out₂.Domain, spec_out₂.Range q)]
  {bPrim : Prim.Domain → ℕ} {bAmb₁ : Prim_amb₁.Domain → ℕ} {bAmb₂ : Prim_amb₂.Domain → ℕ}
  {ansOut₁ : spec_out₁.Domain → ℕ} {ansOut₂ : spec_out₂.Domain → ℕ}
  {mode₁ mode₂ : CapMode} {clsP₁ : Fin 4 → spec_out₁.Domain → Bool}
  {clsP₂ : Fin 4 → spec_out₂.Domain → Bool}
  {AE₁ : AmbEnv Prim bPrim Prim_amb₁ bAmb₁ spec_out₁ ansOut₁ mode₁ clsP₁}
  {AE₂ : AmbEnv Prim bPrim Prim_amb₂ bAmb₂ spec_out₂ ansOut₂ mode₂ clsP₂}
  {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
  {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
  {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
  {r_A w slotWords : ℕ} {initP₁ initP₂ : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
  {j : Fin 8} {G_geom : BankGeom w slotWords} {skel₀ : SubSkel r_A}
  {sub₁ : AdvSubWhere AE₁ ansG_in n_in qPredIn aIn r_A w slotWords initP₁ j.val}
  {sub₂ : AdvSubWhere AE₂ ansG_in n_in qPredIn aIn r_A w slotWords initP₂ j.val}
  {outInLen : ℕ} {toIn₁ toIn₂ : outIn → In} {inMode : StageInMode} {paMode : PassAInMode}
  {qFuel : ℕ}

/-- Two `step1AdvSub` instances over child `AdvSubWhere`s matching the same `SubSkel` have identical
`(numCallers, mkRetTargets, codeLen, entryOff, qRetOff, mkCode)` fields. -/
theorem subMatchesSkel_step1_congr
    (hM₁ : SubMatchesSkel skel₀ sub₁) (hM₂ : SubMatchesSkel skel₀ sub₂)
    (hC₁ : sub₁.numCallers + 3 < immCapC) (hC₂ : sub₂.numCallers + 3 < immCapC)
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TransducerWireSpec G_in (Prim + G_out) T In aIn Bool Bool}
    {Q_init Q_step Q_fin : PhaseQSpec} {Inv₁ Inv₂ : ℕ → RAMSnapshot R.r → Prop}
    (S₁ : Step1Spec AE₁ ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub₁ R hr₀ ws
      outInLen toIn₁ inMode paMode qFuel Q_init Q_step Q_fin Inv₁)
    (S₂ : Step1Spec AE₂ ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub₂ R hr₀ ws
      outInLen toIn₂ inMode paMode qFuel Q_init Q_step Q_fin Inv₂) :
    SubMatchesSkel
      (skelOfAdvSub (step1AdvSub j G_geom sub₁ hC₁ R hr₀ ws outInLen toIn₁ inMode paMode qFuel
        Q_init Q_step Q_fin S₁))
      (step1AdvSub j G_geom sub₂ hC₂ R hr₀ ws outInLen toIn₂ inMode paMode qFuel
        Q_init Q_step Q_fin S₂) := by
  obtain ⟨hn1, hr1, hc1, he1, hq1, hm1⟩ := hM₁
  obtain ⟨hn2, hr2, hc2, he2, hq2, hm2⟩ := hM₂
  dsimp only [SubMatchesSkel, skelOfAdvSub, step1AdvSub]
  rw [hn1, hr1, hc1, he1, hq1, hm1, hn2, hr2, hc2, he2, hq2, hm2]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Two `step2AdvSubShared` instances over child `AdvSubWhere`s matching the same `SubSkel` have
identical `(numCallers, mkRetTargets, codeLen, entryOff, qRetOff, mkCode)` fields. -/
theorem subMatchesSkel_step2Shared_congr {nAns_in : ℕ}
    (hM₁ : SubMatchesSkel skel₀ sub₁) (hM₂ : SubMatchesSkel skel₀ sub₂)
    (hC₁ : sub₁.numCallers + 6 < immCapC) (hC₂ : sub₂.numCallers + 6 < immCapC)
    {R : TwoStageRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn Bool Bool}
    {Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec}
    {InvPre₁ InvPost₁ InvPre₂ InvPost₂ : ℕ → RAMSnapshot R.r → Prop}
    {InvFin₁ InvFin₂ : RAMSnapshot R.r → Prop}
    (S₁ : Step2Spec AE₁ ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub₁ R
      hr₀ ws outInLen toIn₁ inMode paMode qFuel qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre₁ InvPost₁ InvFin₁)
    (S₂ : Step2Spec AE₂ ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub₂ R
      hr₀ ws outInLen toIn₂ inMode paMode qFuel qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre₂ InvPost₂ InvFin₂) :
    SubMatchesSkel
      (skelOfAdvSub (step2AdvSubShared j G_geom sub₁ hC₁ R hr₀ ws outInLen toIn₁ inMode paMode
        qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin S₁))
      (step2AdvSubShared j G_geom sub₂ hC₂ R hr₀ ws outInLen toIn₂ inMode paMode
        qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin S₂) := by
  obtain ⟨hn1, hr1, hc1, he1, hq1, hm1⟩ := hM₁
  obtain ⟨hn2, hr2, hc2, he2, hq2, hm2⟩ := hM₂
  dsimp only [SubMatchesSkel, skelOfAdvSub, step2AdvSubShared, step2AdvSubCore]
  rw [hn1, hr1, hc1, he1, hq1, hm1, hn2, hr2, hc2, he2, hq2, hm2]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end SkelCongr

/-- Non-dependent `PassAInMode` register/slot fit predicate (avoids `match` motive generalization). -/
@[expose] def PassAFitsProp (w slotWords : ℕ) : PassAInMode → Prop
  | .unitAIn => True
  | .slotAIn aLen => Fits w aLen ∧ wordsFor w aLen ≤ slotWords

section SpecToStepCtx

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
  {ιG ιW : Type} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
  [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
  [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
  [∀ t, Inhabited (G_out t)]
  {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
  {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
  {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
  {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
  {Ctx outIn In : Type} [BitCodec outIn] [BitCodec In]
  {r_A w slotWords n_red qF qOut c_map tBudget : ℕ}
  {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}

omit [(t : ιW) → Inhabited (G_out t)] in
/-- Context-uniform (`o : Ctx`) AND `AmbEnv`-polymorphic converter from `SessAdv1Spec`: extracts
tight `(tInit, tStep, tFin, Q_init, Q_step, Q_fin, Inv)` **once** before quantifying over `AE` and
`o : Ctx` (zero `Classical.choose`!). -/
theorem sessAdv1Spec_to_step1Spec_ctx
    (hLawPt : LawfulBitCodec Pt) (hLawOut : LawfulBitCodec G_out.Domain)
    {aIn : Type} [BitCodec aIn] (dIn : In) (dA : aIn)
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    {R : OracleRAMTransducer} {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    (outInLen : ℕ) (toIn : Ctx → outIn → In) (inMode : StageInMode) (paMode : PassAInMode)
    (hSlotIn : wordsFor w n_in ≤ slotWords) (hFitIn : Fits w n_in)
    (hSlotOut : wordsFor w n_out ≤ slotWords)
    (hAnsOutLe : ∀ gq : G_out.Domain, qPredOut gq → (BitCodec.encode gq).length ≤ n_out →
      ansG_out gq ≤ nAns_out)
    (hFitTotOut : Fits w (n_out + nAns_out + 1))
    (hBufOut : wordsFor w (n_out + nAns_out) ≤ bankSz w)
    (hInFits : StageInFits w slotWords j.val inMode)
    (hInSmall : StageInSmall w slotWords inMode)
    (hInSpec : ∀ (o : Ctx) (x_out : outIn) (c : RAMCfg (linkRegs rChain r_A)),
      InitBelow w (initP0 o) (j.val + 1) c →
      unpackWords w c.data.mem (upGQSlot w slotWords (j.val + 1)) outInLen = BitCodec.encode x_out →
      stageInBits w slotWords c.data.mem inMode = BitCodec.encode (toIn o x_out))
    (hIn4096 : ∀ (o : Ctx) (x_out : outIn), (BitCodec.encode (toIn o x_out)).length ≤ 4096)
    (hInitP0Pres : ∀ (o : Ctx) {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ},
      initP0 o m₁ r₁ → (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) →
      (∀ k, r₂ k = r₁ k) → initP0 o m₂ r₂)
    (hPassAFits : PassAFitsProp w slotWords paMode)
    (hQFFit : Fits w qF) (hQFSm : qF < immCapC)
    (hTimeBank : tBudget ≤ bankSz w) (hwTime : w * tBudget < 2 ^ w)
    (hSpec : SessAdv1Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In aIn dA paMode
      w n_red qF qOut c_map tBudget primImpl R qPredIn qPredOut ansPredIn bPrim) :
    ∃ (tInit tStep tFin : ℕ) (Q_init Q_step Q_fin : PhaseQSpec)
      (Inv : ℕ → RAMSnapshot (tighten1 R tInit tStep tFin).r → Prop),
      let R' := tighten1 R tInit tStep tFin
      let ws := advWire ℓ Pt G_out (gameOf G_in) dIn dA
      ∃ (hr' : R'.r ≤ 256),
        (∀ {ιA ιOut : Type} {Prim_amb : OracleSpec ιA} {spec_out : OracleSpec ιOut}
           [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
           [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
           {bAmb : Prim_amb.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
           {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
           (AE : AmbEnv (sessPrimSpec ℓ Pt) bPrim Prim_amb bAmb spec_out ansOut mode clsP),
           AmbEnvLiftSupp AE →
           ∀ (o : Ctx) (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords (initP0 o) j.val),
             sub.aInLen = paMode.bitLen →
             Step1Spec AE ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub R' hr' ws
               outInLen (toIn o) inMode paMode qF Q_init Q_step Q_fin Inv) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot R'.r), Inv (fuel + 1) snap →
          ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R'.handleP R'.tStep Q_step.qTotal
              (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
              (fun outBits snap' =>
                GameAnsOK G_in ansG_in gq outBits
                  (ansPredIn gq (ws.game.decR gq outBits) ∧ Inv fuel snap'))
              snap (ws.game.encQ gq)) ∧
        tInit ≤ R.tInit ∧ StageStepFuelLe G_in n_in w tStep R.tStep R.tStepK qPredIn ∧ tFin ≤ R.tFin ∧
        tInit + qF * tStep + tFin ≤ tBudget ∧
        Q_init.qPrim + qF * Q_step.qPrim + Q_fin.qPrim ≤ c_map ∧
        Q_init.qGame ≤ 4 ∧ Q_step.qGame ≤ 2 ∧ Q_fin.qGame ≤ 4 ∧
        Q_init.bPrimWords ≤ 512 ∧ Q_step.bPrimWords ≤ 512 ∧ Q_fin.bPrimWords ≤ 512 ∧
        Q_init.wPrimExtra + qF * Q_step.wPrimExtra + Q_fin.wPrimExtra ≤
          64 * c_map + 4 * (qF + 1) * (n_red + 1) := by
  have hPLen := hSpec.hProgLen
  obtain ⟨tInit, tStep, tFin, Q_init, Q_step, Q_fin, InvX,
      htI, htS, htF, hTBnd, hQP, hQGI, hQGS, hQGF, hbI, hbS, hbF, hwEx, hPh⟩ := hSpec.hPhases
  let tStep' := if qF = 0 then 0 else tStep
  obtain ⟨htS'_le, hMulEq, hTSB, hwTS⟩ := phaseStep_budgets (qF := qF) (tStep := tStep) (by omega) hTimeBank hwTime
  let pTB := fun t (ht : t ≤ tBudget) => phaseTime_bank_and_mul (t := t) ht hTimeBank hwTime
  let sLt := fun {r} (P : RAMProgram r) hP => sites_lt_two_pow P G_geom.hw_lo hP
  let Inv : ℕ → RAMSnapshot R.r → Prop :=
    fun fuel snap => fuel ≤ qF ∧ ∃ x : In, (BitCodec.encode x).length ≤ 4096 ∧ InvX x fuel snap
  have hStepPred : ∀ (fuel : ℕ) (snap : RAMSnapshot R.r), Inv (fuel + 1) snap →
      ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        AdvPhaseOK ℓ Pt G_out w n_out bPrim ansG_out qPredOut R.handleP tStep' Q_step
          (fun outBits snap' =>
            GameAnsOK G_in ansG_in gq outBits
              (ansPredIn gq ((gameOf G_in).decR gq outBits) ∧ Inv fuel snap'))
          snap (BitCodec.encode gq) := by
    rintro fuel snap ⟨hFuelLe, x, hx4, hInvX⟩ gq hqP hgq
    rw [show tStep' = tStep by simp [tStep', show qF ≠ 0 by omega]]
    obtain ⟨hHS, hCS, hQS⟩ := (hPh x hx4).2.1 fuel snap hInvX gq hqP hgq
    exact ⟨ramPhaseHaltsStepAt_mono hHS le_rfl le_rfl le_rfl (fun _ h => h)
      (fun _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, ⟨by omega, x, hx4, h4⟩⟩), hCS, hQS⟩
  refine ⟨tInit, tStep', tFin, Q_init, Q_step, Q_fin, Inv, hSpec.hr_hi, ?_,
    fun fuel snap hInv gq hqP hgq => (hStepPred fuel snap hInv gq hqP hgq).1,
    htI, fun gq hqP hgq => le_trans htS'_le (htS gq hqP hgq), htF,
    by rw [hMulEq]; exact hTBnd, hQP, hQGI, hQGS, hQGF, hbI, hbS, hbF, hwEx⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ AE hLiftSupp o sub hSubAInLen
  exact
    { hLiftSupp := hLiftSupp, hLawPrim := lawful_sessPrimDomain ℓ Pt hLawPt, hLawOut := hLawOut
      hAOutEnc := fun _ => rfl, hAOutDef := rfl, hOutDec := fun _ => rfl, hGameEnc := fun _ => rfl
      hSlotIn := hSlotIn, hFitIn := hFitIn, hSlotOut := hSlotOut, hAnsOutLe := hAnsOutLe
      hFitTotOut := hFitTotOut, hBufOut := hBufOut, hInFits := hInFits, hInSmall := hInSmall
      hInSpec := hInSpec o, hInitP0Pres := hInitP0Pres o
      hPassAFits := by cases paMode; trivial; simpa [PassAFitsProp] using hPassAFits
      hSubAInLen := hSubAInLen
      hSitesInit := sLt R.initP (by omega), hSitesHandle := sLt R.handleP (by omega)
      hSitesFin := sLt R.finishP (by omega)
      hTInitBank := (pTB tInit (by omega)).1, hwTInit := (pTB tInit (by omega)).2
      hTStepBank := hTSB, hwTStep := hwTS
      hTFinBank := (pTB tFin (by omega)).1, hwTFin := (pTB tFin (by omega)).2
      hQFuelFit := hQFFit, hQFuelSmall := hQFSm
      hInit := fun x_out => by
        have hx4 := hIn4096 o x_out; obtain ⟨⟨hHI, hCI, hQI⟩, _, _⟩ := hPh (toIn o x_out) hx4
        exact ⟨ramPhaseHaltsStepAt_mono hHI le_rfl le_rfl le_rfl (fun _ h => h)
          (fun _ _ h => ⟨by cases paMode <;> exact h.1, ⟨le_rfl, toIn o x_out, hx4, h.2⟩⟩), hCI, hQI⟩
      hStep := fun fuel snap hInv gq hqP hgq => by
        obtain ⟨hHS, hCS, hQS⟩ := hStepPred fuel snap hInv gq hqP hgq
        exact ⟨ramPhaseHaltsStepAt_mono hHS le_rfl le_rfl le_rfl (fun _ h => h)
          (fun _ _ ⟨h1, h2, _, h4⟩ => ⟨h1, h2, h4⟩), hCS, hQS⟩
      hFin := fun fuel snap ⟨_, x, hx4, hInvX⟩ b => (hPh x hx4).2.2 fuel snap hInvX b }

omit [(t : ιW) → Inhabited (G_out t)] in
/-- Context-uniform (`o : Ctx`) AND `AmbEnv`-polymorphic converter from `SessAdv2Spec`: extracts
tight `(tInit, tPre, tRes, tPost, tCD, tFin, Q_*, Inv*)` **once** before quantifying over `AE` and
`o : Ctx` (zero `Classical.choose`!). -/
theorem sessAdv2Spec_to_step2Spec_ctx
    (hLawPt : LawfulBitCodec Pt) (hLawOut : LawfulBitCodec G_out.Domain)
    {nAns_in : ℕ} (dIn : In) (j : Fin 8) (G_geom : BankGeom w slotWords)
    {R : TwoStageRAMTransducer} (outInLen : ℕ) (toIn : Ctx → outIn → In) (inMode : StageInMode)
    (hSlotIn : wordsFor w n_in ≤ slotWords) (hFitIn : Fits w n_in)
    (hAnsInLe : ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → ansG_in gq ≤ nAns_in)
    (hSlotAnsIn : wordsFor w nAns_in ≤ slotWords)
    (hSlotOut : wordsFor w n_out ≤ slotWords)
    (hAnsOutLe : ∀ gq : G_out.Domain, qPredOut gq → (BitCodec.encode gq).length ≤ n_out →
      ansG_out gq ≤ nAns_out)
    (hFitTotOut : Fits w (n_out + nAns_out + 1))
    (hBufOut : wordsFor w (n_out + nAns_out) ≤ bankSz w)
    (hInFits : StageInFits w slotWords j.val inMode)
    (hInSmall : StageInSmall w slotWords inMode)
    (hInSpec : ∀ (o : Ctx) (x_out : outIn) (c : RAMCfg (linkRegs rChain r_A)),
      InitBelow w (initP0 o) (j.val + 1) c →
      unpackWords w c.data.mem (upGQSlot w slotWords (j.val + 1)) outInLen = BitCodec.encode x_out →
      stageInBits w slotWords c.data.mem inMode = BitCodec.encode (toIn o x_out))
    (hIn4096 : ∀ (o : Ctx) (x_out : outIn), (BitCodec.encode (toIn o x_out)).length ≤ 4096)
    (hInitP0Pres : ∀ (o : Ctx) {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ},
      initP0 o m₁ r₁ → (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) →
      (∀ k, r₂ k = r₁ k) → initP0 o m₂ r₂)
    (hQFFit : Fits w qF) (hQFSm : qF < immCapC)
    (hTimeBank : tBudget ≤ bankSz w) (hwTime : w * tBudget < 2 ^ w)
    (hSpec : SessAdv2Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In
      w n_red qF qOut c_map tBudget primImpl R qPredIn qPredOut bPrim) :
    ∃ (tInit tPre tRes tPost tCD tFin : ℕ)
      (Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec)
      (InvPre InvPost : ℕ → RAMSnapshot (tighten2 R tInit tPre tRes tPost tCD tFin).r → Prop)
      (InvFin : RAMSnapshot (tighten2 R tInit tPre tRes tPost tCD tFin).r → Prop),
      let R' := tighten2 R tInit tPre tRes tPost tCD tFin
      let ws := advWire2 ℓ Pt G_out (gameOf G_in) dIn ()
      ∃ (hr' : R'.r ≤ 256),
        (∀ {ιA ιOut : Type} {Prim_amb : OracleSpec ιA} {spec_out : OracleSpec ιOut}
           [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
           [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
           {bAmb : Prim_amb.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
           {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
           (AE : AmbEnv (sessPrimSpec ℓ Pt) bPrim Prim_amb bAmb spec_out ansOut mode clsP),
           AmbEnvLiftSupp AE →
           ∀ (o : Ctx) (sub : AdvSubWhere AE ansG_in n_in qPredIn Unit r_A w slotWords (initP0 o) j.val),
             sub.aInLen = 0 →
             Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R'
               hr' ws outInLen (toIn o) inMode .unitAIn qF qF Q_init Q_pre Q_res Q_post Q_cd Q_fin
               InvPre InvPost InvFin) ∧
        tInit ≤ R.tInit ∧ StageStepFuelLe G_in n_in w tPre R.tPre R.tPreK qPredIn ∧ tRes ≤ R.tRes ∧
        StageStepFuelLe G_in n_in w tPost R.tPost R.tPostK qPredIn ∧ tCD ≤ R.tCD ∧ tFin ≤ R.tFin ∧
        tInit + qF * max tPre tPost + tRes + tCD + tFin ≤ tBudget ∧
        Q_init.qPrim + qF * Q_pre.qPrim + Q_res.qPrim + qF * Q_post.qPrim +
          Q_cd.qPrim + Q_fin.qPrim ≤ c_map ∧
        Q_init.qGame ≤ 4 ∧ Q_pre.qGame ≤ 2 ∧ Q_res.qGame ≤ 2 ∧
        Q_post.qGame ≤ 2 ∧ Q_cd.qGame ≤ 4 ∧ Q_fin.qGame ≤ 4 ∧
        Q_init.bPrimWords ≤ 512 ∧ Q_pre.bPrimWords ≤ 512 ∧ Q_res.bPrimWords ≤ 512 ∧
        Q_post.bPrimWords ≤ 512 ∧ Q_cd.bPrimWords ≤ 512 ∧ Q_fin.bPrimWords ≤ 512 ∧
        Q_init.wPrimExtra + qF * Q_pre.wPrimExtra + Q_res.wPrimExtra +
          qF * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra ≤
          64 * c_map + 4 * (qF + 1) * (n_red + 1) := by
  have hPLen := hSpec.hProgLen
  obtain ⟨tInit, tPre, tRes, tPost, tCD, tFin, Q_init, Q_pre, Q_res, Q_post, Q_cd, Q_fin,
      InvPreX, InvPostX, InvFinX, htI, htPr, htR, htPo, htC, htF, hTBnd, hQP,
      hQGI, hQGPr, hQGR, hQGPo, hQGC, hQGF, hbI, hbPr, hbR, hbPo, hbC, hbF, hwEx, hPh⟩ := hSpec.hPhases
  let tPre' := if qF = 0 then 0 else tPre
  let tPost' := if qF = 0 then 0 else tPost
  have hMulMax : qF * max tPre' tPost' = qF * max tPre tPost := by
    dsimp [tPre', tPost']; split_ifs with h0 <;> simp [h0]
  obtain ⟨htPr'_le, _, hTPrB, hwTPr⟩ := phaseStep_budgets (qF := qF) (tStep := tPre)
    (le_trans (Nat.mul_le_mul_left qF (Nat.le_max_left tPre tPost)) (by omega)) hTimeBank hwTime
  obtain ⟨htPo'_le, _, hTPoB, hwTPo⟩ := phaseStep_budgets (qF := qF) (tStep := tPost)
    (le_trans (Nat.mul_le_mul_left qF (Nat.le_max_right tPre tPost)) (by omega)) hTimeBank hwTime
  let pTB := fun t (ht : t ≤ tBudget) => phaseTime_bank_and_mul (t := t) ht hTimeBank hwTime
  let sLt := fun {r} (P : RAMProgram r) hP => sites_lt_two_pow P G_geom.hw_lo hP
  let InvPre : ℕ → RAMSnapshot R.r → Prop :=
    fun fuel snap => fuel ≤ qF ∧ ∃ x : In, (BitCodec.encode x).length ≤ 4096 ∧ InvPreX x fuel snap
  let InvPost : ℕ → RAMSnapshot R.r → Prop :=
    fun fuel snap => fuel ≤ qF ∧ ∃ x : In, (BitCodec.encode x).length ≤ 4096 ∧ InvPostX x fuel snap
  let InvFin : RAMSnapshot R.r → Prop :=
    fun snap => ∃ x : In, (BitCodec.encode x).length ≤ 4096 ∧ InvFinX x snap
  refine ⟨tInit, tPre', tRes, tPost', tCD, tFin, Q_init, Q_pre, Q_res, Q_post, Q_cd, Q_fin,
    InvPre, InvPost, InvFin, hSpec.hr_hi, ?_,
    htI, fun gq hqP hgq => le_trans htPr'_le (htPr gq hqP hgq), htR,
    fun gq hqP hgq => le_trans htPo'_le (htPo gq hqP hgq), htC, htF,
    by rw [hMulMax]; exact hTBnd, hQP,
    hQGI, hQGPr, hQGR, hQGPo, hQGC, hQGF, hbI, hbPr, hbR, hbPo, hbC, hbF, hwEx⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ AE hLiftSupp o sub hSubAInLen
  exact
    { hLiftSupp := hLiftSupp, hLawPrim := lawful_sessPrimDomain ℓ Pt hLawPt, hLawOut := hLawOut
      hAOutEnc := fun _ => rfl, hAOutDef := rfl, hIn2Enc := rfl
      hOutDec := fun _ => rfl, hGameEnc := fun _ => rfl
      hSlotIn := hSlotIn, hFitIn := hFitIn, hAnsInLe := fun gq _ hLen => hAnsInLe gq hLen
      hSlotAnsIn := hSlotAnsIn, hSlotOut := hSlotOut, hAnsOutLe := hAnsOutLe
      hFitTotOut := hFitTotOut, hBufOut := hBufOut, hInFits := hInFits, hInSmall := hInSmall
      hInSpec := hInSpec o, hInitP0Pres := hInitP0Pres o, hPassAFits := trivial
      hSubAInLen := hSubAInLen
      hSitesInit := sLt R.initP (by omega), hSitesPre := sLt R.handlePreP (by omega)
      hSitesRes := sLt R.resumeP (by omega), hSitesPost := sLt R.handlePostP (by omega)
      hSitesCD := sLt R.chDoneP (by omega), hSitesFin := sLt R.finishP (by omega)
      hQFuel1Fit := hQFFit, hQFuel1Small := hQFSm, hQFuel2Fit := hQFFit, hQFuel2Small := hQFSm
      hTInitBank := (pTB tInit (by omega)).1, hwTInit := (pTB tInit (by omega)).2
      hTPreBank := hTPrB, hwTPre := hwTPr
      hTResBank := (pTB tRes (by omega)).1, hwTRes := (pTB tRes (by omega)).2
      hTPostBank := hTPoB, hwTPost := hwTPo
      hTCDBank := (pTB tCD (by omega)).1, hwTCD := (pTB tCD (by omega)).2
      hTFinBank := (pTB tFin (by omega)).1, hwTFin := (pTB tFin (by omega)).2
      hInit := fun x_out => by
        have hx4 := hIn4096 o x_out; obtain ⟨⟨hHI, hCI, hQI⟩, _, _, _, _, _⟩ := hPh (toIn o x_out) hx4
        exact ⟨ramPhaseHaltsStepAt_mono hHI le_rfl le_rfl le_rfl (fun _ h => h)
          (fun _ _ h => ⟨rfl, ⟨le_rfl, toIn o x_out, hx4, h⟩⟩), hCI, hQI⟩
      hPre := fun fuel₁' snap ⟨hFLe, x, hx4, hIPre⟩ gq hqP hgq => by
        dsimp only [tighten2, stepFuel]; rw [show tPre' = tPre by simp [tPre', show qF ≠ 0 by omega]]
        obtain ⟨hHP, hCP, hQP0⟩ := (hPh x hx4).2.1 fuel₁' snap hIPre gq hqP hgq
        refine ⟨ramPhaseHaltsStepAt_mono hHP le_rfl le_rfl le_rfl (fun _ h => h) ?_, hCP, hQP0⟩
        rintro (_ | ⟨_ | _, _⟩) _ hOut <;>
          first
          | exact ⟨hOut.1, hOut.2.1, ⟨by omega, x, hx4, hOut.2.2⟩⟩
          | exact ⟨ramPhaseHaltsStepAt_mono hOut.1 le_rfl le_rfl le_rfl (fun _ h => h)
              (fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, ⟨le_rfl, x, hx4, h3⟩⟩), hOut.2.1, hOut.2.2⟩
      hPost := fun fuel₂' snap ⟨hFLe, x, hx4, hIPost⟩ gq hqP hgq => by
        dsimp only [tighten2, stepFuel]; rw [show tPost' = tPost by simp [tPost', show qF ≠ 0 by omega]]
        obtain ⟨hHP, hCP, hQP0⟩ := (hPh x hx4).2.2.1 fuel₂' snap hIPost gq hqP hgq
        exact ⟨ramPhaseHaltsStepAt_mono hHP le_rfl le_rfl le_rfl (fun _ h => h)
          (fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, ⟨by omega, x, hx4, h3⟩⟩), hCP, hQP0⟩
      hCD := fun fuel₁ snap ⟨_, x, hx4, hIPre⟩ b => by
        obtain ⟨hHC, hCC, hQC0⟩ := (hPh x hx4).2.2.2.1 fuel₁ snap hIPre b
        exact ⟨ramPhaseHaltsStepAt_mono hHC le_rfl le_rfl le_rfl (fun _ h => h)
          (fun _ _ h => ⟨x, hx4, h⟩), hCC, hQC0⟩
      hPostFin := fun fuel₂ snap ⟨_, x, hx4, hIPost⟩ => ⟨x, hx4, (hPh x hx4).2.2.2.2.1 fuel₂ snap hIPost⟩
      hFin := fun snap ⟨x, hx4, hIFin⟩ b => (hPh x hx4).2.2.2.2.2 snap hIFin b }

end SpecToStepCtx

end GeometryAndHelpers


/-! ## §2. Witness-First Unified `SessionChainEnv`, `PrimCapGuard`, & Real-Hook `X25519Pt` Witnesses -/

section ChainEnvAndWitnesses

/-- Linked native `OracleWordRAM` certificate for an oracle-queried Session leaf `W_leaf`
(`CkaG`, `PrngG`, `SaltPrfG`, `WireG`, `PtPrfG`), reserving `(T_slack, D_slack)` for post-link
target guards when `bPrim = sessAllPrimCap ℓ`. -/
@[expose] def OracleLeafWitness {ι₀ ιW Y Ctx : Type}
    (S₀ : OracleSpec.{0, 0} ι₀) (bS₀ : S₀.Domain → ℕ)
    (W_leaf : OracleSpec.{0, 0} ιW) (bChal : W_leaf.Domain → ℕ)
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (ambImpl : QueryImpl S₀ ProbComp)
    (oa_ext : ProbComp Y) (f_ctx : Y → Ctx)
    (prolComp : OracleComp (unifSpec + (S₀ + W_leaf)) Ctx)
    (w T_H D_H q_chal_max c_H : ℕ)
    (D_sem : Y → OracleComp (unifSpec + W_leaf) Bool)
    (T_slack : ℕ := 0) (D_slack : ℕ := 0) : Prop :=
  ∃ (G_ctx : Ctx → OracleComp (unifSpec + (S₀ + W_leaf)) Bool)
    (g : Unit → OracleComp (unifSpec + (S₀ + W_leaf)) Bool)
    (T_linked D_linked q_chal q_prim : ℕ),
    q_chal ≤ q_chal_max ∧
    T_linked + T_slack ≤ T_H ∧
    q_prim ≤ c_H ∧
    D_linked + D_slack ≤ D_H ∧
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inr _)) q_chal ∧
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inl _)) q_prim ∧
    TargetRAMWithin (S₀ + W_leaf) w 0 (ansBudgetSum bS₀ bChal) T_linked (q_chal + q_prim) D_linked g ∧
    eqOnAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal) (g ()) (prolComp >>= G_ctx) ∧
    ∀ y ∈ support oa_ext,
      eqOnAnsAt (spec := W_leaf) bChal
        (simulateQ (simPrimAdv ambImpl W_leaf) (G_ctx (f_ctx y)))
        (D_sem y)

/-- Linked native `OracleWordRAM` certificate for a 64-byte PRG Session leaf
(`chainPrg`, `rootPrg`, `expandPrg`), reserving `(T_slack, D_slack)` for post-link target guards. -/
@[expose] def CoinLeafWitness {ι₀ Y Ctx : Type}
    (S₀ : OracleSpec.{0, 0} ι₀) (bS₀ : S₀.Domain → ℕ)
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    (ambImpl : QueryImpl S₀ ProbComp)
    (oa_ext : ProbComp Y) (f_ctx : Y → Ctx)
    (prolCoinComp : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Ctx)
    (w T_H D_H c_H : ℕ)
    (D_sem : Y → PRGAdversary (BitVec 256 × BitVec 256))
    (T_slack : ℕ := 0) (D_slack : ℕ := 0) : Prop :=
  ∃ (G_ctx : Ctx → (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Bool)
    (g : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Bool)
    (T_linked D_linked q_prim : ℕ),
    T_linked + T_slack ≤ T_H ∧
    q_prim ≤ c_H ∧
    D_linked + D_slack ≤ D_H ∧
    (∀ rc, IsQueryBoundP (g rc) (fun q => q.isRight = true) q_prim) ∧
    TargetRAMWithin S₀ w sessionWireMin bS₀ T_linked q_prim D_linked g ∧
    (∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
      eqOnAnsAt (spec := S₀) bS₀ (g rc) (prolCoinComp rc >>= fun o => G_ctx o rc)) ∧
    ∀ y ∈ support oa_ext, ∀ rc : BitVec 256 × BitVec 256,
      simulateQ (simPrimCoin ambImpl) (G_ctx (f_ctx y) rc) = D_sem y rc

/-- Post-link `sessAllPrimCap ℓ → sessPrimAnsBudget ℓ` target guard witness (`SC4`
`SessPrimCapTargetGuard` + `SessChainGuardBridge`): unconditionally discharged from the fixed-width
`BitCodec Pt` encoding bound `∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k`. -/
structure PrimCapGuard (ℓ : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (sP : SessPrimBundle ℓ Pt) (w : ℕ) : Prop where
  hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k

/-- Per-query `SessG ℓ` answer-bit budget bounded in `[1, nAns_sess]`. -/
structure SessAnsBudgetAt (ℓ nAns_sess : ℕ) where
  budget : (SessG ℓ).Domain → ℕ
  hPos : ∀ gq, 1 ≤ budget gq
  hLe : ∀ gq, budget gq ≤ nAns_sess

/-- Reducible shorthand for the Bank-`14` session chain slot word width. -/
abbrev ChainSlotW (w ℓ qep q n : ℕ) : ℕ :=
  sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)

/-- Reducible shorthand for context-extended Bank-`0..3` initial memory predicate. -/
abbrev ChainInitP0 {Ctx : Type} (w ℓ qep q n r_A : ℕ)
    (ctxOf : Ctx → PrefixCtx) (initP0_core : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop) :
    Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop :=
  ctxExtendedInitP0 w (ChainSlotW w ℓ qep q n) (fun o' => BitCodec.encode (ctxOf o')) initP0_core

/-- Reducible shorthand for the 6 prologue resource bounds shared by `prolAdv` and `prolCoin`. -/
abbrev ProlBoundsPred {ιS : Type} {S : OracleSpec.{0, 0} ιS}
    [BitCodec S.Domain] [BitCodec (Σ q : S.Domain, S.Range q)] {bS : S.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → S.Domain → Bool}
    {In Ctx : Type} [BitCodec In] {inLen r_A w slotWords depth : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {isCoin : Bool}
    (prol : TopPrologue S bS mode clsP In Ctx inLen r_A w slotWords depth initP0 isCoin)
    (ℓ qep q n T_base D_base callerBase chainExtraTime : ℕ)
    (baseSkel : SubSkel r_A) (baseTime : Ctx → ℕ) : Prop :=
  prol.callerBase = callerBase ∧
  prol.numCallers ≤ 1 ∧
  prol.codeLen ≤ 2 * D_base + 200 ∧
  natFieldBits r_A + prol.instrBitsBound + baseSkel.instrBitsBound ≤
    ramLinkFactor * D_base + 150000 ∧
  (∀ o : Ctx, baseTime o + chainExtraTime ≤ prol.subTime o) ∧
  prol.totalBudget ≤ T_base + q * (84 * (sessionIOBound ℓ qep n + 1) + 1600) +
    chainExtraTime + 1000

/-- Reducible shorthand for `OracleLeafWitness` at Session chain headline bounds. -/
abbrev SessOracleWitAt {ι₀ ιW Y Ctx : Type}
    (S₀ : OracleSpec.{0, 0} ι₀) (bS₀ : S₀.Domain → ℕ)
    (W_leaf : OracleSpec.{0, 0} ιW) (bChal : W_leaf.Domain → ℕ)
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (ambImpl : QueryImpl S₀ ProbComp) (oa_ext : ProbComp Y) (f_ctx : Y → Ctx)
    (prolComp : OracleComp (unifSpec + (S₀ + W_leaf)) Ctx)
    (ℓ w n qep qInst T_base D_base c_base D_sess q_chal_max : ℕ)
    (D_sem : Y → OracleComp (unifSpec + W_leaf) Bool) : Prop :=
  OracleLeafWitness S₀ bS₀ W_leaf bChal ambImpl oa_ext f_ctx prolComp w
    (sessionTimeH ℓ qep qInst T_base n) (sessionDescH D_sess D_base)
    q_chal_max (c_base + sessionPrimCap ℓ qep qInst) D_sem
    (sessGuardTimeSlack ℓ qep qInst n) sessGuardDescSlack

/-- Reducible shorthand for `CoinLeafWitness` at Session chain headline bounds. -/
abbrev SessCoinWitAt {ι₀ Y Ctx : Type} (S₀ : OracleSpec.{0, 0} ι₀) (bS₀ : S₀.Domain → ℕ)
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    (ambImpl : QueryImpl S₀ ProbComp) (oa_ext : ProbComp Y) (f_ctx : Y → Ctx)
    (prolCoinComp : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Ctx)
    (ℓ w n qep qInst T_base D_base c_base D_sess : ℕ)
    (D_sem : Y → PRGAdversary (BitVec 256 × BitVec 256)) : Prop :=
  CoinLeafWitness S₀ bS₀ ambImpl oa_ext f_ctx prolCoinComp w
    (sessionTimeH ℓ qep qInst T_base n) (sessionDescH D_sess D_base)
    (c_base + sessionPrimCap ℓ qep qInst) D_sem
    (sessGuardTimeSlack ℓ qep qInst n) sessGuardDescSlack

/-- Reducible shorthand for `GuardedOracleLeafWitness` at Session chain headline bounds. -/
abbrev GuardedOracleWitAt {ι₀ ιW Y Ctx : Type}
    (S₀ : OracleSpec.{0, 0} ι₀) (bS₀ bS₀_head : S₀.Domain → ℕ)
    (W_leaf : OracleSpec.{0, 0} ιW) (bChal : W_leaf.Domain → ℕ)
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (ambImpl : QueryImpl S₀ ProbComp) (oa_ext : ProbComp Y) (f_ctx : Y → Ctx)
    (prolComp : OracleComp (unifSpec + (S₀ + W_leaf)) Ctx)
    (ℓ w n qep qInst T_base D_base c_base D_sess q_chal_max : ℕ)
    (D_sem : Y → OracleComp (unifSpec + W_leaf) Bool) : Prop :=
  GuardedOracleLeafWitness S₀ bS₀ bS₀_head W_leaf bChal ambImpl oa_ext f_ctx prolComp w
    (sessionTimeH ℓ qep qInst T_base n) (sessionDescH D_sess D_base)
    q_chal_max (c_base + sessionPrimCap ℓ qep qInst) D_sem

/-- Reducible shorthand for `GuardedCoinLeafWitness` at Session chain headline bounds. -/
abbrev GuardedCoinWitAt {ι₀ Y Ctx : Type} (S₀ : OracleSpec.{0, 0} ι₀) (bS₀ bS₀_head : S₀.Domain → ℕ)
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    (ambImpl : QueryImpl S₀ ProbComp) (oa_ext : ProbComp Y) (f_ctx : Y → Ctx)
    (prolCoinComp : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Ctx)
    (ℓ w n qep qInst T_base D_base c_base D_sess : ℕ)
    (D_sem : Y → PRGAdversary (BitVec 256 × BitVec 256)) : Prop :=
  GuardedCoinLeafWitness S₀ bS₀ bS₀_head ambImpl oa_ext f_ctx prolCoinComp w
    (sessionTimeH ℓ qep qInst T_base n) (sessionDescH D_sess D_base)
    (c_base + sessionPrimCap ℓ qep qInst) D_sem

/-- **Unified `8`-Hop Session Chain Environment (`SessionChainEnv`):**
decouples the banks-`4..11` chain engine (`sessMixMapsPurePreds_of_phaseSpecs`) from whether
Bank-`0..3` and `(idA, (idB, s))` come from static L2 constants (`sessionChainEnv_l2*`) or
SC5's dynamic Stage-1/Stage-2 `HaltedPrefixPrologueSub` (`MPrimGA ℓ Pt`, `#67`). -/
structure SessionChainEnv
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ Ctx Y : Type}
    (S₀ : OracleSpec.{0, 0} ι₀)
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    (bS₀ : S₀.Domain → ℕ)
    (P_args : SessPrimArgs ℓ Pt)
    (ambImpl : QueryImpl S₀ ProbComp)
    (w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ)
    (oa_ext : ProbComp Y)
    (idA_ext idB_ext : Y → IdentityKey)
    (s_ext : Y → BitVec 256)
    (A_ext : Y → SessAdv ℓ)
    (P_leaf : SessLeafPreds Pt ℓ)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1) where
  hLawPt : LawfulBitCodec Pt
  hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512
  hNEPrim : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim
  hNES₀ : ShortAnsNonemptyAt S₀ bS₀
  hWin : RAMWordWindow w
  hℓ : ℓ < 10 ^ 6
  hq32 : 2 * (q + 1) + 25002 < 2 ^ 32
  hqInst : q ≤ qInst
  hnRed : n_red ≤ sessionIOBound ℓ qep n
  hnAns : nAns_sess ≤ sessionIOBound ℓ qep n
  hnAnsPos : 1 ≤ nAns_sess
  ansSessPkg : SessAnsBudgetAt ℓ nAns_sess :=
    ⟨fun _ => nAns_sess, fun _ => hnAnsPos, fun _ => le_rfl⟩
  hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_base n) (sessionIOBound ℓ qep n)
  hFitsDB : Fits w D_base
  hFitsCExec : Fits w (c_exec + sessionPrimCap ℓ qep qInst)
  hc_exec_le : c_exec ≤ c_base
  ctxOf : Ctx → PrefixCtx
  dfltCtx : Ctx
  f_ctx : Y → Ctx
  hCtxEq : ∀ y ∈ support oa_ext, ctxOf (f_ctx y) = (idA_ext y, (idB_ext y, s_ext y))
  initP0_core : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop
  hInitCorePres : ∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ} (o : Ctx),
    initP0_core o m₁ r₁ →
    (∀ a, a < 4 * bankSz w → m₂ a = m₁ a) →
    (∀ k, r₂ k = r₁ k) →
    initP0_core o m₂ r₂
  AE_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ),
    AmbEnv (sessPrimSpec ℓ Pt) bPrim S₀ bS₀ (S₀ + W_leaf)
      (ansBudgetSum bS₀ bChal) .twoSum clsPredTwoSum
  hLiftSupp_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ),
    AmbEnvLiftSupp (AE_adv W_leaf bChal)
  hSimAmbEq_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ),
    (AE_adv W_leaf bChal).simAmb = (primEnv_l2Adv S₀ W_leaf bS₀ bChal).simPrim
  hSem_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ),
    SessAmbAdvSem (AE_adv W_leaf bChal) P_args.impl ambImpl
  CE_coin : CoinTopEnv (sessPrimSpec ℓ Pt) bPrim S₀ bS₀
  hLiftSupp_coin : AmbEnvLiftSupp CE_coin.AE
  hSem_coin : SessCoinTopSem CE_coin P_args.impl ambImpl
  baseSkel : SubSkel r_A
  hBaseCallers : baseSkel.numCallers ≤ 1
  hBaseCodeLen : baseSkel.codeLen ≤ 2 * D_base + 200
  baseTime : Ctx → ℕ
  baseSub_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    AdvSubWhere (G := SessG ℓ) (AE_adv W_leaf bChal) ansSessPkg.budget n_red (fun _ => True)
      Unit r_A w (ChainSlotW w ℓ qep q n) (ChainInitP0 w ℓ qep q n r_A ctxOf initP0_core o) 0
  baseSub_coin : ∀ o : Ctx,
    AdvSubWhere (G := SessG ℓ) CE_coin.AE ansSessPkg.budget n_red (fun _ => True)
      Unit r_A w (ChainSlotW w ℓ qep q n) (ChainInitP0 w ℓ qep q n r_A ctxOf initP0_core o) 0
  hBaseMatch_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    SubMatchesSkel baseSkel (baseSub_adv W_leaf bChal o)
  hBaseMatch_coin : ∀ o : Ctx, SubMatchesSkel baseSkel (baseSub_coin o)
  hBaseInstr_dflt : (baseSub_coin dfltCtx).instrBitsBound ≤ baseSkel.instrBitsBound
  hBaseAIn_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    (baseSub_adv W_leaf bChal o).aInLen = 0
  hBaseAIn_coin : ∀ o : Ctx, (baseSub_coin o).aInLen = 0
  hBaseTime_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    (baseSub_adv W_leaf bChal o).timeBudget ≤ baseTime o
  hBaseTime_coin : ∀ o : Ctx, (baseSub_coin o).timeBudget ≤ baseTime o
  hBaseAq : ∀ y ∈ support oa_ext, MakesAtMostQueries (A_ext y) q
  hBaseFit : ∀ y ∈ support oa_ext, AllGameQueriesFit n_red (A_ext y)
  hBaseEq_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (y : Y), y ∈ support oa_ext →
    eqOnAnsAt (spec := SessG ℓ) ansSessPkg.budget
      (simulateQ (simPrimAdv ambImpl (SessG ℓ)) ((baseSub_adv W_leaf bChal (f_ctx y)).comp ()))
      (A_ext y)
  hBaseEq_coin : ∀ y ∈ support oa_ext,
    eqOnAnsAt (spec := SessG ℓ) ansSessPkg.budget
      (simulateQ (simPrimAdv ambImpl (SessG ℓ)) ((baseSub_coin (f_ctx y)).comp ()))
      (A_ext y)
  prolAdvComp : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW),
    OracleComp (unifSpec + (S₀ + W_leaf)) Ctx
  prolCoinComp : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Ctx
  prolAdv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (depth : ℕ), depth ≤ 8 →
    (callerBase : ℕ) → callerBase ≤ 64 →
    (chainExtraTime q_chain : ℕ) →
    TopPrologue (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) .twoSum clsPredTwoSum
      Unit Ctx 0 r_A w (ChainSlotW w ℓ qep q n) depth
      (ChainInitP0 w ℓ qep q n r_A ctxOf initP0_core) false
  prolCoin : ∀ (depth : ℕ), depth ≤ 8 →
    (callerBase : ℕ) → callerBase ≤ 64 →
    (chainExtraTime q_chain : ℕ) →
    TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w (ChainSlotW w ℓ qep q n) depth
      (ChainInitP0 w ℓ qep q n r_A ctxOf initP0_core) true
  hProlAdv_comp : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (depth : ℕ) (hd : depth ≤ 8)
    (callerBase : ℕ) (hC : callerBase ≤ 64) (chainExtraTime q_chain : ℕ),
    (prolAdv W_leaf bChal depth hd callerBase hC chainExtraTime q_chain).comp () = prolAdvComp W_leaf
  hProlCoin_comp : ∀ (depth : ℕ) (hd : depth ≤ 8)
    (callerBase : ℕ) (hC : callerBase ≤ 64) (chainExtraTime q_chain : ℕ)
    (rc : BitVec 256 × BitVec 256),
    (prolCoin depth hd callerBase hC chainExtraTime q_chain).comp rc = prolCoinComp rc
  hProlAdv_bounds : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (depth : ℕ) (hd : depth ≤ 8)
    (callerBase : ℕ) (hC : callerBase ≤ 64) (chainExtraTime q_chain : ℕ),
    ProlBoundsPred (prolAdv W_leaf bChal depth hd callerBase hC chainExtraTime q_chain)
      ℓ qep q n T_base D_base callerBase chainExtraTime baseSkel baseTime
  hProlCoin_bounds : ∀ (depth : ℕ) (hd : depth ≤ 8)
    (callerBase : ℕ) (hC : callerBase ≤ 64) (chainExtraTime q_chain : ℕ),
    ProlBoundsPred (prolCoin depth hd callerBase hC chainExtraTime q_chain)
      ℓ qep q n T_base D_base callerBase chainExtraTime baseSkel baseTime
  hProlAdv_noChal : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ),
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal))
        (prolAdvComp W_leaf))
      (fun q' => liftPred (clsPredTwoSum 1) q' = true) 0
  hProlAdv_qb : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ)
    (runChain : Ctx → OracleComp (unifSpec + (S₀ + W_leaf)) Bool)
    (q_chain : ℕ),
    (∀ (o : Ctx) (q_sub : ℕ),
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀ + SessG ℓ) (ansBudgetSum bS₀ ansSessPkg.budget))
          ((baseSub_adv W_leaf bChal o).comp ()))
        (fun q' => q' matches .inr (.inl _)) q_sub →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) (runChain o))
        (fun q' => liftPred (clsPredTwoSum 0) q' = true) (q_sub + q_chain)) →
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal))
        (prolAdvComp W_leaf >>= runChain))
      (fun q' => liftPred (clsPredTwoSum 0) q' = true) (c_exec + q_chain)
  hProlCoin_qb : ∀ (rc : BitVec 256 × BitVec 256)
    (runCoin : Ctx → OracleComp (unifSpec + S₀) Bool) (q_chain : ℕ),
    (∀ (o : Ctx) (q_sub : ℕ),
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀ + SessG ℓ) (ansBudgetSum bS₀ ansSessPkg.budget))
          ((baseSub_coin o).comp ()))
        (fun q' => q' matches .inr (.inl _)) q_sub →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀) bS₀) (runCoin o))
        (fun q' => liftPred (clsPredOne 0) q' = true) (q_sub + q_chain)) →
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀) bS₀) (prolCoinComp rc >>= runCoin))
      (fun q' => liftPred (clsPredOne 0) q' = true) (c_exec + q_chain)
  close_cka : ∀ D_sem,
    SessOracleWitAt S₀ bS₀ (CkaG Pt) ckaAnsBudget ambImpl oa_ext f_ctx (prolAdvComp (CkaG Pt))
      ℓ w n qep qInst T_base D_base c_base (2 ^ 60) (2 + 2 * q) D_sem →
    P_leaf.cka (prefixAdvAvg oa_ext D_sem)
  close_prng : ∀ D_sem,
    SessOracleWitAt S₀ bS₀ (PrngG Pt) prngAnsBudget ambImpl oa_ext f_ctx (prolAdvComp (PrngG Pt))
      ℓ w n qep qInst T_base D_base c_base (2 ^ 60) (min (2 + 2 * q) (q + 3)) D_sem →
    P_leaf.prng (prefixAdvAvg oa_ext D_sem)
  close_saltPrf : ∀ D_sem,
    SessOracleWitAt S₀ bS₀ SaltPrfG saltPrfAnsBudget ambImpl oa_ext f_ctx (prolAdvComp SaltPrfG)
      ℓ w n qep qInst T_base D_base c_base (2 ^ 60) (fsQA q) D_sem →
    P_leaf.saltPrf (prefixPrfAvg oa_ext D_sem)
  close_multiWireOtcca : ∀ D_sem,
    SessOracleWitAt S₀ bS₀ (MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ) ambImpl oa_ext f_ctx
      (prolAdvComp (MultiSlotWireGA Pt ℓ)) ℓ w n qep qInst T_base D_base c_base (2 ^ 60) (fsQA q) D_sem →
    P_leaf.multiWireOtcca (prefixAdvAvg oa_ext D_sem)
  close_extractPrf : ∀ D_sem,
    SessOracleWitAt S₀ bS₀ (PtPrfG Pt) ptPrfAnsBudget ambImpl oa_ext f_ctx (prolAdvComp (PtPrfG Pt))
      ℓ w n qep qInst T_base D_base c_base (2 ^ 60) (q + 1) D_sem →
    P_leaf.extractPrf (prefixPrfAvg oa_ext D_sem)
  close_chainPrg : ∀ D_sem,
    SessCoinWitAt S₀ bS₀ ambImpl oa_ext f_ctx prolCoinComp ℓ w n qep qInst T_base D_base c_base (2 ^ 60) D_sem →
    P_leaf.chainPrg (prefixPrgAvg oa_ext D_sem)
  close_rootPrg : ∀ D_sem,
    SessCoinWitAt S₀ bS₀ ambImpl oa_ext f_ctx prolCoinComp ℓ w n qep qInst T_base D_base c_base (2 ^ 60) D_sem →
    P_leaf.rootPrg (prefixPrgAvg oa_ext D_sem)
  close_expandPrg : ∀ D_sem,
    SessCoinWitAt S₀ bS₀ ambImpl oa_ext f_ctx prolCoinComp ℓ w n qep qInst T_base D_base c_base (2 ^ 60) D_sem →
    P_leaf.expandPrg (prefixPrgAvg oa_ext D_sem)

section SessionChainEnvAccessors

variable {ℓ : ℕ} {Pt : Type}
  [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ι₀ Ctx Y : Type} {S₀ : OracleSpec.{0, 0} ι₀}
  [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
  {bS₀ : S₀.Domain → ℕ} {P_args : SessPrimArgs ℓ Pt} {ambImpl : QueryImpl S₀ ProbComp}
  {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
  {oa_ext : ProbComp Y} {idA_ext idB_ext : Y → IdentityKey} {s_ext : Y → BitVec 256}
  {A_ext : Y → SessAdv ℓ} {P_leaf : SessLeafPreds Pt ℓ}
  {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
  (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
    c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim)

abbrev SessionChainEnv.ansSess : (SessG ℓ).Domain → ℕ := E.ansSessPkg.budget
theorem SessionChainEnv.hAnsSessPos : ∀ gq, 1 ≤ E.ansSess gq := E.ansSessPkg.hPos
theorem SessionChainEnv.hAnsSessLe : ∀ gq, E.ansSess gq ≤ nAns_sess := E.ansSessPkg.hLe

end SessionChainEnvAccessors

/-- **Post-Link Target-Guard Hooks (`GuardedChainHooks`):**
upgrades any `SessionChainEnv` at `bS₀` (`sessPrimAllCapBudget ℓ` in L2, `mprimAllCapBudget ℓ` in
L3/Main) to `TargetRAMWithin` at `bS₀_head` (`sessPrimAnsBudget ℓ` / `mprimAnsBudget ℓ`) into
`P_out : SessLeafPreds Pt ℓ` without modifying `SessionChainEnv`. -/
structure GuardedChainHooks
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ Ctx Y : Type}
    {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    {P_args : SessPrimArgs ℓ Pt}
    {ambImpl : QueryImpl S₀ ProbComp}
    {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
    {oa_ext : ProbComp Y}
    {idA_ext idB_ext : Y → IdentityKey}
    {s_ext : Y → BitVec 256}
    {A_ext : Y → SessAdv ℓ}
    {P_leaf : SessLeafPreds Pt ℓ}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim)
    (P_out : SessLeafPreds Pt ℓ) where
  bS₀_head : S₀.Domain → ℕ
  kPt : ℕ
  hkPt : kPt ≤ 512
  hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt
  kindAdv : GuardKind
  kindCoin : GuardKind
  hNE_head : ShortAnsNonemptyAt S₀ bS₀_head
  hrA : r_A + 4096 < immCapC
  isScannedCoin : S₀.Domain → Bool
  hSpecCoin : GuardClass0Spec S₀ bS₀ bS₀_head kindCoin ℓ Pt (clsPredOne 0) isScannedCoin
  isScannedAdv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW), (S₀ + W_leaf).Domain → Bool
  hSpecAdv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ),
    GuardClass0Spec (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) (ansBudgetSum bS₀_head bChal)
      kindAdv ℓ Pt (clsPredTwoSum 0) (isScannedAdv W_leaf)
  hLiftW_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ),
    AmbEnvLiftWords (E.AE_adv W_leaf bChal) w (guardQWordsMax ℓ qep qInst n)
  hLiftW_coin : AmbEnvLiftWords E.CE_coin.AE w (guardQWordsMax ℓ qep qInst n)
  hLiftW_topCoin : CoinTopEnvLiftWords E.CE_coin w (guardQWordsMax ℓ qep qInst n)
  B_exec : ℕ
  hBExecLe : B_exec ≤ 6800 * sessionCostSum ℓ qep qInst +
    25 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1))
  hProlAdv_guardB : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ)
    (runChain : Ctx → OracleComp (unifSpec + (S₀ + W_leaf)) Bool)
    {q_chain wEx_chain : ℕ},
    q_chain ≤ 3 * sessionCostSum ℓ qep qInst →
    wEx_chain ≤ 192 * sessionCostSum ℓ qep qInst +
      32 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) →
    (∀ (o : Ctx) (q_sub wEx_sub : ℕ),
      AmbPrimWords (s0OfSum (S₀ := S₀) (G := SessG ℓ))
        (ansBudgetSum bS₀ E.ansSess) w (guardQWordsMax ℓ qep qInst n)
        (simulateQ (restrictAnsAt (spec := S₀ + SessG ℓ)
            (ansBudgetSum bS₀ E.ansSess))
          ((E.baseSub_adv W_leaf bChal o).comp ()))
        q_sub wEx_sub →
      AmbPrimWords (s0OfSum (S₀ := S₀) (G := W_leaf))
        (ansBudgetSum bS₀ bChal) w (guardQWordsMax ℓ qep qInst n)
        (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) (runChain o))
        (q_sub + q_chain) (wEx_sub + wEx_chain)) →
    CompGuardBudget (clsPredTwoSum 0) (isScannedAdv W_leaf)
      (guardQLenMax w ℓ qep qInst n) w
      (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal))
        (E.prolAdvComp W_leaf >>= runChain))
      (guardChainB0 ℓ qep qInst n B_exec)
  hProlCoin_guardB : ∀ (rc : BitVec 256 × BitVec 256),
    (BitCodec.encode rc).length ≤ sessionWireMin →
    ∀ (runCoin : Ctx → OracleComp (unifSpec + S₀) Bool) {q_chain wEx_chain : ℕ},
      q_chain ≤ 3 * sessionCostSum ℓ qep qInst →
      wEx_chain ≤ 192 * sessionCostSum ℓ qep qInst +
        32 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) →
      (∀ (o : Ctx) (q_sub wEx_sub : ℕ),
        AmbPrimWords (s0OfSum (S₀ := S₀) (G := SessG ℓ))
          (ansBudgetSum bS₀ E.ansSess) w (guardQWordsMax ℓ qep qInst n)
          (simulateQ (restrictAnsAt (spec := S₀ + SessG ℓ)
              (ansBudgetSum bS₀ E.ansSess))
            ((E.baseSub_coin o).comp ()))
          q_sub wEx_sub →
        AmbPrimWords (s0OfId (S₀ := S₀)) bS₀ w (guardQWordsMax ℓ qep qInst n)
          (simulateQ (restrictAnsAt (spec := S₀) bS₀) (runCoin o))
          (q_sub + q_chain) (wEx_sub + wEx_chain)) →
      CompGuardBudget (clsPredOne 0) isScannedCoin
        (guardQLenMax w ℓ qep qInst n) w
        (simulateQ (restrictAnsAt (spec := S₀) bS₀) (E.prolCoinComp rc >>= runCoin))
        (guardChainB0 ℓ qep qInst n B_exec)
  close_cka : ∀ D_sem,
    GuardedOracleWitAt S₀ bS₀ bS₀_head (CkaG Pt) ckaAnsBudget ambImpl oa_ext E.f_ctx
      (E.prolAdvComp (CkaG Pt)) ℓ w n qep qInst T_base D_base c_base (2 ^ 60) (2 + 2 * q) D_sem →
    P_out.cka (prefixAdvAvg oa_ext D_sem)
  close_prng : ∀ D_sem,
    GuardedOracleWitAt S₀ bS₀ bS₀_head (PrngG Pt) prngAnsBudget ambImpl oa_ext E.f_ctx
      (E.prolAdvComp (PrngG Pt)) ℓ w n qep qInst T_base D_base c_base (2 ^ 60)
      (min (2 + 2 * q) (q + 3)) D_sem →
    P_out.prng (prefixAdvAvg oa_ext D_sem)
  close_saltPrf : ∀ D_sem,
    GuardedOracleWitAt S₀ bS₀ bS₀_head SaltPrfG saltPrfAnsBudget ambImpl oa_ext E.f_ctx
      (E.prolAdvComp SaltPrfG) ℓ w n qep qInst T_base D_base c_base (2 ^ 60) (fsQA q) D_sem →
    P_out.saltPrf (prefixPrfAvg oa_ext D_sem)
  close_multiWireOtcca : ∀ D_sem,
    GuardedOracleWitAt S₀ bS₀ bS₀_head (MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ)
      ambImpl oa_ext E.f_ctx (E.prolAdvComp (MultiSlotWireGA Pt ℓ))
      ℓ w n qep qInst T_base D_base c_base (2 ^ 60) (fsQA q) D_sem →
    P_out.multiWireOtcca (prefixAdvAvg oa_ext D_sem)
  close_extractPrf : ∀ D_sem,
    GuardedOracleWitAt S₀ bS₀ bS₀_head (PtPrfG Pt) ptPrfAnsBudget ambImpl oa_ext E.f_ctx
      (E.prolAdvComp (PtPrfG Pt)) ℓ w n qep qInst T_base D_base c_base (2 ^ 60) (q + 1) D_sem →
    P_out.extractPrf (prefixPrfAvg oa_ext D_sem)
  close_chainPrg : ∀ D_sem,
    GuardedCoinWitAt S₀ bS₀ bS₀_head ambImpl oa_ext E.f_ctx E.prolCoinComp
      ℓ w n qep qInst T_base D_base c_base (2 ^ 60) D_sem →
    P_out.chainPrg (prefixPrgAvg oa_ext D_sem)
  close_rootPrg : ∀ D_sem,
    GuardedCoinWitAt S₀ bS₀ bS₀_head ambImpl oa_ext E.f_ctx E.prolCoinComp
      ℓ w n qep qInst T_base D_base c_base (2 ^ 60) D_sem →
    P_out.rootPrg (prefixPrgAvg oa_ext D_sem)
  close_expandPrg : ∀ D_sem,
    GuardedCoinWitAt S₀ bS₀ bS₀_head ambImpl oa_ext E.f_ctx E.prolCoinComp
      ℓ w n qep qInst T_base D_base c_base (2 ^ 60) D_sem →
    P_out.expandPrg (prefixPrgAvg oa_ext D_sem)

private theorem isQueryBoundP_restrictAnsAt_liftGameToPrim {ι₀ ιG : Type}
    (S₀ : OracleSpec.{0, 0} ι₀) (G : OracleSpec.{0, 0} ιG)
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (bS₀ : S₀.Domain → ℕ) (ansG : G.Domain → ℕ) {α : Type}
    (oa : OracleComp (unifSpec + G) α) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + G) (ansBudgetSum bS₀ ansG))
        (simulateQ (liftGameToPrim S₀ G) oa))
      (fun q => q matches .inr (.inl _)) 0 := by
  let S_out := unifSpec + specAnsAt (S₀ + G) (ansBudgetSum bS₀ ansG)
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      rcases q with u | gq
      · simp only [simulateQ_bind, simulateQ_spec_query, liftGameToPrim, restrictAnsAt]
        change IsQueryBoundP ((OracleSpec.query (spec := S_out) (.inl u) : OracleComp S_out _) >>= _)
          _ 0
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp), fun r => ih r⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, liftGameToPrim, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        change IsQueryBoundP
          ((OracleSpec.query (spec := S_out) (.inr (.inr gq)) : OracleComp S_out _) >>= _) _ 0
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp), fun a => ih a.1⟩

section L2EnvBuilders

variable {ℓ : ℕ} {Pt : Type}
  [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

omit [Inhabited Pt] in
private theorem l2_oracleLeaf_close {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ)
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (sP : SessPrimBundle ℓ Pt)
    {w T_H D_H q_chal_max c_H T_slack D_slack : ℕ}
    {D_sem : Unit → OracleComp (unifSpec + W_leaf) Bool}
    (hWit : OracleLeafWitness (sessPrimSpec ℓ Pt) (sessPrimAnsBudget ℓ) W_leaf bChal
      (SessPrimArgs.mk sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam).impl
      (pure ()) id (pure ()) w T_H D_H q_chal_max c_H D_sem T_slack D_slack) :
    ∃ B_ram : OracleComp (unifSpec + W_leaf) Bool,
      IsQueryBoundP B_ram (fun q => q.isRight = true) q_chal_max ∧
      SessOracleAdvRAMWithin ℓ Pt W_leaf bChal sP w T_H D_H q_chal_max c_H B_ram ∧
      eqOnAnsAt (spec := W_leaf) bChal (prefixAdvAvg (pure ()) D_sem) B_ram := by
  let P_args : SessPrimArgs ℓ Pt := ⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩
  have hPrimShort := sessPrimImpl_shortAnsAt ℓ Pt hPtLe sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam
  have hSimAdvEq : simSessAdv ℓ Pt sP W_leaf = simPrimAdv P_args.impl W_leaf := by
    funext q'; rcases q' with u | (pq | wq) <;> rfl
  obtain ⟨G_ctx, g, T_linked, D_linked, q_chal, q_prim, hq_le, hT_le, hQ_le, hD_le,
      hQChal, hQPrim, hTgt, hEqG, hLeafEq⟩ := hWit
  let B_ram := simulateQ (simSessAdv ℓ Pt sP W_leaf) (g ())
  refine ⟨B_ram, ?_,
    ⟨g, isQueryBoundP_mono_pred hQChal (by rintro (_ | (_ | _)) h <;> simp at h ⊢) hq_le,
      isQueryBoundP_mono_pred hQPrim (by rintro (_ | (_ | _)) h <;> simp at h ⊢) hQ_le,
      targetRAMWithin_mono hTgt (le_trans (Nat.le_add_right _ _) hT_le)
        (Nat.add_le_add hq_le hQ_le) (le_trans (Nat.le_add_right _ _) hD_le), rfl⟩, ?_⟩
  · dsimp only [B_ram]; rw [hSimAdvEq]
    exact isQueryBoundP_mono_nat (isQueryBoundP_simPrimAdv_inr P_args.impl hQChal) hq_le
  · rw [prefixAdvAvg_pure]
    have h1 := eqOnAnsAt_simPrimAdv_of_short P_args.impl hPrimShort hEqG
    simp only [pure_bind] at h1
    dsimp only [B_ram]; rw [hSimAdvEq]; exact (hLeafEq () (by simp)).symm.trans h1.symm

omit [Inhabited Pt] in
private theorem l2_coinLeaf_close
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (sP : SessPrimBundle ℓ Pt)
    {w T_H D_H c_H T_slack D_slack : ℕ}
    {D_sem : Unit → PRGAdversary (BitVec 256 × BitVec 256)}
    (hWit : CoinLeafWitness (sessPrimSpec ℓ Pt) (sessPrimAnsBudget ℓ)
      (SessPrimArgs.mk sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam).impl
      (pure ()) id (fun _ => pure ()) w T_H D_H c_H D_sem T_slack D_slack) :
    ∃ B_ram : PRGAdversary (BitVec 256 × BitVec 256),
      SessPrgAdvRAMWithin ℓ Pt sP w T_H D_H c_H B_ram ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        prefixPrgAvg (pure ()) D_sem rc =ᵈ B_ram rc := by
  let P_args : SessPrimArgs ℓ Pt := ⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩
  have hPrimShort := sessPrimImpl_shortAnsAt ℓ Pt hPtLe sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam
  have hSimCoinEq : simSessCoin ℓ Pt sP = simPrimCoin P_args.impl := by
    funext q'; rcases q' with u | pq <;> rfl
  obtain ⟨G_ctx, g, T_linked, D_linked, q_prim, hT_le, hQ_le, hD_le,
      hQPrim, hTgt, hEqG, hLeafEq⟩ := hWit
  let B_ram : PRGAdversary (BitVec 256 × BitVec 256) := fun rc => simulateQ (simSessCoin ℓ Pt sP) (g rc)
  refine ⟨B_ram,
    ⟨g, fun rc => isQueryBoundP_mono_nat (hQPrim rc) hQ_le,
      targetRAMWithin_mono hTgt (le_trans (Nat.le_add_right _ _) hT_le) hQ_le
        (le_trans (Nat.le_add_right _ _) hD_le), fun _ _ => rfl⟩,
    fun rc hrc => ?_⟩
  rw [prefixPrgAvg_pure]
  have h1 := eq_simPrimCoin_of_eqOnAnsAt P_args.impl hPrimShort (hEqG rc hrc)
  simp only [pure_bind] at h1
  have hEqProb : D_sem () rc = B_ram rc := by dsimp only [B_ram]; rw [hSimCoinEq, h1, hLeafEq () (by simp) rc]
  rw [hEqProb]

omit [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private structure LeafClosersFor (Pt : Type) [BitCodec Pt] (ℓ : ℕ) {Y : Type} (oa_ext : ProbComp Y)
    (OracleWit : ∀ {ιW : Type} (W : OracleSpec.{0, 0} ιW)
      [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)],
      (W.Domain → ℕ) → ℕ → (Y → OracleComp (unifSpec + W) Bool) → Prop)
    (CoinWit : (Y → PRGAdversary (BitVec 256 × BitVec 256)) → Prop)
    (P_out : SessLeafPreds Pt ℓ) (q : ℕ) : Prop where
  close_cka : ∀ D_sem, OracleWit (CkaG Pt) ckaAnsBudget (2 + 2 * q) D_sem →
    P_out.cka (prefixAdvAvg oa_ext D_sem)
  close_prng : ∀ D_sem, OracleWit (PrngG Pt) prngAnsBudget (min (2 + 2 * q) (q + 3)) D_sem →
    P_out.prng (prefixAdvAvg oa_ext D_sem)
  close_saltPrf : ∀ D_sem, OracleWit SaltPrfG saltPrfAnsBudget (fsQA q) D_sem →
    P_out.saltPrf (prefixPrfAvg oa_ext D_sem)
  close_multiWireOtcca : ∀ D_sem, OracleWit (MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ) (fsQA q) D_sem →
    P_out.multiWireOtcca (prefixAdvAvg oa_ext D_sem)
  close_extractPrf : ∀ D_sem, OracleWit (PtPrfG Pt) ptPrfAnsBudget (q + 1) D_sem →
    P_out.extractPrf (prefixPrfAvg oa_ext D_sem)
  close_chainPrg : ∀ D_sem, CoinWit D_sem → P_out.chainPrg (prefixPrgAvg oa_ext D_sem)
  close_rootPrg : ∀ D_sem, CoinWit D_sem → P_out.rootPrg (prefixPrgAvg oa_ext D_sem)
  close_expandPrg : ∀ D_sem, CoinWit D_sem → P_out.expandPrg (prefixPrgAvg oa_ext D_sem)

private theorem mkL2LeafClosers (sP : SessPrimBundle ℓ Pt) {w T_H D_H q c_H : ℕ}
    {OracleWit : ∀ {ιW : Type} (W : OracleSpec.{0, 0} ιW)
      [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)],
      (W.Domain → ℕ) → ℕ → (Unit → OracleComp (unifSpec + W) Bool) → Prop}
    {CoinWit : (Unit → PRGAdversary (BitVec 256 × BitVec 256)) → Prop}
    (hOr : ∀ {ιW : Type} (W : OracleSpec.{0, 0} ιW)
      [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
      (bChal : W.Domain → ℕ) (qMax : ℕ) (D_sem : Unit → OracleComp (unifSpec + W) Bool),
      OracleWit W bChal qMax D_sem →
      ∃ B_ram : OracleComp (unifSpec + W) Bool,
        IsQueryBoundP B_ram (fun q => q.isRight = true) qMax ∧
        SessOracleAdvRAMWithin ℓ Pt W bChal sP w T_H D_H qMax c_H B_ram ∧
        eqOnAnsAt (spec := W) bChal (prefixAdvAvg (pure ()) D_sem) B_ram)
    (hCo : ∀ (D_sem : Unit → PRGAdversary (BitVec 256 × BitVec 256)),
      CoinWit D_sem →
      ∃ B_ram : PRGAdversary (BitVec 256 × BitVec 256),
        SessPrgAdvRAMWithin ℓ Pt sP w T_H D_H c_H B_ram ∧
        ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
          prefixPrgAvg (pure ()) D_sem rc =ᵈ B_ram rc) :
    LeafClosersFor Pt ℓ (pure ()) OracleWit CoinWit
      (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q c_H) q where
  close_cka D_sem hWit :=
    let ⟨B_ram, hQB, hWithin, hEq⟩ := hOr (CkaG Pt) ckaAnsBudget _ D_sem hWit
    ⟨prefixAdvAvg (pure ()) D_sem, B_ram, AdvEq.refl _,
      isQueryBoundP_mono_pred hQB (by rintro (_ | _) h <;> simp at h ⊢) le_rfl, hWithin, hEq⟩
  close_prng D_sem hWit :=
    let ⟨B_ram, hQB, hWithin, hEq⟩ := hOr (PrngG Pt) prngAnsBudget _ D_sem hWit
    ⟨prefixAdvAvg (pure ()) D_sem, B_ram, AdvEq.refl _,
      isQueryBoundP_mono_pred hQB (by rintro (_ | _) h <;> simp at h ⊢) le_rfl, hWithin, hEq⟩
  close_saltPrf D_sem hWit := by
    obtain ⟨B_ram, _, hWithin, hEq⟩ := hOr SaltPrfG saltPrfAnsBudget _ D_sem hWit
    rw [prefixAdvAvg_pure] at hEq
    exact ⟨prefixPrfAvg (pure ()) D_sem, B_ram, AdvEq.refl _, hWithin, by simpa only [prefixPrfAvg_pure] using hEq⟩
  close_multiWireOtcca D_sem hWit :=
    let ⟨B_ram, _, hWithin, hEq⟩ := hOr (MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ) _ D_sem hWit
    ⟨prefixAdvAvg (pure ()) D_sem, B_ram, fun _ => by rfl, hWithin, hEq⟩
  close_extractPrf D_sem hWit := by
    obtain ⟨B_ram, _, hWithin, hEq⟩ := hOr (PtPrfG Pt) ptPrfAnsBudget _ D_sem hWit
    rw [prefixAdvAvg_pure] at hEq
    exact ⟨prefixPrfAvg (pure ()) D_sem, B_ram, AdvEq.refl _, hWithin, by simpa only [prefixPrfAvg_pure] using hEq⟩
  close_chainPrg D_sem hWit := hCo D_sem hWit
  close_rootPrg D_sem hWit := hCo D_sem hWit
  close_expandPrg D_sem hWit := hCo D_sem hWit

private def trivialSessLeafPreds (Pt : Type) (ℓ : ℕ) : SessLeafPreds Pt ℓ where
  cka _ := True; prng _ := True; chainPrg _ := True; rootPrg _ := True
  saltPrf _ := True; multiWireOtcca _ := True; expandPrg _ := True; extractPrf _ := True

private structure L2AdvPkg (ℓ w n qep q T_A D_A r_A Sp_A : ℕ)
    (p_A : RAMProgram r_A) (dOut : Bool) (A : SessAdv ℓ)
    (ansSess : (SessG ℓ).Domain → ℕ) : Prop where
  hWin : RAMWordWindow w
  hℓ : ℓ < 10 ^ 6
  hq32 : 2 * (q + 1) + 25002 < 2 ^ 32
  hW : RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) (sessionIOBound ℓ qep n)
  hFitsDA : Fits w D_A
  hAnsPos : ∀ gq, 1 ≤ ansSess gq
  hAnsLe : ∀ gq, ansSess gq ≤ sessionGameAnsBound ℓ qep n
  hAq : MakesAtMostQueries A q
  hFitQ : AllQueriesFit n A
  hBitsA : ramProgramBits p_A + (BitCodec.encode dOut).length ≤ D_A
  hHaltsA : RAMPhaseHaltsStepAt (SessG ℓ) w p_A T_A q Sp_A ansSess
    (fun touched => ∀ a ∈ touched, a < 4 * bankSz w)
    (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
    (RAMSnapshot.empty r_A) []
  hCanonA : RAMPhaseCanonQueriesWhere (SessG ℓ) w
    (fun rawLen bs => rawLen ≤ n ∧ ∃ gq : (SessG ℓ).Domain, bs = BitCodec.encode gq)
    p_A T_A ansSess (RAMSnapshot.empty r_A) []
  hEqA : eqOnAnsAt (spec := SessG ℓ) ansSess
    (evalOracleRAM w RAMMacros.none p_A dOut T_A ()) A

/-- **Constructive L2 `SessionChainEnv` Constructor (`sessionChainEnv_l2_core`):** -/
private def sessionChainEnv_l2_core (bCap : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hLawPt : LawfulBitCodec Pt) (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (sP : SessPrimBundle ℓ Pt) (hNEPrim : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bCap)
    (hPrimShort : ∀ pq a,
      a ∈ support ((⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩ :
        SessPrimArgs ℓ Pt).impl pq) →
      ShortAnsAt (sessPrimSpec ℓ Pt) bCap pq a)
    (idA idB : IdentityKey) (s : BitVec 256)
    {w n qep q T_A D_A r_A Sp_A : ℕ} {p_A : RAMProgram r_A} {dOut : Bool} {A : SessAdv ℓ}
    {ansSess : (SessG ℓ).Domain → ℕ}
    (H : L2AdvPkg ℓ w n qep q T_A D_A r_A Sp_A p_A dOut A ansSess)
    (P_leaf : SessLeafPreds Pt ℓ)
    (lc : LeafClosersFor Pt ℓ (pure ())
      (fun W _ _ bW qMax D => SessOracleWitAt (sessPrimSpec ℓ Pt) bCap W bW
        (⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩ : SessPrimArgs ℓ Pt).impl
        (pure ()) id (pure ()) ℓ w n qep q T_A D_A 0 (2 ^ 60) qMax D)
      (fun D => SessCoinWitAt (sessPrimSpec ℓ Pt) bCap
        (⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩ : SessPrimArgs ℓ Pt).impl
        (pure ()) id (fun _ => pure ()) ℓ w n qep q T_A D_A 0 (2 ^ 60) D)
      P_leaf q) :
    let P_args : SessPrimArgs ℓ Pt := ⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩
    SessionChainEnv (Ctx := Unit) (sessPrimSpec ℓ Pt) bCap P_args P_args.impl
      w n qep q q T_A D_A 0 0 n (sessionGameAnsBound ℓ qep n) r_A
      (pure ()) (fun _ => idA) (fun _ => idB) (fun _ => s) (fun _ => A) P_leaf bCap := by
  intro P_args
  let T_H := sessionTimeH ℓ qep q T_A n
  let nAns := sessionGameAnsBound ℓ qep n
  let nIO := sessionIOBound ℓ qep n
  let slotWords := sessionChainSlotWords w ℓ q nIO
  let ctxBits := BitCodec.encode (idA, (idB, s))
  obtain ⟨G_geom, hTH_bank, hwTH, hBufFit⟩ := sessionChainGeom_of_widthOK H.hWin H.hℓ le_rfl H.hW
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw64 : 64 ≤ w := G_geom.hw_lo
  have hPow := G_geom.pow_eq
  have hnAns_le : nAns ≤ nIO := by dsimp [nAns, nIO]; unfold sessionIOBound; omega
  have hn_le : n ≤ nIO := by dsimp [nIO]; unfold sessionIOBound sessionGameAnsBound; omega
  have hnAns_pos : 1 ≤ nAns := by dsimp [nAns]; unfold sessionGameAnsBound sessionAnsSlack; omega
  obtain ⟨hSlotTot, hFitTot2, _⟩ := hBufFit (n + nAns + 1) (by omega)
  have hFitTot : Fits w (n + nAns + 1) := by unfold Fits at hFitTot2 ⊢; omega
  have hCtxLen : ctxBits.length = 768 := encode_prefixCtx_length (idA, (idB, s))
  obtain ⟨hSlot768, _, _⟩ := hBufFit 768 (le_bufBound_of_le_768 le_rfl)
  change wordsFor w 768 ≤ slotWords at hSlot768
  have hSlotCtx : wordsFor w ctxBits.length ≤ slotWords := by rw [hCtxLen]; exact hSlot768
  have hSlot512 : wordsFor w 512 ≤ 2 * slotWords :=
    le_trans (wordsFor_mono w (by decide : 512 ≤ 768))
      (le_trans hSlot768 (Nat.le_mul_of_pos_left _ (by decide)))
  have hBank512 : 1 + wordsFor w 512 ≤ 4 * bankSz w := by
    have := wordsFor_512_le_8 hw64; have := G_geom.bank_ge_four; omega
  have hPackCtxLe : (packBits w ctxBits).length ≤ 12 := by
    rw [packBits_length hw0, hCtxLen]; unfold wordsFor
    simp only [show ¬ w = 0 by omega, ↓reduceIte]
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hw0).2 (by omega))
  have hProgSumLe : (p_A.map ramInstrBits).sum ≤ D_A := by have := H.hBitsA; unfold ramProgramBits at this; omega
  have hNfbRA : natFieldBits r_A ≤ D_A := by have := H.hBitsA; unfold ramProgramBits at this; omega
  have hSitesLt : (advQuerySitesAux 0 p_A).length < 2 ^ w := by
    have := advQuerySitesAux_len_le 0 p_A; have := length_le_ramInstrBits_sum p_A
    have := H.hFitsDA; unfold Fits at this; omega
  let CE := coinTopEnv_l2 (sessPrimSpec ℓ Pt) bCap
  let mkSub {ιOut : Type} {spec_out : OracleSpec.{0, 0} ιOut}
      [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
      {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
      (AE : AmbEnv (sessPrimSpec ℓ Pt) bCap (sessPrimSpec ℓ Pt) bCap spec_out ansOut mode clsP) :
      AdvSubWhere (G := SessG ℓ) AE ansSess n (fun _ => True) Unit r_A w slotWords
        (ctxExtendedInitP0 w slotWords (fun _ => ctxBits) (fun _ => emptyBank0InitP0 w) ()) 0 :=
    advSubWeakenInit (fun h => h.1) (advSubToWhere
      (advSubOfGameAdvAt AE (lawful_sessG_domain ℓ) ansSess H.hAnsLe p_A dOut A G_geom le_rfl
        hSlotTot hFitTot hSitesLt H.hHaltsA H.hCanonA H.hEqA H.hFitQ))
  let subCoin := fun () => mkSub CE.AE
  let skel₀ : SubSkel r_A := skelOfAdvSub (subCoin ())
  have hSkelCodeLe : skel₀.codeLen ≤ 2 * D_A + 200 := by
    dsimp only [skel₀, skelOfAdvSub, subCoin, mkSub, advSubWeakenInit, advSubToWhere, advSubOfGameAdvAt]
    have hU := compileAdvUnit_len_le_two_bits (r_A := r_A) 0 0 0 0 p_A; omega
  have hFitsCap : Fits w (0 + sessionPrimCap ℓ qep q) := by
    have hParts := sessionTimeH_ge_parts ℓ qep q T_A n
    have hCapLe : sessionPrimCap ℓ qep q ≤ T_H := by dsimp only [T_H]; unfold sessionPrimCap; omega
    unfold Fits; rw [← hPow]; omega
  have hProlTime : ∀ k ≤ 150, ∀ extra : ℕ,
      k + ((T_A + q * (63 * n + 21 * nAns + 2 * w + 40) + 10) + extra) ≤
        T_A + q * (84 * (nIO + 1) + 1600) + extra + 1000 := fun k hk extra => by
    have hw192 : w ≤ 192 := H.hWin.2
    have := Nat.mul_le_mul_left q (by omega : 63 * n + 21 * nAns + 2 * w + 40 ≤ 84 * (nIO + 1) + 1600)
    omega
  have hBaseEq : ∀ {ιOut : Type} {spec_out : OracleSpec.{0, 0} ιOut}
      [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
      {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
      (AE : AmbEnv (sessPrimSpec ℓ Pt) bCap (sessPrimSpec ℓ Pt) bCap spec_out ansOut mode clsP),
      eqOnAnsAt (spec := SessG ℓ) ansSess
        (simulateQ (simPrimAdv P_args.impl (SessG ℓ)) ((mkSub AE).comp ())) A := fun _ => by
    dsimp only [mkSub, advSubWeakenInit, advSubToWhere, advSubOfGameAdvAt]
    rw [simulateQ_simPrimAdv_liftGameToPrim]; rfl
  exact
    { hLawPt := hLawPt, hPtLe := hPtLe, hNEPrim := hNEPrim, hNES₀ := hNEPrim
      hWin := H.hWin, hℓ := H.hℓ, hq32 := H.hq32, hqInst := le_rfl
      hnRed := hn_le, hnAns := hnAns_le, hnAnsPos := hnAns_pos
      ansSessPkg := ⟨ansSess, H.hAnsPos, H.hAnsLe⟩
      hW := H.hW, hFitsDB := H.hFitsDA, hFitsCExec := hFitsCap, hc_exec_le := le_rfl
      ctxOf := fun _ => (idA, (idB, s)), dfltCtx := (), f_ctx := id, hCtxEq := fun _ _ => rfl
      initP0_core := fun _ => emptyBank0InitP0 w
      hInitCorePres := fun _ hInit hM hR =>
        ⟨fun a ha => (hM a ha).trans (hInit.1 a ha), fun k => (hR k).trans (hInit.2 k)⟩
      AE_adv := fun W_leaf _ _ bChal => ambEnv_l2Adv (sessPrimSpec ℓ Pt) W_leaf bCap bChal
      hLiftSupp_adv := fun W_leaf _ _ bChal => ambEnvLiftSupp_l2Adv (sessPrimSpec ℓ Pt) W_leaf bCap bChal
      hSimAmbEq_adv := fun _ _ _ _ => rfl
      hSem_adv := fun W_leaf _ _ bChal =>
        sessAmbAdvSem_l2Adv (sessPrimSpec ℓ Pt) W_leaf bCap bChal P_args.impl hPrimShort
      CE_coin := CE
      hLiftSupp_coin := ambEnvLiftSupp_l2Coin (sessPrimSpec ℓ Pt) bCap
      hSem_coin := sessCoinTopSem_l2 (sessPrimSpec ℓ Pt) bCap P_args.impl hPrimShort
      baseSkel := skel₀
      hBaseCallers := by
        dsimp [skel₀, skelOfAdvSub, subCoin, mkSub, advSubWeakenInit, advSubToWhere, advSubOfGameAdvAt]; decide
      hBaseCodeLen := hSkelCodeLe
      baseTime := fun _ => (subCoin ()).timeBudget
      baseSub_adv := fun W_leaf _ _ bChal _ => mkSub (ambEnv_l2Adv (sessPrimSpec ℓ Pt) W_leaf bCap bChal)
      baseSub_coin := subCoin
      hBaseMatch_adv := fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      hBaseMatch_coin := fun () => subMatchesSkel_self _
      hBaseInstr_dflt := le_rfl
      hBaseAIn_adv := fun _ _ _ _ _ => rfl
      hBaseAIn_coin := fun _ => rfl
      hBaseTime_adv := fun _ _ _ _ _ => le_rfl
      hBaseTime_coin := fun _ => le_rfl
      hBaseAq := fun _ _ => H.hAq
      hBaseFit := fun _ _ => H.hFitQ
      hBaseEq_adv := fun _ _ _ _ () _ => hBaseEq _
      hBaseEq_coin := fun () _ => hBaseEq _
      prolAdvComp := fun _ => pure ()
      prolCoinComp := fun _ => pure ()
      prolAdv := fun _ _ _ _ _ hd callerBase _ chainExtraTime q_chain =>
        l2AdvPrologue G_geom hd callerBase ((subCoin ()).timeBudget + chainExtraTime)
          (0 + q_chain) ctxBits hSlotCtx
      prolCoin := fun _ hd callerBase _ chainExtraTime q_chain =>
        l2CoinPrologue G_geom hd callerBase ((subCoin ()).timeBudget + chainExtraTime)
          (0 + q_chain) hSlot512 hBank512 ctxBits hSlotCtx
      hProlAdv_comp := fun _ _ _ _ _ _ _ _ _ _ => rfl
      hProlCoin_comp := fun _ _ _ _ _ _ _ => rfl
      hProlAdv_bounds := fun _ _ _ _ _ _ _ _ _ _ =>
        ⟨rfl, by dsimp [l2AdvPrologue]; decide, by change 3 * (packBits w ctxBits).length + 1 ≤ _; omega,
         by change natFieldBits r_A + 500 * (3 * (packBits w ctxBits).length + 1) +
              (512 * (p_A.map ramInstrBits).sum + 53456) ≤ _; unfold ramLinkFactor; omega,
         fun () => le_rfl, hProlTime (3 * (packBits w ctxBits).length + 1) (by omega) _⟩
      hProlCoin_bounds := fun _ _ _ _ _ _ =>
        have hw512 := wordsFor_512_le_8 hw64
        ⟨rfl, by dsimp [l2CoinPrologue]; decide, by change 18 + 3 * (packBits w ctxBits).length ≤ _; omega,
         by change natFieldBits r_A + 500 * (18 + 3 * (packBits w ctxBits).length) +
              (512 * (p_A.map ramInstrBits).sum + 53456) ≤ _; unfold ramLinkFactor; omega,
         fun () => le_rfl, hProlTime (11 * wordsFor w 512 + 3 * (packBits w ctxBits).length + 13) (by omega) _⟩
      hProlAdv_noChal := fun _ _ _ _ => by simp
      hProlAdv_qb := fun _ _ _ _ _ _ h0 => by
        simp only [pure_bind, Nat.zero_add]
        simpa only [Nat.zero_add] using h0 () 0
          (isQueryBoundP_mono_pred (isQueryBoundP_restrictAnsAt_liftGameToPrim (sessPrimSpec ℓ Pt) (SessG ℓ) bCap ansSess A)
            (by rintro (_ | (_ | _)) hq <;> simp at hq ⊢) le_rfl)
      hProlCoin_qb := fun _ _ _ h0 => by
        simp only [pure_bind, Nat.zero_add]
        simpa only [Nat.zero_add] using h0 () 0
          (isQueryBoundP_mono_pred (isQueryBoundP_restrictAnsAt_liftGameToPrim (sessPrimSpec ℓ Pt) (SessG ℓ) bCap ansSess A)
            (by rintro (_ | (_ | _)) hq <;> simp at hq ⊢) le_rfl)
      close_cka := lc.close_cka, close_prng := lc.close_prng, close_saltPrf := lc.close_saltPrf
      close_multiWireOtcca := lc.close_multiWireOtcca, close_extractPrf := lc.close_extractPrf
      close_chainPrg := lc.close_chainPrg, close_rootPrg := lc.close_rootPrg
      close_expandPrg := lc.close_expandPrg }

def sessionChainEnv_l2
    (hLawPt : LawfulBitCodec Pt) (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (sP : SessPrimBundle ℓ Pt) (idA idB : IdentityKey) (s : BitVec 256)
    {w n qep q T_A D_A r_A Sp_A : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (_hnMin : sessionWireMin ≤ n)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) (sessionIOBound ℓ qep n))
    (hFitsDA : Fits w D_A) (p_A : RAMProgram r_A) (dOut : Bool) (A : SessAdv ℓ)
    (hAq : MakesAtMostQueries A q) (hFitQ : AllQueriesFit n A)
    (hBitsA : ramProgramBits p_A + (BitCodec.encode dOut).length ≤ D_A)
    (hHaltsA : RAMPhaseHaltsStepAt (SessG ℓ) w p_A T_A q Sp_A (fun _ => sessionGameAnsBound ℓ qep n)
      (fun touched => ∀ a ∈ touched, a < 4 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty r_A) [])
    (hCanonA : RAMPhaseCanonQueriesWhere (SessG ℓ) w
      (fun rawLen bs => rawLen ≤ n ∧ ∃ gq : (SessG ℓ).Domain, bs = BitCodec.encode gq)
      p_A T_A (fun _ => sessionGameAnsBound ℓ qep n) (RAMSnapshot.empty r_A) [])
    (hEqA : eqOnAnsAt (spec := SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n)
      (evalOracleRAM w RAMMacros.none p_A dOut T_A ()) A) :
    let P_args : SessPrimArgs ℓ Pt := ⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩
    let T_H := sessionTimeH ℓ qep q T_A n
    let D_H := sessionDescH (2 ^ 60) D_A
    SessionChainEnv (Ctx := Unit) (sessPrimSpec ℓ Pt) (sessPrimAnsBudget ℓ) P_args P_args.impl
      w n qep q q T_A D_A 0 0 n (sessionGameAnsBound ℓ qep n) r_A
      (pure ()) (fun _ => idA) (fun _ => idB) (fun _ => s) (fun _ => A)
      (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q (sessionPrimCap ℓ qep q))
      (sessPrimAnsBudget ℓ) :=
  sessionChainEnv_l2_core (sessPrimAnsBudget ℓ) hLawPt hPtLe sP
    (shortAnsNonemptyAt_sessPrim ℓ Pt hPtLe sP)
    (sessPrimImpl_shortAnsAt ℓ Pt hPtLe sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam)
    idA idB s ⟨hWin, hℓ, hq32, hW, hFitsDA,
      fun _ => by unfold sessionGameAnsBound sessionAnsSlack; omega, fun _ => le_rfl,
      hAq, hFitQ, hBitsA, hHaltsA, hCanonA, hEqA⟩
    (sessAbstractLeafPredsEqOn ℓ Pt sP w (sessionTimeH ℓ qep q T_A n) (sessionDescH (2 ^ 60) D_A) q
      (sessionPrimCap ℓ qep q))
    (mkL2LeafClosers sP
      (fun W _ _ bW _ _ hWit => l2_oracleLeaf_close W bW hPtLe sP
        (by dsimp only [SessOracleWitAt] at hWit; rwa [Nat.zero_add] at hWit))
      (fun _ hWit => l2_coinLeaf_close hPtLe sP
        (by dsimp only [SessCoinWitAt] at hWit; rwa [Nat.zero_add] at hWit)))

section LeafClosersAtDefs

variable
  {ι₀ Ctx Y : Type} {S₀ : OracleSpec.{0, 0} ι₀}
  [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
  {bS₀ : S₀.Domain → ℕ} {P_args : SessPrimArgs ℓ Pt} {ambImpl : QueryImpl S₀ ProbComp}
  {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
  {oa_ext : ProbComp Y} {idA_ext idB_ext : Y → IdentityKey} {s_ext : Y → BitVec 256}
  {A_ext : Y → SessAdv ℓ} {P_leaf : SessLeafPreds Pt ℓ}
  {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
  (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
    c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim)

private abbrev UnguardedLeafClosersAt (D_sess : ℕ) (P_out : SessLeafPreds Pt ℓ) :=
  LeafClosersFor Pt ℓ oa_ext
    (fun W _ _ bW qMax D => SessOracleWitAt S₀ bS₀ W bW ambImpl oa_ext E.f_ctx (E.prolAdvComp W)
      ℓ w n qep qInst T_base D_base c_base D_sess qMax D)
    (fun D => SessCoinWitAt S₀ bS₀ ambImpl oa_ext E.f_ctx E.prolCoinComp
      ℓ w n qep qInst T_base D_base c_base D_sess D)
    P_out q

private theorem UnguardedLeafClosersAt.ofEnv : UnguardedLeafClosersAt E (2 ^ 60) P_leaf :=
  ⟨E.close_cka, E.close_prng, E.close_saltPrf, E.close_multiWireOtcca, E.close_extractPrf,
   E.close_chainPrg, E.close_rootPrg, E.close_expandPrg⟩

private abbrev GuardedLeafClosersAt (D_sess : ℕ) {P_gh : SessLeafPreds Pt ℓ}
    (gh : GuardedChainHooks E P_gh) (P_out : SessLeafPreds Pt ℓ) :=
  LeafClosersFor Pt ℓ oa_ext
    (fun W _ _ bW qMax D => GuardedOracleWitAt S₀ bS₀ gh.bS₀_head W bW ambImpl oa_ext E.f_ctx
      (E.prolAdvComp W) ℓ w n qep qInst T_base D_base c_base D_sess qMax D)
    (fun D => GuardedCoinWitAt S₀ bS₀ gh.bS₀_head ambImpl oa_ext E.f_ctx E.prolCoinComp
      ℓ w n qep qInst T_base D_base c_base D_sess D)
    P_out q

end LeafClosersAtDefs

/-- **Constructive L2 `SessionChainEnv` + `GuardedChainHooks` + `GuardedLeafClosersAt D_sess`
Triple at `sessPrimAllCapBudget ℓ`.** -/
private def sessionChainEnv_l2_allCapBudget (D_sess : ℕ)
    (hLawPt : LawfulBitCodec Pt)
    {kPt : ℕ} (hkPt : kPt ≤ 512) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (sP : SessPrimBundle ℓ Pt) (idA idB : IdentityKey) (s : BitVec 256)
    {w n qep q T_A D_A r_A Sp_A : ℕ} (hrA : r_A + 4096 < immCapC)
    {p_A : RAMProgram r_A} {dOut : Bool} {A : SessAdv ℓ} {ansSess : (SessG ℓ).Domain → ℕ}
    (H : L2AdvPkg ℓ w n qep q T_A D_A r_A Sp_A p_A dOut A ansSess) :
    let P_args : SessPrimArgs ℓ Pt := ⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩
    let T_H := sessionTimeH ℓ qep q T_A n
    let D_H := sessionDescH D_sess D_A
    Σ (E : SessionChainEnv (Ctx := Unit) (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)
        P_args P_args.impl w n qep q q T_A D_A 0 0 n (sessionGameAnsBound ℓ qep n) r_A
        (pure ()) (fun _ => idA) (fun _ => idB) (fun _ => s) (fun _ => A)
        (trivialSessLeafPreds Pt ℓ) (sessPrimAllCapBudget ℓ)),
      { gh : GuardedChainHooks E (trivialSessLeafPreds Pt ℓ) //
        GuardedLeafClosersAt E D_sess gh
          (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q (sessionPrimCap ℓ qep q)) ∧
        E.ansSess = ansSess } := by
  intro P_args T_H D_H
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPtEq p).le.trans hkPt
  let bCap : (sessPrimSpec ℓ Pt).Domain → ℕ := sessPrimAllCapBudget ℓ
  let nAns := sessionGameAnsBound ℓ qep n
  have hw0 : 0 < w := pos_of_ramWordWindow H.hWin
  let E : SessionChainEnv (Ctx := Unit) (sessPrimSpec ℓ Pt) bCap
      P_args P_args.impl w n qep q q T_A D_A 0 0 n nAns r_A
      (pure ()) (fun _ => idA) (fun _ => idB) (fun _ => s) (fun _ => A)
      (trivialSessLeafPreds Pt ℓ) bCap :=
    sessionChainEnv_l2_core bCap hLawPt hPtLe sP
      (shortAnsNonemptyAt_sessPrimAllCapBudget hPtLe)
      (sessPrimImpl_shortAnsAt_allCapBudget (ℓ := ℓ) hPtLe sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam)
      idA idB s H (trivialSessLeafPreds Pt ℓ)
      ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial,
       fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩
  let mkGuardB {ιT : Type} {T : OracleSpec.{0, 0} ιT}
      [BitCodec T.Domain] [BitCodec (Σ q : T.Domain, T.Range q)]
      (bT : T.Domain → ℕ) (isSc : T.Domain → Bool)
      {fT : T.Domain → Option (sessPrimSpec ℓ Pt).Domain}
      {cP : Fin 4 → T.Domain → Bool}
      (mkB : ∀ {X qC wEx}, AmbPrimWords fT bT w (guardQWordsMax ℓ qep q n) X qC wEx →
        CompGuardBudget (cP 0) isSc (guardQLenMax w ℓ qep q n) w X (2885 * qC + 3 * wEx))
      {baseSub : Unit → OracleComp (unifSpec + (sessPrimSpec ℓ Pt + SessG ℓ)) Bool}
      (hBase : baseSub () = simulateQ (liftGameToPrim (sessPrimSpec ℓ Pt) (SessG ℓ)) A)
      {run : Unit → OracleComp (unifSpec + T) Bool} {q_chain wEx_chain : ℕ}
      (hqC : q_chain ≤ 3 * sessionCostSum ℓ qep q)
      (hwExC : wEx_chain ≤ 192 * sessionCostSum ℓ qep q + 32 * ((q + 3) * (sessionIOBound ℓ qep n + 1)))
      (h0 : ∀ o q_sub wEx_sub,
        AmbPrimWords (s0OfSum (S₀ := sessPrimSpec ℓ Pt) (G := SessG ℓ))
          (ansBudgetSum bCap E.ansSess) w (guardQWordsMax ℓ qep q n)
          (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + SessG ℓ) (ansBudgetSum bCap E.ansSess))
            (baseSub o)) q_sub wEx_sub →
        AmbPrimWords fT bT w (guardQWordsMax ℓ qep q n)
          (simulateQ (restrictAnsAt (spec := T) bT) (run o))
          (q_sub + q_chain) (wEx_sub + wEx_chain)) :
      CompGuardBudget (cP 0) isSc (guardQLenMax w ℓ qep q n) w
        (simulateQ (restrictAnsAt (spec := T) bT) (pure () >>= run)) (guardChainB0 ℓ qep q n 0) := by
    rw [pure_bind]
    have hRun := h0 () 0 0 (by
      rw [hBase]
      exact ambPrimWords_liftGameToPrim (sessPrimSpec ℓ Pt) (SessG ℓ) bCap E.ansSess w _ A)
    simp only [Nat.zero_add] at hRun
    exact compGuardBudget_mono (by unfold guardChainB0; omega) (mkB hRun)
  let gh : GuardedChainHooks E (trivialSessLeafPreds Pt ℓ) :=
    { bS₀_head := sessPrimAnsBudget ℓ, kPt := kPt, hkPt := hkPt, hPtEq := hPtEq
      kindAdv := .l2Adv, kindCoin := .l2Coin
      hNE_head := shortAnsNonemptyAt_sessPrim ℓ Pt hPtLe sP, hrA := hrA
      isScannedCoin := isScannedL2Coin ℓ, hSpecCoin := guardClass0Spec_l2Coin ℓ Pt
      isScannedAdv := fun _ => isScannedL2Adv ℓ
      hSpecAdv := fun W_leaf _ _ bChal => guardClass0Spec_l2Adv ℓ Pt W_leaf bChal
      hLiftW_adv := fun W_leaf _ _ bChal =>
        ambEnvLiftWords_l2Adv (sessPrimSpec ℓ Pt) W_leaf bCap bChal w (guardQWordsMax ℓ qep q n)
      hLiftW_coin := ambEnvLiftWords_l2Coin (sessPrimSpec ℓ Pt) bCap w (guardQWordsMax ℓ qep q n)
      hLiftW_topCoin := coinTopEnvLiftWords_l2 (sessPrimSpec ℓ Pt) bCap w (guardQWordsMax ℓ qep q n)
      B_exec := 0, hBExecLe := Nat.zero_le _
      hProlAdv_guardB := fun {_} W_leaf _ _ bChal _ {_ _} hqC hwExC h0 =>
        mkGuardB (ansBudgetSum bCap bChal) (isScannedL2Adv ℓ) (cP := clsPredTwoSum)
          (compGuardBudget_of_ambPrimWords_adv (isScannedL2Adv ℓ) hw0) rfl hqC hwExC h0
      hProlCoin_guardB := fun _ _ _ {_ _} hqC hwExC h0 =>
        mkGuardB bCap (isScannedL2Coin ℓ) (cP := clsPredOne)
          (compGuardBudget_of_ambPrimWords_coin (isScannedL2Coin ℓ) hw0) rfl hqC hwExC h0
      close_cka := fun _ _ => trivial, close_prng := fun _ _ => trivial
      close_saltPrf := fun _ _ => trivial, close_multiWireOtcca := fun _ _ => trivial
      close_extractPrf := fun _ _ => trivial, close_chainPrg := fun _ _ => trivial
      close_rootPrg := fun _ _ => trivial, close_expandPrg := fun _ _ => trivial }
  refine ⟨E, ⟨gh, ?_, rfl⟩⟩
  exact mkL2LeafClosers sP
    (fun W _ _ bW _ _ hWit => l2_guardOracleLeaf_close W bW hPtLe sP
      (by dsimp only [GuardedOracleWitAt] at hWit; rwa [Nat.zero_add] at hWit))
    (fun _ hWit => l2_guardCoinLeaf_close hPtLe sP
      (by dsimp only [GuardedCoinWitAt] at hWit; rwa [Nat.zero_add] at hWit))

end L2EnvBuilders

/-! ### Witness-First Real-Hook `X25519Pt` Satisfiability for `SessionChainEnv` -/

/-- Concrete 2-instruction `[.const 1 1, .halt 0 1]` native `SessG ℓ` adversary program outputting
`[false]` (`witSessAdv ℓ`) in `3 ≤ 4` steps with `0` queries. -/
@[expose] def witSessAdv (ℓ : ℕ) : SessAdv ℓ :=
  (pure false : OracleComp (unifSpec + SessG ℓ) Bool)

private def witSessAdvProg : RAMProgram 2 :=
  [ .const 1 1, .halt 0 1 ]

private theorem witSessAdvProg_spec {ℓ w n q : ℕ} {ansBudget : (SessG ℓ).Domain → ℕ}
    (hWin : RAMWordWindow w) :
    MakesAtMostQueries (witSessAdv ℓ) q ∧
    AllQueriesFit n (witSessAdv ℓ) ∧
    ramProgramBits witSessAdvProg + (BitCodec.encode false).length ≤ 1024 ∧
    RAMPhaseHaltsStepAt (SessG ℓ) w witSessAdvProg 4 q 4 ansBudget
      (fun touched => ∀ a ∈ touched, a < 4 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty 2) [] ∧
    RAMPhaseCanonQueriesWhere (SessG ℓ) w
      (fun rawLen bs => rawLen ≤ n ∧ ∃ gq : (SessG ℓ).Domain, bs = BitCodec.encode gq)
      witSessAdvProg 4 ansBudget (RAMSnapshot.empty 2) [] ∧
    eqOnAnsAt (spec := SessG ℓ) ansBudget
      (evalOracleRAM w RAMMacros.none witSessAdvProg false 4 ()) (witSessAdv ℓ) := by
  obtain ⟨hw64, _⟩ := hWin
  have hw0 : 0 < w := by omega
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hBankGe4 : 4 ≤ bankSz w :=
    le_trans (by decide : 4 ≤ 2 ^ 60) (Nat.pow_le_pow_right (by decide) (by omega))
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  have hFit1 : Fits w 1 := lt_of_lt_of_le (by decide : 1 < 2 ^ 64) hPow64
  have hWf1 : wordsFor w 1 = 1 := by
    unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte, show 1 + w - 1 = w by omega, Nat.div_self hw0]
  let c₀ : RAMCfg 2 := RAMCfg.mk 0 ⟨fun _ => 0, writeWords (fun _ => 0) 0 [0]⟩ 0 0 (Finset.range 1)
  have hLoad : ramLoad w (RAMSnapshot.empty 2) [] = some c₀ := by
    unfold ramLoad RAMSnapshot.empty MainSecurity.RAMData.zero; rw [packBits_nil]; simp [hFit0, hFit1, c₀]
  let d₁ := c₀.data.set 1 1
  let c₁ : RAMCfg 2 := RAMCfg.mk 1 d₁ 1 0 (Finset.range 1)
  let c₂ : RAMCfg 2 := RAMCfg.mk 1 d₁ 3 0 (Finset.range 1 ∪ Finset.Ico 0 1)
  have hs0 : ramStepWithin (spec := SessG ℓ) w RAMMacros.none 4 witSessAdvProg c₀ = pure (.next c₁) := by
    simp [ramStepWithin, ramStep, witSessAdvProg, c₀, c₁, d₁, ramInstrPreCost, hFit1]
  have hUnp0 : unpackWords w (writeWords (fun _ => 0) 0 [0]) 0 1 = [false] := by
    have hm0 : writeWords (fun _ => 0) 0 [0] 0 = 0 := by unfold writeWords; simp
    unfold unpackWords; rw [hWf1]
    simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.zero_add, hm0]
    unfold MainSecurity.wordBits; cases w with | zero => omega | succ w' => simp
  have hs1 : ramStepWithin (spec := SessG ℓ) w RAMMacros.none 4 witSessAdvProg c₁ = pure (.halt [false] c₂) := by
    simp [ramStepWithin, ramStep, witSessAdvProg, c₁, c₂, d₁, c₀, MainSecurity.RAMData.set,
      ramInstrPreCost, hWf1, hFit1, hUnp0]
  have hTc₀ : ∀ a ∈ c₀.touched, a < 4 * bankSz w := fun a ha => by simp [c₀] at ha; subst ha; omega
  have hTc₂ : ∀ a ∈ c₂.touched, a < 4 * bankSz w := fun a ha => by simp [c₂] at ha; subst ha; omega
  have hCard₂ : c₂.touched.card ≤ 4 :=
    le_trans (Finset.card_le_card (t := {0}) (fun a ha => by simp [c₂] at ha ⊢; exact ha)) (by simp)
  have hBits : ramProgramBits witSessAdvProg + (BitCodec.encode false).length ≤ 1024 := by
    have b0 := natFieldBits_le_of_lt_pow (k := 2) (by decide : 0 < 2 ^ 2)
    have b1 := natFieldBits_le_of_lt_pow (k := 2) (by decide : 1 < 2 ^ 2)
    have b2 := natFieldBits_le_of_lt_pow (k := 2) (by decide : 2 < 2 ^ 2)
    dsimp only [witSessAdvProg, ramProgramBits, List.length_cons, List.length_nil, List.map,
      List.sum_cons, List.sum_nil, ramInstrBits]
    change natFieldBits 2 + natFieldBits 2 +
      ((4 + natFieldBits 1 + natFieldBits 1) + (4 + natFieldBits 0 + natFieldBits 1) + 0) + 1 ≤ 1024
    omega
  have hPureSt : ∀ {α : Type} {m : OracleComp (unifSpec + SessG ℓ) α} {a : α},
      m = pure a → ∀ x ∈ supportAnsAt ansBudget m, x = a := fun hm x hx => by
    have hs := supportAnsAt_subset_support ansBudget _ hx
    rw [hm, support_pure, Set.mem_singleton_iff] at hs; exact hs
  refine ⟨isQueryBoundP_pure _ _ _, trivial, hBits, ?_, ?_, ?_⟩
  · refine ⟨c₀, hLoad, by simp [c₀], by simp [c₀], by simp [c₀], hTc₀,
      by simp [ramQueryPreOK, witSessAdvProg, c₀], fun st hst => ?_⟩
    rcases hPureSt hs0 st hst with rfl
    refine ⟨by simp [c₁], by simp [c₁], by simp [c₁], hTc₀,
      by simp [ramQueryPreOK, witSessAdvProg, c₁], fun st hst => ?_⟩
    rcases hPureSt hs1 st hst with rfl; exact ⟨by simp [c₂], by simp [c₂], hCard₂, hTc₂, false, [], rfl⟩
  · intro cInit hL; rw [hLoad] at hL; injection hL with hEq; subst hEq
    refine ⟨by simp [witSessAdvProg, c₀], fun st hst => ?_⟩
    rcases hPureSt hs0 st hst with rfl
    refine ⟨by simp [witSessAdvProg, c₁], fun st hst => ?_⟩
    rcases hPureSt hs1 st hst with rfl; trivial
  · unfold eqOnAnsAt evalOracleRAM MainSecurity.ramRunPhase
    rw [show BitCodec.encode () = [] from rfl, hLoad]
    dsimp only [MainSecurity.ramRunWithin]; rw [hs0, pure_bind]; dsimp only; rw [hs1, pure_bind]; rfl

theorem witSessAdv_gameAdvRAMWithinAt {ℓ w n q : ℕ} {ansBudget : (SessG ℓ).Domain → ℕ}
    (hWin : RAMWordWindow w) :
    MakesAtMostQueries (witSessAdv ℓ) q ∧
    GameAdvRAMWithinAt (SessGA ℓ) (4 * 2 ^ (w - 4)) w n ansBudget 4 q 1024 (witSessAdv ℓ) := by
  obtain ⟨hAq, hFit, hBits, hH, hC, hE⟩ :=
    witSessAdvProg_spec (ℓ := ℓ) (w := w) (n := n) (ansBudget := ansBudget) (q := q) hWin
  refine ⟨hAq, ⟨4, ⟨2, witSessAdvProg, false, hBits, fun () _ => ⟨hH, hC, hE⟩⟩⟩, hFit⟩

end ChainEnvAndWitnesses


/-! ## §3. Inductive `8`-Hop Chain Engine & `sessMixMapsPurePreds_of_phaseSpecs` -/

section InductiveChainEngine

/-- Monotonicity of all 5 Session per-layer native cost budgets under `q ≤ qInst`, together with
each layer's `≤ sessionCostSum ℓ qep qInst` bound and the worst-case `8`-hop sum `≤ 3 * sessionCostSum`. -/
theorem sessionLayerBudgets_le {ℓ qep q qInst : ℕ} (hq : q ≤ qInst) :
    let C_S := sessionCostSum ℓ qep qInst
    let c_rat := ratchetCostBudgetN q (qep + 1)
    let c_adp := ratchetFsAdapterBudgetN (fsQ q) (qep + 1)
    let c_fs  := fsRatchetCostBudgetN (fsQ q) (qep + 1)
    let c_spk := spkHopBudgetN q qep ℓ
    let c_spU := spkLeakRedUBudgetN q
    c_rat ≤ C_S ∧ c_adp ≤ C_S ∧ c_fs ≤ C_S ∧ c_spk ≤ C_S ∧ c_spU ≤ C_S ∧
    c_spk + c_spU ≤ 3 * C_S ∧ 3 * c_rat + c_adp + c_fs ≤ 3 * C_S ∧
    3 * c_rat + 3 * c_adp + c_fs ≤ 3 * C_S :=
  AutoSessBankedChain.sessionLayerBudgets_le hq

theorem passAFits_of_le_256 {w slotWords : ℕ} (paMode : PassAInMode)
    (hLe : paMode.bitLen ≤ 256)
    (hSlot : ∀ a ≤ 256, Fits w a ∧ wordsFor w a ≤ slotWords) :
    PassAFitsProp w slotWords paMode := by
  cases paMode with
  | unitAIn => trivial
  | slotAIn aLen => exact hSlot aLen hLe

/-- Per-query `SessG ℓ` answer-budget phase specs for the `7` entry transducers of `SessionRAMReds`
(`spkLeakRed`, `hop2PrgRedK`, `hop2PrfRedK`, `simFig8`, `simDeliverForge`, `epoch0Red`,
`uniformStartRed`). Decouples per-query `ansSess` (`sessGameAnsBudget ℓ qep`) from the `27`
downstream `Fig8G`/`Fig8DFG`/`FsG`/`PtPrfG` fields of `SessionRedsPhaseSpecs`. -/
structure SessEntryPhaseSpecsAt (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (w n_red qep q : ℕ) (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (D : SessionRAMReds) (ansSess : (SessG ℓ).Domain → ℕ)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1) : Prop where
  spkLeakRed :
    SessAdv1Spec ℓ Pt (SessG ℓ) (PtPrfG Pt) ansSess n_red ptPrfAnsBudget sessQueryMaxPtPrf
      ((IdentityKey × IdentityKey) × BitVec 256) Unit () .unitAIn w n_red q (q + 1)
      (spkHopBudgetN q qep ℓ) (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
      primImpl D.spk.spkLeakRed (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim
  hop2PrgRedK : ∀ j < spkSwapHybridCount,
    SessCoin1Spec ℓ Pt (SessG ℓ) ansSess n_red
      ((IdentityKey × IdentityKey) × (BitVec 256 × (BitVec 256 × BitVec 256)))
      w n_red q (spkHopBudgetN q qep ℓ) (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
      (D.spk.hop2PrgRedK j) (fun _ => True) (fun _ _ => True) bPrim
  hop2PrfRedK : ∀ j < spkSwapHybridCount,
    SessAdv1Spec ℓ Pt (SessG ℓ) (PtPrfG Pt) ansSess n_red ptPrfAnsBudget sessQueryMaxPtPrf
      ((IdentityKey × IdentityKey) × BitVec 256) Unit () .unitAIn w n_red q q
      (spkHopBudgetN q qep ℓ) (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
      primImpl (D.spk.hop2PrfRedK j) (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim
  simFig8 :
    SessAdvUnitSpec ℓ Pt (SessG ℓ) (Fig8G Pt ℓ) ansSess n_red
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      w n_red q q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl D.simFig8 (fun _ => True) (sessFig8QPred ℓ n_red)
      bPrim (SessHonestAns (sessRefuseCtCap ℓ) w)
  simDeliverForge :
    SessAdvUnitSpec ℓ Pt (SessG ℓ) (Fig8DFG Pt ℓ) ansSess n_red
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      w n_red q q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl D.simDeliverForge (fun _ => True) (sessFig8DFQPred ℓ n_red)
      bPrim (SessHonestAns (sessRefuseCtCap ℓ) w)
  epoch0Red :
    SessCoin1Spec ℓ Pt (SessG ℓ) ansSess n_red
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      D.epoch0Red (fun _ => True) (SessHonestAns (sessRefuseCtCap ℓ) w) bPrim
  uniformStartRed :
    SessCoin1Spec ℓ Pt (SessG ℓ) ansSess n_red
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      D.uniformStartRed (fun _ => True) (SessHonestAns (sessRefuseCtCap ℓ) w) bPrim

section SessEntryHelpers

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
  {w n_red qep q : ℕ} {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp} {D : SessionRAMReds}

theorem SessEntryPhaseSpecsAt.ofUniform {nAns_sess : ℕ} {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (h : SessionRedsPhaseSpecs ℓ Pt w n_red qep q primImpl D nAns_sess bPrim) :
    SessEntryPhaseSpecsAt ℓ Pt w n_red qep q primImpl D (fun _ => nAns_sess) bPrim where
  spkLeakRed := h.spkLeakRed; hop2PrgRedK := h.hop2PrgRedK; hop2PrfRedK := h.hop2PrfRedK
  simFig8 := h.simFig8; simDeliverForge := h.simDeliverForge
  epoch0Red := h.epoch0Red; uniformStartRed := h.uniformStartRed

theorem SessEntryPhaseSpecsAt.to_allCapBudget {ansSess : (SessG ℓ).Domain → ℕ}
    (h : SessEntryPhaseSpecsAt ℓ Pt w n_red qep q primImpl D ansSess) :
    SessEntryPhaseSpecsAt ℓ Pt w n_red qep q primImpl D ansSess (sessPrimAllCapBudget ℓ) where
  spkLeakRed := sessAdv1Spec_antitone_bPrim (sessPrimAllCapBudget_le_specsAllCap ℓ) h.spkLeakRed
  hop2PrgRedK j hj :=
    sessCoin1Spec_antitone_bPrim (sessPrimAllCapBudget_le_specsAllCap ℓ) (h.hop2PrgRedK j hj)
  hop2PrfRedK j hj :=
    sessAdv1Spec_antitone_bPrim (sessPrimAllCapBudget_le_specsAllCap ℓ) (h.hop2PrfRedK j hj)
  simFig8 := sessAdv1Spec_antitone_bPrim (sessPrimAllCapBudget_le_specsAllCap ℓ) h.simFig8
  simDeliverForge :=
    sessAdv1Spec_antitone_bPrim (sessPrimAllCapBudget_le_specsAllCap ℓ) h.simDeliverForge
  epoch0Red := sessCoin1Spec_antitone_bPrim (sessPrimAllCapBudget_le_specsAllCap ℓ) h.epoch0Red
  uniformStartRed :=
    sessCoin1Spec_antitone_bPrim (sessPrimAllCapBudget_le_specsAllCap ℓ) h.uniformStartRed

end SessEntryHelpers

theorem sessGameAnsBudget_pos (ℓ qep : ℕ) (gq : (SessG ℓ).Domain) :
    1 ≤ sessGameAnsBudget ℓ qep gq := by
  rcases gq with (((_ | _) | _) | _) | _ <;> dsimp only [sessGameAnsBudget] <;> omega

theorem sessGameAnsBudget_le_gameAnsBound {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (qep n : ℕ)
    (gq : (SessG ℓ).Domain) :
    sessGameAnsBudget ℓ qep gq ≤ sessionGameAnsBound ℓ qep n := by
  rcases gq with (((_ | _) | _) | _) | _ <;>
    dsimp only [sessGameAnsBudget, sessionGameAnsBound, sessionAnsSlack] <;> omega

section ChainEngineCore

variable
  {ℓ : ℕ} {Pt : Type}
  [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ι₀ Ctx Y : Type} {S₀ : OracleSpec.{0, 0} ι₀}
  [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
  {bS₀ : S₀.Domain → ℕ} {P_args : SessPrimArgs ℓ Pt} {ambImpl : QueryImpl S₀ ProbComp}
  {w n qep q qInst T_base D_base c_exec c_base n_red nAns_sess r_A : ℕ}
  {oa_ext : ProbComp Y} {idA_ext idB_ext : Y → IdentityKey} {s_ext : Y → BitVec 256}
  {A_ext : Y → SessAdv ℓ} {P_leaf P_out : SessLeafPreds Pt ℓ}
  {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}

private structure TopAmb (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {ι₀ : Type} (S₀ : OracleSpec.{0, 0} ι₀)
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    (bS₀ : S₀.Domain → ℕ) (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) where
  {ιTop : Type}
  S_top : OracleSpec.{0, 0} ιTop
  [domC : BitCodec S_top.Domain]
  [pairC : BitCodec (Σ q : S_top.Domain, S_top.Range q)]
  bTop : S_top.Domain → ℕ
  mode : CapMode
  clsP : Fin 4 → S_top.Domain → Bool
  AE : AmbEnv (sessPrimSpec ℓ Pt) bPrim S₀ bS₀ S_top bTop mode clsP

attribute [instance] TopAmb.domC TopAmb.pairC

private abbrev ChainWEx (ℓ qep q n c_acc d : ℕ) : ℕ :=
  64 * c_acc + 4 * d * ((q + 3) * (sessionIOBound ℓ qep n + 1))

private abbrev ChainNodeQB {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansG : G.Domain → ℕ) (X : OracleComp (unifSpec + (S₀ + G)) Bool) (m : ℕ) : Prop :=
  IsQueryBoundP (simulateQ (restrictAnsAt (spec := S₀ + G) (ansBudgetSum bS₀ ansG)) X)
    (fun q' => q' matches .inr (.inl _)) m

private abbrev ChainNodeAW {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansG : G.Domain → ℕ) (w ℓ qep qInst n : ℕ)
    (X : OracleComp (unifSpec + (S₀ + G)) Bool) (m wEx : ℕ) : Prop :=
  AmbPrimWords (s0OfSum (S₀ := S₀) (G := G)) (ansBudgetSum bS₀ ansG)
    w (guardQWordsMax ℓ qep qInst n)
    (simulateQ (restrictAnsAt (spec := S₀ + G) (ansBudgetSum bS₀ ansG)) X) m wEx

private theorem step_add_qb_mono {q_sub c_acc qP c_map : ℕ} (hQP : qP ≤ c_map) :
    q_sub + c_acc + qP ≤ q_sub + (c_acc + c_map) := by omega

section ChainNodeDefs

variable
  (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
    c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim)

private abbrev BaseSubAE (T : TopAmb ℓ Pt S₀ bS₀ bPrim) :=
  ∀ o : Ctx, AdvSubWhere (G := SessG ℓ) T.AE E.ansSess n_red (fun _ => True) Unit r_A w
    (ChainSlotW w ℓ qep q n) (ChainInitP0 w ℓ qep q n r_A E.ctxOf E.initP0_core o) 0

private structure BranchNode (skel : SubSkel r_A)
    (T : TopAmb ℓ Pt S₀ bS₀ bPrim) (baseSub : BaseSubAE E T)
    {ιG : Type} (G : OracleSpec.{0, 0} ιG)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansG : G.Domain → ℕ) (n_G : ℕ) (qPred : G.Domain → Prop)
    (aIn : Type) [BitCodec aIn] (outInLen : ℕ)
    (Rel : OracleComp (unifSpec + G) Bool → OracleComp (unifSpec + G) Bool → Prop)
    (d q_game c_acc nIOCoeff quadCoeff : ℕ)
    (A_sem : Y → aIn → OracleComp (unifSpec + G) Bool) where
  sub : ∀ o : Ctx,
    AdvSubWhere (G := G) T.AE ansG n_G qPred aIn r_A w
      (ChainSlotW w ℓ qep q n) (ChainInitP0 w ℓ qep q n r_A E.ctxOf E.initP0_core o) d
  hMatch : ∀ o : Ctx, SubMatchesSkel skel (sub o)
  hAIn : ∀ o : Ctx, (sub o).aInLen = outInLen
  hTime : ∀ o : Ctx,
    (sub o).timeBudget ≤
      E.baseTime o + 154000 * c_acc +
        nIOCoeff * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
        quadCoeff * (2 ^ 40 * (q + 3) ^ 2) +
        d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))
  hQB : ∀ (o : Ctx) (q_sub : ℕ),
    ChainNodeQB (S₀ := S₀) (bS₀ := bS₀) E.ansSess ((baseSub o).comp ()) q_sub →
    ∀ a : aIn, ChainNodeQB (S₀ := S₀) (bS₀ := bS₀) ansG ((sub o).comp a) (q_sub + c_acc)
  hAW :
    AmbEnvLiftWords T.AE w (guardQWordsMax ℓ qep qInst n) →
    ∀ (o : Ctx) (q_sub wEx_sub : ℕ),
      ChainNodeAW (S₀ := S₀) (bS₀ := bS₀) E.ansSess w ℓ qep qInst n ((baseSub o).comp ()) q_sub wEx_sub →
      ∀ a : aIn,
        ChainNodeAW (S₀ := S₀) (bS₀ := bS₀) ansG w ℓ qep qInst n ((sub o).comp a)
          (q_sub + c_acc) (wEx_sub + ChainWEx ℓ qep q n c_acc d)
  hQGame : ∀ (y : Y), y ∈ support oa_ext → ∀ a : aIn,
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := G) ansG)
        (simulateQ (simPrimAdv ambImpl G) ((sub (E.f_ctx y)).comp a)))
      (fun q' => q'.isRight = true) q_game
  hEq : ∀ (y : Y), y ∈ support oa_ext → ∀ a : aIn,
    Rel (simulateQ (simPrimAdv ambImpl G) ((sub (E.f_ctx y)).comp a)) (A_sem y a)

private def BranchNode.ofBase (T : TopAmb ℓ Pt S₀ bS₀ bPrim) (baseSub : BaseSubAE E T)
    (hMatch : ∀ o : Ctx, SubMatchesSkel E.baseSkel (baseSub o))
    (hAIn : ∀ o : Ctx, (baseSub o).aInLen = 0)
    (hTime : ∀ o : Ctx, (baseSub o).timeBudget ≤ E.baseTime o)
    (hEq : ∀ (y : Y), y ∈ support oa_ext →
      eqOnAnsAt (spec := SessG ℓ) E.ansSess
        (simulateQ (simPrimAdv ambImpl (SessG ℓ)) ((baseSub (E.f_ctx y)).comp ())) (A_ext y)) :
    BranchNode E E.baseSkel T baseSub (SessG ℓ) E.ansSess n_red (fun _ => True) Unit 0
      (eqOnAnsAt (spec := SessG ℓ) E.ansSess) 0 q 0 0 0 (fun y () => A_ext y) where
  sub := baseSub; hMatch := hMatch; hAIn := hAIn
  hTime := fun o => by simpa using hTime o
  hQB := fun _ _ h () =>
    isQueryBoundP_mono_pred h (by rintro (_ | (_ | _)) hq <;> simp at hq ⊢) (Nat.le_add_right _ 0)
  hAW := fun _ _ _ _ h () => by simpa [ChainWEx] using h
  hQGame := fun y hy () => by
    have hE := hEq y hy; unfold eqOnAnsAt at hE; rw [hE]
    exact isQueryBoundP_mono_pred
      (isQueryBoundP_restrictAnsAt E.ansSess (fun _ => true)
        (isQueryBoundP_mono_pred (E.hBaseAq y hy) (by rintro (_ | _) h <;> exact h) le_rfl))
      (by rintro (_ | _) h <;> exact h) le_rfl
  hEq := fun y hy () => hEq y hy

private abbrev TopAmb.adv {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) : TopAmb ℓ Pt S₀ bS₀ bPrim :=
  ⟨S₀ + W_leaf, ansBudgetSum bS₀ bChal, .twoSum, clsPredTwoSum, E.AE_adv W_leaf bChal⟩

private abbrev TopAmb.coin : TopAmb ℓ Pt S₀ bS₀ bPrim :=
  ⟨S₀, bS₀, .one, clsPredOne, E.CE_coin.AE⟩

section ChainNodeAlgs

variable {P : StageRelocPolicy} (B : SessRelocBudget P)
  {ιG : Type} (G : OracleSpec.{0, 0} ιG)
  [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
  (ansG : G.Domain → ℕ) (n_G : ℕ) (qPred : G.Domain → Prop)
  (aIn : Type) [BitCodec aIn] (outInLen : ℕ)

/-- Unified inductive coroutine node at bank depth `d ≤ 8` parameterized by semantic equivalence
relation `Rel` (`eqOnAnsAt` for `ChainNode`, `eqOnHonest` for `ChainNodeHonest`). -/
private structure ChainNodeRel
    (Rel : OracleComp (unifSpec + G) Bool → OracleComp (unifSpec + G) Bool → Prop)
    (d q_game c_acc nIOCoeff quadCoeff instrAcc : ℕ)
    (A_sem : Y → aIn → OracleComp (unifSpec + G) Bool) where
  hd_le : d ≤ 8
  skel : SubSkel r_A
  hCallers : skel.numCallers ≤ 1 + 6 * d
  hCodeLen : skel.codeLen ≤ 2 * D_base + 200 + d * B.codeSlack
  hInstrBits : skel.instrBitsBound ≤ E.baseSkel.instrBitsBound + instrAcc
  adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ),
    BranchNode E skel (TopAmb.adv E W_leaf bChal) (E.baseSub_adv W_leaf bChal)
      G ansG n_G qPred aIn outInLen Rel d q_game c_acc nIOCoeff quadCoeff A_sem
  coin :
    BranchNode E skel (TopAmb.coin E) E.baseSub_coin
      G ansG n_G qPred aIn outInLen Rel d q_game c_acc nIOCoeff quadCoeff A_sem
  hInstr_dflt : (coin.sub E.dfltCtx).instrBitsBound ≤ skel.instrBitsBound

private abbrev ChainNodeHonest (ansPred : (gq : G.Domain) → G.Range gq → Prop)
    (d q_game c_acc nIOCoeff quadCoeff instrAcc : ℕ)
    (A_sem : Y → aIn → OracleComp (unifSpec + G) Bool) :=
  ChainNodeRel E B G ansG n_G qPred aIn outInLen (eqOnHonest G ansG ansPred)
    d q_game c_acc nIOCoeff quadCoeff instrAcc A_sem

private abbrev ChainNode (d q_game c_acc nIOCoeff quadCoeff instrAcc : ℕ)
    (A_sem : Y → aIn → OracleComp (unifSpec + G) Bool) :=
  ChainNodeRel E B G ansG n_G qPred aIn outInLen (eqOnAnsAt (spec := G) ansG)
    d q_game c_acc nIOCoeff quadCoeff instrAcc A_sem

end ChainNodeAlgs

private inductive ChainCloser (D_sess : ℕ) (P_out : SessLeafPreds Pt ℓ) where
  | unguarded (lc : UnguardedLeafClosersAt E D_sess P_out)
  | guarded {P_gh : SessLeafPreds Pt ℓ} (gh : GuardedChainHooks E P_gh)
      (lc : GuardedLeafClosersAt E D_sess gh P_out)

end ChainNodeDefs

section ChainDotHelpers

variable
  {E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
    c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim}

section ChainNodeHelpers

variable
  {P : StageRelocPolicy} {B : SessRelocBudget P}
  {ιG : Type} {G : OracleSpec.{0, 0} ιG}
  [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
  {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop}
  {aIn : Type} [BitCodec aIn] {outInLen d q_game c_acc nIOCoeff quadCoeff instrAcc : ℕ}
  {A_sem : Y → aIn → OracleComp (unifSpec + G) Bool}

private def ChainNodeRel.mapBranches
    {Rel₁ Rel₂ : OracleComp (unifSpec + G) Bool → OracleComp (unifSpec + G) Bool → Prop}
    {c_acc' nIOCoeff' quadCoeff' instrAcc' : ℕ}
    (N : ChainNodeRel E B G ansG n_G qPred aIn outInLen Rel₁ d q_game c_acc nIOCoeff quadCoeff
      instrAcc A_sem)
    (hInstr : instrAcc ≤ instrAcc')
    (f : ∀ {T : TopAmb ℓ Pt S₀ bS₀ bPrim} {baseSub : BaseSubAE E T},
      BranchNode E N.skel T baseSub G ansG n_G qPred aIn outInLen Rel₁ d q_game c_acc nIOCoeff quadCoeff A_sem →
      BranchNode E N.skel T baseSub G ansG n_G qPred aIn outInLen Rel₂ d q_game c_acc' nIOCoeff' quadCoeff' A_sem)
    (hInstrDflt : ((f N.coin).sub E.dfltCtx).instrBitsBound = (N.coin.sub E.dfltCtx).instrBitsBound) :
    ChainNodeRel E B G ansG n_G qPred aIn outInLen Rel₂ d q_game c_acc' nIOCoeff' quadCoeff'
      instrAcc' A_sem :=
  { hd_le := N.hd_le, skel := N.skel, hCallers := N.hCallers, hCodeLen := N.hCodeLen
    hInstrBits := le_trans N.hInstrBits (Nat.add_le_add_left hInstr _)
    adv := fun W_leaf _ _ bChal => f (N.adv W_leaf bChal)
    coin := f N.coin, hInstr_dflt := hInstrDflt ▸ N.hInstr_dflt }

private def ChainNodeRel.toHonest
    (N : ChainNode E B G ansG n_G qPred aIn outInLen d q_game c_acc nIOCoeff quadCoeff instrAcc A_sem)
    (ansPred : (gq : G.Domain) → G.Range gq → Prop) :
    ChainNodeHonest E B G ansG n_G qPred aIn outInLen ansPred d q_game c_acc nIOCoeff quadCoeff
      instrAcc A_sem :=
  N.mapBranches le_rfl (fun bN =>
    { bN with hEq := fun y hy a => eqOnHonest_of_eqOnAnsAt ansPred (bN.hEq y hy a) }) rfl

private def ChainNodeRel.mono
    {Rel : OracleComp (unifSpec + G) Bool → OracleComp (unifSpec + G) Bool → Prop}
    {c_acc' nIOCoeff' quadCoeff' instrAcc' : ℕ}
    (N : ChainNodeRel E B G ansG n_G qPred aIn outInLen Rel d q_game c_acc nIOCoeff quadCoeff
      instrAcc A_sem)
    (hc : c_acc ≤ c_acc') (hn : nIOCoeff ≤ nIOCoeff') (hqd : quadCoeff ≤ quadCoeff')
    (hInstr : instrAcc ≤ instrAcc') :
    ChainNodeRel E B G ansG n_G qPred aIn outInLen Rel d q_game c_acc' nIOCoeff' quadCoeff'
      instrAcc' A_sem :=
  N.mapBranches hInstr (fun bN =>
    { bN with
      hTime := fun o =>
        le_trans (bN.hTime o)
          (Nat.add_le_add_right
            (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _)
              (Nat.mul_le_mul_right _ hn)) (Nat.mul_le_mul_right _ hqd)) _)
      hQB := fun o q_sub hSub a =>
        isQueryBoundP_mono_nat (bN.hQB o q_sub hSub a) (Nat.add_le_add_left hc _)
      hAW := fun hLiftW o q_sub wEx_sub hSub a =>
        ambPrimWords_mono (Nat.add_le_add_left hc _)
          (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 64 hc) _) _)
          (bN.hAW hLiftW o q_sub wEx_sub hSub a) }) rfl

end ChainNodeHelpers

section ChainCloserHelpers

variable {D_sess : ℕ}

private def ChainCloser.OracleCert (CL : ChainCloser E D_sess P_out)
    {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (q_chal_max : ℕ)
    (D_sem : Y → OracleComp (unifSpec + W_leaf) Bool) : Prop :=
  match CL with
  | .unguarded _ =>
      SessOracleWitAt S₀ bS₀ W_leaf bChal ambImpl oa_ext E.f_ctx (E.prolAdvComp W_leaf)
        ℓ w n qep qInst T_base D_base c_base D_sess q_chal_max D_sem
  | .guarded gh _ =>
      GuardedOracleWitAt S₀ bS₀ gh.bS₀_head W_leaf bChal ambImpl oa_ext E.f_ctx (E.prolAdvComp W_leaf)
        ℓ w n qep qInst T_base D_base c_base D_sess q_chal_max D_sem

private def ChainCloser.CoinCert (CL : ChainCloser E D_sess P_out)
    (D_sem : Y → PRGAdversary (BitVec 256 × BitVec 256)) : Prop :=
  match CL with
  | .unguarded _ =>
      SessCoinWitAt S₀ bS₀ ambImpl oa_ext E.f_ctx E.prolCoinComp
        ℓ w n qep qInst T_base D_base c_base D_sess D_sem
  | .guarded gh _ =>
      GuardedCoinWitAt S₀ bS₀ gh.bS₀_head ambImpl oa_ext E.f_ctx E.prolCoinComp
        ℓ w n qep qInst T_base D_base c_base D_sess D_sem

private theorem ChainCloser.oracleCert_congr_eqOnAnsAt (CL : ChainCloser E D_sess P_out)
    {ιW : Type} {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bChal : W_leaf.Domain → ℕ} {q_chal_max : ℕ}
    {D₁ D₂ : Y → OracleComp (unifSpec + W_leaf) Bool}
    (hCert : CL.OracleCert W_leaf bChal q_chal_max D₁)
    (hEq : ∀ y ∈ support oa_ext, eqOnAnsAt (spec := W_leaf) bChal (D₁ y) (D₂ y)) :
    CL.OracleCert W_leaf bChal q_chal_max D₂ := by
  cases CL with
  | unguarded _ | guarded _ _ =>
      obtain ⟨G_ctx, g, T_l, D_l, q_c, q_p, hqc, hT, hQ, hD, hQC, hQP, hTgt, hEqG, hLeaf⟩ := hCert
      exact ⟨G_ctx, g, T_l, D_l, q_c, q_p, hqc, hT, hQ, hD, hQC, hQP, hTgt, hEqG,
        fun y hy => (hLeaf y hy).trans (hEq y hy)⟩

private theorem ChainCloser.oracleCert_congr (CL : ChainCloser E D_sess P_out)
    {ιW : Type} {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bChal : W_leaf.Domain → ℕ} {q_chal_max : ℕ}
    {D₁ D₂ : Y → OracleComp (unifSpec + W_leaf) Bool}
    (hCert : CL.OracleCert W_leaf bChal q_chal_max D₁)
    (hEq : ∀ y ∈ support oa_ext, D₁ y = D₂ y) :
    CL.OracleCert W_leaf bChal q_chal_max D₂ :=
  CL.oracleCert_congr_eqOnAnsAt hCert fun y hy => by rw [hEq y hy]; rfl

private theorem ChainCloser.coinCert_congr (CL : ChainCloser E D_sess P_out)
    {D₁ D₂ : Y → PRGAdversary (BitVec 256 × BitVec 256)}
    (hCert : CL.CoinCert D₁) (hEq : ∀ y ∈ support oa_ext, D₁ y = D₂ y) :
    CL.CoinCert D₂ := by
  cases CL with
  | unguarded _ | guarded _ _ =>
      obtain ⟨G_ctx, g, T_l, D_l, q_p, hT, hQ, hD, hQP, hTgt, hEqG, hLeaf⟩ := hCert
      exact ⟨G_ctx, g, T_l, D_l, q_p, hT, hQ, hD, hQP, hTgt, hEqG,
        fun y hy rc => by rw [← hEq y hy]; exact hLeaf y hy rc⟩

private theorem ChainCloser.leafClosers (CL : ChainCloser E D_sess P_out) :
    LeafClosersFor Pt ℓ oa_ext (fun W _ _ bW qMax D => CL.OracleCert W bW qMax D)
      CL.CoinCert P_out q := by
  cases CL with
  | unguarded lc => exact lc
  | guarded _ lc => exact lc

end ChainCloserHelpers

end ChainDotHelpers

private theorem refuseStep_time_le {w ℓ qep q n n_red nAns_sess subC subT : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    (hnR : n_red ≤ sessionIOBound ℓ qep n) (hnA : nAns_sess ≤ sessionIOBound ℓ qep n)
    (hSubC : subC ≤ 1) :
    2 + stageInStepBound w (.constBits []) +
      stagePhaseCost w subC n_red nAns_sess 16 ⟨0, 0, 512, 0⟩ +
      passAInStepBound .unitAIn + 1 + subT +
      q * (n_red + 21 * w +
        stagePhaseCost w subC n_red nAns_sess
          (RefuseParams.mk (sessRefuseCtCap ℓ) w n_red nAns_sess q).stepBudget
          ⟨0, 1, 512, 0⟩ + 25) +
      (stagePhaseCost w subC n_red nAns_sess 16 ⟨0, 0, 512, 0⟩ + 20) + 20 ≤
    subT + 283 * ((q + 3) * (sessionIOBound ℓ qep n + 1)) + 1 * (2 ^ 40 * (q + 3) ^ 2) :=
  refuseStep_time_le_gen hw64 hw192 hℓ hnR hnA hSubC

private theorem chainStep_bufOut {w slotWords n_out nAns_out nIO ℓ q : ℕ}
    (hBuf : ∀ L, L ≤ 8 * nIO + 256 * ℓ + 2 ^ 29 * (q + 3) →
      wordsFor w L ≤ slotWords ∧ Fits w (L + 2) ∧ 1 + wordsFor w (L + 2) ≤ bankSz w)
    (hTotOutBuf : n_out + nAns_out ≤ 8 * nIO + 256 * ℓ + 2 ^ 29 * (q + 3)) :
    wordsFor w n_out ≤ slotWords ∧ Fits w (n_out + nAns_out + 1) ∧
      wordsFor w (n_out + nAns_out) ≤ bankSz w := by
  obtain ⟨hSlotOut, _, _⟩ := hBuf n_out (le_trans (Nat.le_add_right _ _) hTotOutBuf)
  obtain ⟨_, hFitTot2, hBufOut1⟩ := hBuf (n_out + nAns_out) hTotOutBuf
  exact ⟨hSlotOut, by unfold Fits at hFitTot2 ⊢; omega,
    le_trans (wordsFor_mono w (Nat.le_add_right _ 2)) (le_trans (Nat.le_add_left _ 1) hBufOut1)⟩

private theorem chainStep_bufAnsIn {w slotWords nAns_in nIO ℓ q : ℕ}
    (hBuf : ∀ L, L ≤ 8 * nIO + 256 * ℓ + 2 ^ 29 * (q + 3) →
      wordsFor w L ≤ slotWords ∧ Fits w (L + 2) ∧ 1 + wordsFor w (L + 2) ≤ bankSz w)
    (hnAnsInSplit : nAns_in ≤ 2 ^ 28 * (q + 3)) :
    wordsFor w nAns_in ≤ slotWords ∧ Fits w (nAns_in + 1) := by
  obtain ⟨hS, hF2, _⟩ := hBuf nAns_in
    (le_trans hnAnsInSplit
      (le_trans (Nat.mul_le_mul_right (q + 3) (by decide : 2 ^ 28 ≤ 2 ^ 29)) (Nat.le_add_left _ _)))
  exact ⟨hS, lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) nAns_in) (Nat.le_of_lt hF2)⟩

/-- Shared total chain extra-word cap for guarded closers (`chainCloseAdv`/`Coin1`/`Coin2`). -/
private theorem chain_wEx_le {ℓ qep q qInst n c_tot d : ℕ}
    (hqInst : q ≤ qInst) (hcTot : c_tot ≤ 3 * sessionCostSum ℓ qep qInst) (hd : d ≤ 8) :
    64 * c_tot + 4 * d * ((q + 3) * (sessionIOBound ℓ qep n + 1)) ≤
      192 * sessionCostSum ℓ qep qInst + 32 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) :=
  Nat.add_le_add
    (calc 64 * c_tot ≤ 64 * (3 * sessionCostSum ℓ qep qInst) := Nat.mul_le_mul_left 64 hcTot
      _ = 192 * sessionCostSum ℓ qep qInst := by ring)
    (calc 4 * d * ((q + 3) * (sessionIOBound ℓ qep n + 1))
        ≤ (4 * 8) * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 hd)
            (Nat.mul_le_mul_right _ (Nat.add_le_add_right hqInst 3))
      _ = 32 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) := by ring)

private abbrev chainExtraTimeOf (ℓ qep q n c_acc nIOCoeff quadCoeff d : ℕ) : ℕ :=
  154000 * c_acc + nIOCoeff * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
    quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))

private theorem chainCoinProgLenSmall_of_bits {w D_base cBase addK codeLen prolLen inLen unitSum k0 : ℕ}
    {P : StageRelocPolicy} (B : SessRelocBudget P) (j : Fin 8) (hw192 : w ≤ 192)
    (hFitsDB : Fits w D_base) (hCL : codeLen ≤ 2 * D_base + 200 + j.val * B.codeSlack)
    (hProlCL : prolLen ≤ 2 * D_base + 200) (hInCode : inLen ≤ 60)
    (hk0 : k0 ≤ 1200) (hCallBase : cBase + addK ≤ 100) (hUnits : unitSum ≤ 5 * B.tierL_B + 4000) :
    k0 + 2 * (cBase + addK) + prolLen + codeLen + inLen + unitSum < immCapC := by
  have hDB : D_base < 2 ^ 192 := lt_of_lt_of_le hFitsDB (Nat.pow_le_pow_right (by decide) hw192)
  have hd58 : j.val * B.codeSlack ≤ 7 * B.codeSlack := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ j.isLt)
  have hNum := B.hCodeImmCoin; omega

private theorem guardTime_le_of_slack {a b c d e : ℕ} (hSlack : b + c ≤ d) (hTot : a + d ≤ e) :
    a + b + c ≤ e := by omega

private theorem guardDesc_le_of_slack {a e : ℕ} (hTot : a + sessGuardDescSlack ≤ e) :
    a + 1050000 ≤ e :=
  le_trans (Nat.add_le_add_left (by unfold sessGuardDescSlack; decide) _) hTot

section ChainCombinators

variable
  (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
    c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim)

/-- Base `d = 0` `ChainNode` wrapping `E.baseSub_adv` / `E.baseSub_coin`. -/
private def chainBase {P : StageRelocPolicy} (B : SessRelocBudget P) :
    ChainNode E B (SessG ℓ) E.ansSess n_red (fun _ => True) Unit 0 0 q 0 0 0 0
      (fun y () => A_ext y) where
  hd_le := Nat.zero_le _; skel := E.baseSkel
  hCallers := by simpa using E.hBaseCallers
  hCodeLen := by simpa using E.hBaseCodeLen
  hInstrBits := by simp
  adv := fun W_leaf _ _ bChal =>
    BranchNode.ofBase E (TopAmb.adv E W_leaf bChal) (E.baseSub_adv W_leaf bChal)
      (E.hBaseMatch_adv W_leaf bChal) (E.hBaseAIn_adv W_leaf bChal)
      (E.hBaseTime_adv W_leaf bChal) (E.hBaseEq_adv W_leaf bChal)
  coin := BranchNode.ofBase E (TopAmb.coin E) E.baseSub_coin
    E.hBaseMatch_coin E.hBaseAIn_coin E.hBaseTime_coin E.hBaseEq_coin
  hInstr_dflt := E.hBaseInstr_dflt

private theorem env_initP0_pres (o : Ctx) {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ}
    (hInit : ChainInitP0 w ℓ qep q n r_A E.ctxOf E.initP0_core o m₁ r₁)
    (hMem : ∀ a, IsSavedMemBelow w (ChainSlotW w ℓ qep q n) 0 a → m₂ a = m₁ a)
    (hRegs : ∀ k, r₂ k = r₁ k) :
    ChainInitP0 w ℓ qep q n r_A E.ctxOf E.initP0_core o m₂ r₂ := by
  obtain ⟨_, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  obtain ⟨hSlot768, _, _⟩ := hBuf 768 (le_bufBound_of_le_768 le_rfl)
  obtain ⟨hCore, hCtx⟩ := hInit
  refine ⟨E.hInitCorePres o hCore (fun a ha => hMem a (Or.inl ha)) hRegs,
    (unpackWords_congr w _ _ fun idx hidx => ?_).trans hCtx⟩
  rw [encode_prefixCtx_length] at hidx
  refine hMem _ (Or.inr ?_)
  unfold ctxSlotAddr slotBase ChainSlotW; have := le_trans (Nat.le_of_lt hidx) hSlot768; exact ⟨by omega, by omega⟩

include E in
/-- Shared input-buffer / `qF` fit helper across `chainStep1`, `chainStep2`, `chainCloseCoin1/2`. -/
private theorem chainStep_buf_and_qF {n_in qF : ℕ}
    (hnInBuf : n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hqFLe : qF ≤ q + 2) :
    let slotWords := ChainSlotW w ℓ qep q n
    ∃ _ : BankGeom w slotWords,
      2 ^ 64 ≤ 2 ^ w ∧ 2 ^ w ≤ 2 ^ 192 ∧
      wordsFor w n_in ≤ slotWords ∧ Fits w n_in ∧ Fits w qF ∧ qF < immCapC ∧
      (∀ L, L ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3) →
        wordsFor w L ≤ slotWords ∧ Fits w (L + 2) ∧ 1 + wordsFor w (L + 2) ≤ bankSz w) := by
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  have hPow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) G_geom.hw_hi
  obtain ⟨hSlotIn, hFitIn2, _⟩ := hBuf n_in hnInBuf
  obtain ⟨hQF64, hQFSm⟩ := q_lt_pow64_and_immCapC E.hq32
    (le_trans hqFLe (le_trans (Nat.add_le_add_left (by decide : 2 ≤ 3) q)
      (Nat.le_mul_of_pos_left _ (by decide))))
  exact ⟨G_geom, hPow64, hPow192, hSlotIn,
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (Nat.le_of_lt hFitIn2),
    lt_of_lt_of_le hQF64 hPow64, hQFSm, hBuf⟩

include E in
private theorem stage_timeBank_and_wTime {qF c_map tBudget k_io quad_in c0 : ℕ} (hqF : qF ≤ q + 2)
    (hcMap : c_map ≤ sessionCostSum ℓ qep qInst)
    (hk : k_io ≤ 2048) (hq : quad_in ≤ 8) (hc0 : c0 ≤ 2048)
    (htB : tBudget ≤ 65536 * c_map + quad_in * 2 ^ 40 * (q + 3) ^ 2 +
      2 ^ 24 * (q + 2) * (ℓ + 1) + k_io * (qF + 1) * (n_red + 1) + c0) :
    tBudget ≤ bankSz w ∧ w * tBudget < 2 ^ w := by
  obtain ⟨_, hTH_bank, hwTH, _⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have htBMaj : tBudget ≤ 65536 * c_map + 8 * 2 ^ 40 * (q + 3) ^ 2 +
      2 ^ 24 * (q + 2) * (ℓ + 1) + 2048 * (qF + 1) * (n_red + 1) + 2048 :=
    le_trans htB
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq)) _) _)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk))) hc0)
  exact stage_timeBank_and_wTime_gen E.hℓ E.hqInst E.hnRed hTH_bank hwTH hqF hcMap htBMaj

include E in
/-- Shared guard-word budget bounds for a single 1-stage or 2-stage chain step/close. -/
private theorem step_wEx_bounds {qF c_acc c_map d wExSum : ℕ}
    (hqFLe : qF ≤ q + 2) (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (hwEx : wExSum ≤ 64 * c_map + 4 * (qF + 1) * (n_red + 1)) :
    258 + wExSum / 2 ≤ guardQWordsMax ℓ qep qInst n ∧
    ∀ wEx_sub : ℕ,
      wEx_sub + (64 * c_acc + 4 * d * ((q + 3) * (sessionIOBound ℓ qep n + 1))) + wExSum ≤
      wEx_sub + (64 * (c_acc + c_map) + 4 * (d + 1) * ((q + 3) * (sessionIOBound ℓ qep n + 1))) := by
  have hqMax0 := (chainGuard_fits_and_slack_le (B_exec := 0) E.hWin E.hℓ E.hqInst E.hW
    (Nat.zero_le _)).1 hcMapLe hqFLe E.hnRed
  have hqMax : 258 + wExSum / 2 ≤ guardQWordsMax ℓ qep qInst n :=
    le_trans (Nat.add_le_add_left (Nat.div_le_div_right
      (by rw [← Nat.mul_assoc 4]; exact hwEx)) 258) hqMax0
  have hQF_nIO : (qF + 1) * (n_red + 1) ≤ (q + 3) * (sessionIOBound ℓ qep n + 1) :=
    Nat.mul_le_mul (by omega) (Nat.add_le_add_right E.hnRed 1)
  have hwEx' : wExSum ≤ 64 * c_map + 4 * ((q + 3) * (sessionIOBound ℓ qep n + 1)) :=
    le_trans (by rw [← Nat.mul_assoc 4]; exact hwEx)
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hQF_nIO) _)
  refine ⟨hqMax, fun wEx_sub => ?_⟩
  have hAdd : 64 * c_acc + 4 * d * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
      (64 * c_map + 4 * ((q + 3) * (sessionIOBound ℓ qep n + 1))) =
      64 * (c_acc + c_map) + 4 * (d + 1) * ((q + 3) * (sessionIOBound ℓ qep n + 1)) := by ring
  omega

private abbrev ChainBufLe (ℓ qep q n L : ℕ) : Prop :=
  L ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3)

private abbrev ChainSplitLe (ℓ qep q n m L : ℕ) : Prop :=
  L ≤ m * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3)

private structure ChainInSpec {OutT In : Type} [BitCodec OutT] [BitCodec In]
    (j : Fin 8) (dBelow slotAddr slotLen : ℕ)
    (toIn : Ctx → OutT → In) (inMode : StageInMode) : Prop where
  hFits : StageInFits w (ChainSlotW w ℓ qep q n) j.val inMode
  hSmall : StageInSmall w (ChainSlotW w ℓ qep q n) inMode
  hCodeLe : stageInCodeLen w inMode ≤ 60
  hStepLe : stageInStepBound w inMode ≤ 30000
  hSpec : ∀ (o : Ctx) (x : OutT) (c : RAMCfg (linkRegs rChain r_A)),
    InitBelow w (ChainInitP0 w ℓ qep q n r_A E.ctxOf E.initP0_core o) dBelow c →
    unpackWords w c.data.mem slotAddr slotLen = BitCodec.encode x →
    stageInBits w (ChainSlotW w ℓ qep q n) c.data.mem inMode = BitCodec.encode (toIn o x)
  h4096 : ∀ (o : Ctx) (x : OutT), (BitCodec.encode (toIn o x)).length ≤ 4096

section WithBudget

variable {P : StageRelocPolicy} (B : SessRelocBudget P)

private theorem chainStep_core
    {ιIn ιOut : Type} {G_in : OracleSpec.{0, 0} ιIn} {G_out : OracleSpec.{0, 0} ιOut}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {aIn outIn : Type} [BitCodec aIn] [BitCodec outIn] {aInLen outInLen : ℕ}
    {RelIn : OracleComp (unifSpec + G_in) Bool → OracleComp (unifSpec + G_in) Bool → Prop}
    {RelOut : OracleComp (unifSpec + G_out) Bool → OracleComp (unifSpec + G_out) Bool → Prop}
    (j : Fin 8) (addC : ℕ) (hAddC : addC ≤ 6)
    {q₁ q₂ c_acc dC nIOCoeff dNIO quadCoeff dQuad instrAcc dInstr : ℕ}
    {A_in : Y → aIn → OracleComp (unifSpec + G_in) Bool}
    {A_out : Y → outIn → OracleComp (unifSpec + G_out) Bool}
    (N : ChainNodeRel E B G_in ansG_in n_in qPredIn aIn aInLen RelIn j.val q₁ c_acc nIOCoeff quadCoeff instrAcc A_in)
    (mkSub : ∀ {T : TopAmb ℓ Pt S₀ bS₀ bPrim} {baseSub : BaseSubAE E T},
      (bN : BranchNode E N.skel T baseSub G_in ansG_in n_in qPredIn aIn aInLen RelIn j.val q₁ c_acc nIOCoeff quadCoeff A_in) →
      AmbEnvLiftSupp T.AE → ∀ (o : Ctx), (bN.sub o).numCallers + addC < immCapC →
      AdvSubWhere (G := G_out) T.AE ansG_out n_out qPredOut outIn r_A w
        (ChainSlotW w ℓ qep q n) (ChainInitP0 w ℓ qep q n r_A E.ctxOf E.initP0_core o) (j.val + 1))
    (hDflt : ∀ hCD : (N.coin.sub E.dfltCtx).numCallers + addC < immCapC,
      let dflt := mkSub N.coin E.hLiftSupp_coin E.dfltCtx hCD
      dflt.numCallers = (N.coin.sub E.dfltCtx).numCallers + addC ∧
      dflt.codeLen ≤ 2 * D_base + 200 + (j.val + 1) * B.codeSlack ∧
      dflt.instrBitsBound ≤ E.baseSkel.instrBitsBound + (instrAcc + dInstr))
    (hBranch : ∀ {T : TopAmb ℓ Pt S₀ bS₀ bPrim} {baseSub : BaseSubAE E T}
      (bN : BranchNode E N.skel T baseSub G_in ansG_in n_in qPredIn aIn aInLen RelIn j.val q₁ c_acc nIOCoeff quadCoeff A_in)
      (hLS : AmbEnvLiftSupp T.AE) (_ : SessAmbAdvSem T.AE P_args.impl ambImpl)
      (hCD : (N.coin.sub E.dfltCtx).numCallers + addC < immCapC)
      (hC : ∀ o, (bN.sub o).numCallers + addC < immCapC),
      let skel' := skelOfAdvSub (mkSub N.coin E.hLiftSupp_coin E.dfltCtx hCD)
      let next := fun o => mkSub bN hLS o (hC o)
      (∀ o, SubMatchesSkel skel' (next o)) ∧
      (∀ o, (next o).aInLen = outInLen) ∧
      (∀ o, (next o).timeBudget ≤ (bN.sub o).timeBudget + 154000 * dC +
        dNIO * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
        dQuad * (2 ^ 40 * (q + 3) ^ 2) + 2 * 2 ^ 24 * (q + 2) * (ℓ + 1)) ∧
      (∀ o q_sub, ChainNodeQB (S₀ := S₀) (bS₀ := bS₀) E.ansSess ((baseSub o).comp ()) q_sub →
        ∀ x_out, ChainNodeQB (S₀ := S₀) (bS₀ := bS₀) ansG_out ((next o).comp x_out) (q_sub + (c_acc + dC))) ∧
      (∀ (_ : AmbEnvLiftWords T.AE w (guardQWordsMax ℓ qep qInst n)) o q_sub wEx_sub,
        ChainNodeAW (S₀ := S₀) (bS₀ := bS₀) E.ansSess w ℓ qep qInst n ((baseSub o).comp ()) q_sub wEx_sub →
        ∀ x_out, ChainNodeAW (S₀ := S₀) (bS₀ := bS₀) ansG_out w ℓ qep qInst n ((next o).comp x_out)
          (q_sub + (c_acc + dC)) (wEx_sub + ChainWEx ℓ qep q n (c_acc + dC) (j.val + 1))) ∧
      (∀ y ∈ support oa_ext, ∀ x_out,
        RelOut (simulateQ (simPrimAdv ambImpl G_out) ((next (E.f_ctx y)).comp x_out)) (A_out y x_out) ∧
        IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_out) ansG_out)
          (simulateQ (simPrimAdv ambImpl G_out) ((next (E.f_ctx y)).comp x_out)))
          (fun q' => q'.isRight = true) q₂)) :
    Nonempty (ChainNodeRel E B G_out ansG_out n_out qPredOut outIn outInLen RelOut (j.val + 1) q₂
      (c_acc + dC) (nIOCoeff + dNIO) (quadCoeff + dQuad) (instrAcc + dInstr) A_out) := by
  have hCallDflt : (N.coin.sub E.dfltCtx).numCallers + addC < immCapC := by
    rw [(N.coin.hMatch E.dfltCtx).1]; have := N.hCallers; have := j.isLt; unfold immCapC; omega
  obtain ⟨hNC, hCode, hBits⟩ := hDflt hCallDflt
  let skel' := skelOfAdvSub (mkSub N.coin E.hLiftSupp_coin E.dfltCtx hCallDflt)
  let mkB := fun {T : TopAmb ℓ Pt S₀ bS₀ bPrim} {baseSub : BaseSubAE E T}
      (bN : BranchNode E N.skel T baseSub G_in ansG_in n_in qPredIn aIn aInLen RelIn j.val q₁ c_acc nIOCoeff quadCoeff A_in)
      (hLS : AmbEnvLiftSupp T.AE) (hSem : SessAmbAdvSem T.AE P_args.impl ambImpl) =>
    have hCall : ∀ o : Ctx, (bN.sub o).numCallers + addC < immCapC := fun o => by
      rw [(bN.hMatch o).1]; have := N.hCallers; have := j.isLt; unfold immCapC; omega
    let ⟨hM, hA, hT, hQB, hAW, hSim⟩ := hBranch bN hLS hSem hCallDflt hCall
    ({ sub := fun o => mkSub bN hLS o (hCall o), hMatch := hM, hAIn := hA
       hTime := fun o => le_trans (hT o) (chainTime_add_step (bN.hTime o))
       hQB := hQB, hAW := hAW
       hQGame := fun y hy x => (hSim y hy x).2, hEq := fun y hy x => (hSim y hy x).1 } :
      BranchNode E skel' T baseSub G_out ansG_out n_out qPredOut outIn outInLen RelOut (j.val + 1) q₂
        (c_acc + dC) (nIOCoeff + dNIO) (quadCoeff + dQuad) A_out)
  exact ⟨{ hd_le := j.isLt, skel := skel'
           hCallers := by dsimp only [skel', skelOfAdvSub]; rw [hNC, (N.coin.hMatch E.dfltCtx).1]; have := N.hCallers; omega
           hCodeLen := hCode, hInstrBits := hBits
           adv := fun W_leaf _ _ bChal => mkB (N.adv W_leaf bChal) (E.hLiftSupp_adv W_leaf bChal) (E.hSem_adv W_leaf bChal)
           coin := mkB N.coin E.hLiftSupp_coin E.hSem_coin.ambSem
           hInstr_dflt := le_rfl }⟩

/-- Opaque-`G` and opaque-`R_ref` helper for `chainRefuse` so neither `refuseCorrB0Transducer` nor
`SessG ℓ`'s `BitCodec` tree is unfolded inside the proof term or kernel typechecker. -/
private theorem chainRefuse_of_transducer
    {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)] [OracleRangeCodec G]
    {ansG : G.Domain → ℕ} {ansPred : (gq : G.Domain) → G.Range gq → Prop}
    {A_in A_ref : Y → OracleComp (unifSpec + G) Bool}
    (N₀ : ChainNode E B G ansG n_red (fun _ => True) Unit 0 0 q 0 0 0 0 (fun y () => A_in y))
    (G_geom : BankGeom w (ChainSlotW w ℓ qep q n))
    {R_ref : OracleRAMTransducer} {hrRef : R_ref.r ≤ 256}
    {InvRef : ℕ → RAMSnapshot R_ref.r → Prop}
    (hDesc : red1Bits R_ref < 1048576) (hLen : red1Len R_ref ≤ 405)
    (htI : R_ref.tInit = 16)
    (htS : R_ref.tStep = (RefuseParams.mk (sessRefuseCtCap ℓ) w n_red nAns_sess q).stepBudget)
    (htF : R_ref.tFin = 16)
    (hMakeS : ∀ (T : TopAmb ℓ Pt S₀ bS₀ bPrim), AmbEnvLiftSupp T.AE → ∀ (o : Ctx)
      (sub : AdvSubWhere (G := G) T.AE ansG n_red (fun _ => True) Unit r_A w
        (ChainSlotW w ℓ qep q n) (ChainInitP0 w ℓ qep q n r_A E.ctxOf E.initP0_core o) 0),
      sub.aInLen = 0 →
      Step1Spec T.AE ansG n_red ansG n_red nAns_sess (fun _ => True) ⟨0, by decide⟩ G_geom sub
        R_ref hrRef (advWire ℓ Pt G (gameOf G) () ()) 0 id (.constBits []) .unitAIn q
        ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩ InvRef)
    (hSim : ∀ {T : TopAmb ℓ Pt S₀ bS₀ bPrim}
      (hLS : AmbEnvLiftSupp T.AE) (_hSem : SessAmbAdvSem T.AE P_args.impl ambImpl) (y : Y)
      (_hy : y ∈ support oa_ext)
      (sub : AdvSubWhere (G := G) T.AE ansG n_red (fun _ => True) Unit r_A w
        (ChainSlotW w ℓ qep q n) (ChainInitP0 w ℓ qep q n r_A E.ctxOf E.initP0_core (E.f_ctx y)) 0)
      (hAIn : sub.aInLen = 0) (hCall : sub.numCallers + 3 < immCapC),
      eqOnAnsAt (spec := G) ansG (simulateQ (simPrimAdv ambImpl G) (sub.comp ())) (A_in y) →
      let comp_ref := (step1AdvSub ⟨0, by decide⟩ G_geom sub hCall R_ref hrRef
        (advWire ℓ Pt G (gameOf G) () ()) 0 id (.constBits []) .unitAIn q
        ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩ (hMakeS T hLS (E.f_ctx y) sub hAIn)).comp ()
      eqOnHonest G ansG ansPred (simulateQ (simPrimAdv ambImpl G) comp_ref) (A_ref y) ∧
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G) ansG) (simulateQ (simPrimAdv ambImpl G) comp_ref))
        (fun q' => q'.isRight = true) q) :
    Nonempty (ChainNodeHonest E B G ansG n_red (fun _ => True) Unit 0
      ansPred 1 q 0 283 1 B.refuseInstr (fun y () => A_ref y)) := by
  dsimp only [ChainNodeHonest]; rw [← Nat.zero_add B.refuseInstr]
  refine chainStep_core E B (j := ⟨0, by decide⟩) 3 (by decide) (RelOut := eqOnHonest G ansG ansPred)
    (q₂ := q) (dC := 0) (dNIO := 283) (dQuad := 1) (dInstr := B.refuseInstr)
    (A_out := fun y () => A_ref y) N₀
    (fun bN hLS o hC => P.step1AdvSub ⟨0, by decide⟩ G_geom (bN.sub o) hC R_ref hrRef
      (advWire ℓ Pt G (gameOf G) () ()) 0 id (.constBits []) .unitAIn q
      ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩ (hMakeS _ hLS o (bN.sub o) (bN.hAIn o)))
    (fun hCD =>
      ⟨by rw [P.step1AdvSub_numCallers]; rfl,
       by have h0Eq := (N₀.coin.hMatch E.dfltCtx).2.2.1; have h0Le := N₀.hCodeLen
          have uI := stageUnitLen2_le_desc r_A ⟨0, by decide⟩ hrRef R_ref.initP
          have uH := stageUnitLen2_le_desc r_A ⟨0, by decide⟩ hrRef R_ref.handleP
          have uF := stageUnitLen2_le_desc r_A ⟨0, by decide⟩ hrRef R_ref.finishP
          rw [P.step1AdvSub_codeLen]; dsimp only [step1AdvSub, step1CodeLen, step1RawBridgeOff, stageInCodeLen, passAInCodeLen]
          rw [packBits_nil, h0Eq]; simp only [List.length_nil]
          have hNum := B.hRefuseCode; dsimp only [red1Bits] at hDesc; omega,
       by have h0D := N₀.hInstr_dflt; have h0I := N₀.hInstrBits
          rw [P.step1AdvSub_instrBitsBound]; dsimp only [stageInCodeLen, passAInCodeLen]
          rw [packBits_nil]; simp only [List.length_nil]
          have hNum := B.hRefuseInstr R_ref hDesc hLen; omega⟩)
    (fun bN hLS hSem hCD hC =>
      ⟨fun o => P.subMatchesSkel_step1_congr (subMatchesSkel_step1_congr (N₀.coin.hMatch E.dfltCtx) (bN.hMatch o) hCD (hC o) _ _),
       fun _ => P.step1AdvSub_aInLen ..,
       fun o => by
         have hC0 : (bN.sub o).numCallers ≤ 1 := by rw [(bN.hMatch o).1]; simpa using N₀.hCallers
         rw [P.step1AdvSub_timeBudget]; dsimp only [step1AdvSub]; rw [htI, htS, htF]
         have hT := refuseStep_time_le (q := q) G_geom.hw_lo G_geom.hw_hi E.hℓ E.hnRed E.hnAns hC0
           (subT := (bN.sub o).timeBudget)
         omega,
       fun o q_sub hSub () => by
         rw [P.step1AdvSub_comp]
         exact isQueryBoundP_mono_nat
           (step1_isQueryBoundP_restrictAnsAt hSem.liftQB (hMakeS _ hLS o (bN.sub o) (bN.hAIn o))
             (bN.hQB o q_sub hSub) ()).1 (by simp),
       fun hLiftW o q_sub wEx_sub hSub () => by
         rw [P.step1AdvSub_comp]
         exact ambPrimWords_mono (by simp) (by simp)
           (step1_ambPrimWords_restrictAnsAt hLiftW (hMakeS _ hLS o (bN.sub o) (bN.hAIn o))
             le_rfl le_rfl le_rfl (by dsimp; unfold guardQWordsMax; omega) (bN.hAW hLiftW o q_sub wEx_sub hSub) ()),
       fun y hy () => by
         rw [P.step1AdvSub_comp]
         exact hSim hLS hSem y hy (bN.sub (E.f_ctx y)) (bN.hAIn (E.f_ctx y)) (hC (E.f_ctx y)) (bN.hEq y hy ())⟩)

/-- Hop `0 → 1`: `refuseCorrB0Transducer` (`nIOCoeff = 283`, `quadCoeff = 1`, `c_acc = 0`). -/
private theorem chainRefuse
    (N₀ : ChainNode E B (SessG ℓ) E.ansSess n_red (fun _ => True) Unit 0 0 q 0 0 0 0
      (fun y () => A_ext y)) :
    Nonempty (ChainNodeHonest E B (SessG ℓ) E.ansSess n_red (fun _ => True) Unit 0
      (SessHonestAns (sessRefuseCtCap ℓ) w) 1 q 0 283 1 B.refuseInstr
      (fun y () => refuseCorrB0 (A_ext y))) := by
  obtain ⟨G_geom, hTH_bank, hwTH, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  obtain ⟨hRefB, hRefStepB, hwRefStep⟩ :=
    refuseBounds_sessionChain E.hWin E.hℓ E.hqInst E.hnRed E.hnAns E.hnAnsPos hTH_bank hwTH
  let M : RefuseParams := ⟨sessRefuseCtCap ℓ, w, n_red, nAns_sess, q⟩
  have hSlotN : wordsFor w n_red ≤ ChainSlotW w ℓ qep q n :=
    (hBuf n_red
      (le_trans E.hnRed (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 8))
        (le_trans (Nat.le_add_right _ (256 * ℓ)) (Nat.le_add_right _ _))))).1
  obtain ⟨hQ64, hQSm⟩ := q_lt_pow64_and_immCapC E.hq32
    (le_trans (Nat.le_add_right q 3) (Nat.le_mul_of_pos_left _ (by decide)))
  have hQFit : Fits w q := lt_of_lt_of_le hQ64 (Nat.pow_le_pow_right (by decide) G_geom.hw_lo)
  have hDesc : red1Bits (refuseCorrB0Transducer M) < 1048576 := by
    have h0 := refuseCorrB0Transducer_descBits_lt M hRefB; norm_num at h0; exact h0
  exact chainRefuse_of_transducer E B N₀ G_geom hDesc (le_of_eq (refuseCorrB0Transducer_len_eq M))
    rfl rfl rfl
    (fun T hLS o sub hAIn =>
      refuseCorrB0_step1Spec_at T.AE hLS E.hLawPt E.hNEPrim ⟨0, by decide⟩ M E.ansSess
        E.hAnsSessPos E.hAnsSessLe G_geom hRefB sub hSlotN (env_initP0_pres E o)
        hAIn hQFit hQSm hRefStepB hwRefStep)
    (fun hLS hSem y hy sub hAIn hCall hEq =>
      refuseCorrB0_sim_eqOnHonest_at (P := P_args) hSem M E.ansSess E.hAnsSessLe hRefB hCall
        (refuseCorrB0_step1Spec_at _ hLS E.hLawPt E.hNEPrim ⟨0, by decide⟩ M E.ansSess
          E.hAnsSessPos E.hAnsSessLe G_geom hRefB sub hSlotN (env_initP0_pres E (E.f_ctx y))
          hAIn hQFit hQSm hRefStepB hwRefStep)
        (E.hBaseAq y hy) (E.hBaseFit y hy) hEq)

/-- Parametric 1-stage `ChainNodeHonest → ChainNode` combinator (`d = j.val → j.val + 1`,
`c_acc → c_acc + c_map`, `nIOCoeff → nIOCoeff + (2 * k_io + 144 + m_in + 4 * (4 * m_out + 22 * m_ans))`,
`quadCoeff → quadCoeff + (2 * quad_in + 1)`). -/
private theorem chainStep1
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [∀ t, Inhabited (G_out t)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    (hLawOut : LawfulBitCodec G_out.Domain) (hNEOut : ShortAnsNonemptyAt G_out ansG_out)
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec In] [BitCodec aIn]
    (dIn : In) (dA : aIn) (j : Fin 8) (k_io quad_in m_in m_out m_ans : ℕ)
    {c_acc nIOCoeff quadCoeff instrAcc qF qOut c_map tBudget outInLen capB capI : ℕ}
    {R : OracleRAMTransducer} (toIn : Ctx → outIn → In)
    (inMode : StageInMode) (paMode : PassAInMode)
    {A_sem : Y → aIn → OracleComp (unifSpec + G_in) Bool}
    (N : ChainNodeHonest E B G_in ansG_in n_in qPredIn aIn paMode.bitLen ansPredIn j.val qF c_acc
      nIOCoeff quadCoeff instrAcc A_sem)
    (hnInBuf : ChainBufLe ℓ qep q n n_in) (hnInSplit : ChainSplitLe ℓ qep q n m_in n_in)
    (hAnsOutLe : ∀ gq : G_out.Domain, qPredOut gq → (BitCodec.encode gq).length ≤ n_out → ansG_out gq ≤ nAns_out)
    (hTotOutBuf : ChainBufLe ℓ qep q n (n_out + nAns_out))
    (hnOutSplit : ChainSplitLe ℓ qep q n m_out n_out) (hnAnsOutSplit : ChainSplitLe ℓ qep q n m_ans nAns_out)
    (hqFLe : qF ≤ q + 2) (hkIOLe : k_io ≤ 2048) (hqInLe : quad_in ≤ 8)
    (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (htBLe : tBudget ≤ 65536 * c_map + quad_in * 2 ^ 40 * (q + 3) ^ 2 +
      2 ^ 24 * (q + 2) * (ℓ + 1) + k_io * (qF + 1) * (n_red + 1) + 1024)
    (hIn : ChainInSpec E j (j.val + 1) (upGQSlot w (ChainSlotW w ℓ qep q n) (j.val + 1)) outInLen toIn inMode)
    (hPassALe : paMode.bitLen ≤ 256)
    (hSpec : SessAdv1Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In aIn dA paMode
      w n_red qF qOut c_map tBudget P_args.impl R qPredIn qPredOut ansPredIn bPrim)
    (hCapBLe : capB ≤ B.tierL_B) (hRedCap : Red1RelocCap P capB capI R) :
    Nonempty (ChainNode E B G_out ansG_out n_out qPredOut outIn outInLen (j.val + 1) qOut
      (c_acc + c_map)
      (nIOCoeff + (2 * k_io + 144 + m_in + 4 * (4 * m_out + 22 * m_ans)))
      (quadCoeff + (2 * quad_in + 1)) (instrAcc + capI)
      (fun y x_out =>
        runAdv P_args G_out (gameOf G_in) dIn dA w qF qOut c_map R (A_sem y)
          (toIn (E.f_ctx y) x_out))) := by
  let nIO := sessionIOBound ℓ qep n
  obtain ⟨G_geom, _, _, hSlotIn, hFitIn, hQFFit, hQFSm, hBuf⟩ := chainStep_buf_and_qF E hnInBuf hqFLe
  obtain ⟨hSlotOut, hFitTotOut, hBufOut⟩ := chainStep_bufOut hBuf hTotOutBuf
  have hPassAFits := passAFits_of_le_256 (w := w) (slotWords := ChainSlotW w ℓ qep q n) paMode hPassALe
    fun a ha => by
      obtain ⟨hS, hF, _⟩ := hBuf a (le_bufBound_of_le_768 (le_trans ha (by norm_num : 256 ≤ 768)))
      exact ⟨lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (Nat.le_of_lt hF), hS⟩
  obtain ⟨hTBank1, hwTime1⟩ := stage_timeBank_and_wTime E hqFLe hcMapLe hkIOLe hqInLe (by decide) htBLe
  obtain ⟨tInit, tStep, tFin, Q_init, Q_step, Q_fin, Inv, hr', hMakeS, hStepPred,
      htI, htS, htF, hTBnd, hQP, hQGI, hQGS, hQGF, hbI, hbS, hbF, hwEx⟩ :=
    sessAdv1Spec_to_step1Spec_ctx E.hLawPt hLawOut dIn dA j G_geom outInLen toIn inMode paMode
      hSlotIn hFitIn hSlotOut hAnsOutLe hFitTotOut hBufOut hIn.hFits hIn.hSmall hIn.hSpec hIn.h4096
      (env_initP0_pres E) hPassAFits hQFFit hQFSm hTBank1 hwTime1 hSpec
  let R' := tighten1 R tInit tStep tFin
  let ws := advWire ℓ Pt G_out (gameOf G_in) dIn dA
  have hPaCode : passAInCodeLen paMode ≤ 24 := by cases paMode <;> simp [passAInCodeLen]
  have hProgB' : ramProgramBits R'.initP + ramProgramBits R'.handleP +
      ramProgramBits R'.finishP ≤ B.tierL_B := hRedCap.1.trans hCapBLe
  have hCost1' : P.cost1 R' + 500 * 60 + 500 * 24 + 200000 ≤ capI := by
    dsimp only [R']; rw [P.cost1_tighten]; exact hRedCap.2
  obtain ⟨hqMax, hWExMono⟩ := step_wEx_bounds E (c_acc := c_acc) (d := j.val) hqFLe hcMapLe hwEx
  refine chainStep_core E B j 3 (by decide) (dC := c_map)
    (dNIO := 2 * k_io + 144 + m_in + 4 * (4 * m_out + 22 * m_ans)) (dQuad := 2 * quad_in + 1)
    (dInstr := capI) N
    (fun bN hLS o hC => P.step1AdvSub j G_geom (bN.sub o) hC R' hr' ws outInLen (toIn o) inMode paMode
      qF Q_init Q_step Q_fin (hMakeS _ hLS o (bN.sub o) (bN.hAIn o)))
    (fun hCD =>
      ⟨by rw [P.step1AdvSub_numCallers]; rfl,
       by have h0Eq := (N.coin.hMatch E.dfltCtx).2.2.1; have h0Le := N.hCodeLen
          have uI := stageUnitLen2_le_desc r_A j hr' R'.initP
          have uH := stageUnitLen2_le_desc r_A j hr' R'.handleP
          have uF := stageUnitLen2_le_desc r_A j hr' R'.finishP
          have hSC := B.codeLen_le hProgB'; have hIC := hIn.hCodeLe
          rw [P.step1AdvSub_codeLen]; dsimp only [step1AdvSub, step1CodeLen, step1RawBridgeOff]
          rw [h0Eq, Nat.add_mul, Nat.one_mul]; omega,
       by have h0D := N.hInstr_dflt; have h0I := N.hInstrBits; have hIC := hIn.hCodeLe
          rw [P.step1AdvSub_instrBitsBound]; omega⟩)
    (fun bN hLS hSem hCD hC =>
      ⟨fun o => P.subMatchesSkel_step1_congr (subMatchesSkel_step1_congr (N.coin.hMatch E.dfltCtx) (bN.hMatch o) hCD (hC o) _ _),
       fun _ => P.step1AdvSub_aInLen ..,
       fun o => by
         have hSubC : (bN.sub o).numCallers ≤ 1 + 6 * j.val := by rw [(bN.hMatch o).1]; exact N.hCallers
         rw [P.step1AdvSub_timeBudget]; dsimp only [step1AdvSub, R', tighten1]
         exact chainStep1_timeStep_le (j := j) G_geom.hw_hi E.hnRed hSubC hqFLe hIn.hStepLe hPassALe
           hbI hbS hbF hQGI hQGS hQGF hQP hwEx hTBnd htBLe hnInSplit hnOutSplit hnAnsOutSplit,
       fun o q_sub hSub x_out => by
         rw [P.step1AdvSub_comp]
         exact isQueryBoundP_mono_nat
           (step1_isQueryBoundP_restrictAnsAt hSem.liftQB (hMakeS _ hLS o (bN.sub o) (bN.hAIn o))
             (bN.hQB o q_sub hSub) x_out).1 (step_add_qb_mono hQP),
       fun hLiftW o q_sub wEx_sub hSub x_out => by
         rw [P.step1AdvSub_comp]
         exact ambPrimWords_mono (step_add_qb_mono hQP) (hWExMono wEx_sub)
           (step1_ambPrimWords_restrictAnsAt hLiftW (hMakeS _ hLS o (bN.sub o) (bN.hAIn o))
             hbI hbS hbF hqMax (bN.hAW hLiftW o q_sub wEx_sub hSub) x_out),
       fun y hy x_out => by
         rw [P.step1AdvSub_comp]
         exact step1_sim_eqOnAnsAt_runAdv (P := P_args) (R := R) hSem hNEOut (hC (E.f_ctx y))
           (hMakeS _ hLS (E.f_ctx y) (bN.sub (E.f_ctx y)) (bN.hAIn (E.f_ctx y))) hStepPred
           htI htS htF hQP hSpec.hQOutSem (bN.hQGame y hy) (bN.hEq y hy) x_out (hIn.h4096 (E.f_ctx y) x_out)⟩)

/-- Shared-fuel 2-stage `ChainNode → ChainNode` combinator via `step2AdvSubShared`
(`d = j.val → j.val + 1`, `c_acc → c_acc + c_map`, `nIOCoeff → nIOCoeff + 2444`,
`quadCoeff → quadCoeff + 5`). -/
private theorem chainStep2
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [∀ t, Inhabited (G_out t)]
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    (hLawOut : LawfulBitCodec G_out.Domain) (hNEOut : ShortAnsNonemptyAt G_out ansG_out)
    {In : Type} [BitCodec In] (dIn : In) (j : Fin 8)
    {c_acc nIOCoeff quadCoeff instrAcc qF qOut c_map capB capI : ℕ}
    {R : TwoStageRAMTransducer} (toIn : Ctx → Unit → In) (inMode : StageInMode)
    {A_sem : Y → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : ChainNode E B G_in ansG_in n_in qPredIn Unit 0 j.val qF c_acc nIOCoeff quadCoeff instrAcc A_sem)
    (hnInBuf : ChainBufLe ℓ qep q n n_in) (hnInSplit : ChainSplitLe ℓ qep q n 4 n_in)
    (hAnsInLe : ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → ansG_in gq ≤ nAns_in)
    (hnAnsInSplit : nAns_in ≤ 2 ^ 28 * (q + 3))
    (hAnsOutLe : ∀ gq : G_out.Domain, qPredOut gq → (BitCodec.encode gq).length ≤ n_out → ansG_out gq ≤ nAns_out)
    (hTotOutBuf : ChainBufLe ℓ qep q n (n_out + nAns_out))
    (hnOutSplit : ChainSplitLe ℓ qep q n 4 n_out) (hnAnsOutSplit : nAns_out ≤ 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2) (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (hIn : ChainInSpec E j (j.val + 1) (upGQSlot w (ChainSlotW w ℓ qep q n) (j.val + 1)) 0 toIn inMode)
    (hSpec : SessAdv2Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In w n_red qF qOut c_map
      (sessPhaseTimeMulti ℓ q qF c_map n_red) P_args.impl R qPredIn qPredOut bPrim)
    (hCapBLe : capB ≤ B.tierL_B) (hRedCap : Red2RelocCap P capB capI R) :
    Nonempty (ChainNode E B G_out ansG_out n_out qPredOut Unit 0 (j.val + 1) qOut (c_acc + c_map)
      (nIOCoeff + 2444) (quadCoeff + 5) (instrAcc + capI)
      (fun y () =>
        runAdv2 P_args G_out (gameOf G_in) dIn () w qF qOut c_map R (A_sem y)
          (toIn (E.f_ctx y) ()))) := by
  let nIO := sessionIOBound ℓ qep n
  obtain ⟨G_geom, _, _, hSlotIn, hFitIn, hQFFit, hQFSm, hBuf⟩ := chainStep_buf_and_qF E hnInBuf hqFLe
  obtain ⟨hSlotAnsIn, _⟩ := chainStep_bufAnsIn hBuf hnAnsInSplit
  obtain ⟨hSlotOut, hFitTotOut, hBufOut⟩ := chainStep_bufOut hBuf hTotOutBuf
  obtain ⟨hTBank, hwTime⟩ :=
    stage_timeBank_and_wTime (tBudget := sessPhaseTimeMulti ℓ q qF c_map n_red) E hqFLe hcMapLe
      (by decide) (by decide) (by decide) le_rfl
  obtain ⟨tInit, tPre, tRes, tPost, tCD, tFin,
      Q_init, Q_pre, Q_res, Q_post, Q_cd, Q_fin, InvPre, InvPost, InvFin,
      hr', hMakeS, htI, htPr, htR, htPo, htC, htF, hTBnd, hQP,
      hQGI, hQGPr, hQGR, hQGPo, hQGC, hQGF, hbI, hbPr, hbR, hbPo, hbC, hbF, hwEx⟩ :=
    sessAdv2Spec_to_step2Spec_ctx E.hLawPt hLawOut dIn j G_geom 0 toIn inMode
      hSlotIn hFitIn hAnsInLe hSlotAnsIn hSlotOut hAnsOutLe hFitTotOut hBufOut
      hIn.hFits hIn.hSmall hIn.hSpec hIn.h4096 (env_initP0_pres E) hQFFit hQFSm hTBank hwTime hSpec
  let R' := tighten2 R tInit tPre tRes tPost tCD tFin
  let ws := advWire2 ℓ Pt G_out (gameOf G_in) dIn ()
  have hProgB' : ramProgramBits R'.initP + ramProgramBits R'.handlePreP +
      ramProgramBits R'.resumeP + ramProgramBits R'.handlePostP +
      ramProgramBits R'.chDoneP + ramProgramBits R'.finishP ≤ B.tierL_B := hRedCap.1.trans hCapBLe
  have hCost2' : P.cost2 R' + 500 * 60 + 500 * 24 + 200000 ≤ capI := by
    dsimp only [R']; rw [P.cost2_tighten]; exact hRedCap.2
  obtain ⟨hqMax, hWExMono⟩ := step_wEx_bounds E (c_acc := c_acc) (d := j.val) hqFLe hcMapLe hwEx
  refine chainStep_core E B j 6 le_rfl (dC := c_map) (dNIO := 2444) (dQuad := 5) (dInstr := capI) N
    (fun bN hLS o hC => P.step2AdvSubShared j G_geom (bN.sub o) hC R' hr' ws 0 (toIn o) inMode .unitAIn
      qF Q_init Q_pre Q_res Q_post Q_cd Q_fin (hMakeS _ hLS o (bN.sub o) (bN.hAIn o)))
    (fun hCD =>
      ⟨by rw [P.step2AdvSubShared_numCallers]; rfl,
       by have h0Eq := (N.coin.hMatch E.dfltCtx).2.2.1; have h0Le := N.hCodeLen
          have u1 := stageUnitLen2_le_desc r_A j hr' R'.initP
          have u2 := stageUnitLen2_le_desc r_A j hr' R'.handlePreP
          have u3 := stageUnitLen2_le_desc r_A j hr' R'.resumeP
          have u4 := stageUnitLen2_le_desc r_A j hr' R'.handlePostP
          have u5 := stageUnitLen2_le_desc r_A j hr' R'.chDoneP
          have u6 := stageUnitLen2_le_desc r_A j hr' R'.finishP
          have hSC := B.codeLen_le hProgB'; have hIC := hIn.hCodeLe
          rw [P.step2AdvSubShared_codeLen]
          dsimp only [step2AdvSubShared, step2AdvSubCore, step2CodeLen, step2RawBridgeOff, passAInCodeLen]
          rw [h0Eq, Nat.add_mul, Nat.one_mul]; omega,
       by have h0D := N.hInstr_dflt; have h0I := N.hInstrBits; have hIC := hIn.hCodeLe
          rw [P.step2AdvSubShared_instrBitsBound]; dsimp only [passAInCodeLen]; omega⟩)
    (fun bN hLS hSem hCD hC =>
      ⟨fun o => P.subMatchesSkel_step2Shared_congr (subMatchesSkel_step2Shared_congr (N.coin.hMatch E.dfltCtx) (bN.hMatch o) hCD (hC o) _ _),
       fun _ => P.step2AdvSubShared_aInLen ..,
       fun o => by
         have hSubC : (bN.sub o).numCallers ≤ 1 + 6 * j.val := by rw [(bN.hMatch o).1]; exact N.hCallers
         rw [P.step2AdvSubShared_timeBudget]; dsimp only [step2AdvSubShared, step2AdvSubCore, R', tighten2]
         simp only [↓reduceIte]
         exact chainStep2_timeStep_le (j := j) G_geom.hw_hi E.hnRed hSubC hqFLe hIn.hStepLe
           hbI hbPr hbR hbPo hbC hbF hQGI hQGPr hQGR hQGPo hQGC hQGF hQP hwEx hTBnd
           hnInSplit hnAnsInSplit hnOutSplit hnAnsOutSplit,
       fun o q_sub hSub () => by
         rw [P.step2AdvSubShared_comp]
         exact isQueryBoundP_mono_nat
           (step2Shared_isQueryBoundP_restrictAnsAt hSem.liftQB (hMakeS _ hLS o (bN.sub o) (bN.hAIn o))
             (bN.hQB o q_sub hSub) ()).1 (step_add_qb_mono hQP),
       fun hLiftW o q_sub wEx_sub hSub () => by
         rw [P.step2AdvSubShared_comp]
         exact ambPrimWords_mono (step_add_qb_mono hQP) (hWExMono wEx_sub)
           (step2Shared_ambPrimWords_restrictAnsAt hLiftW (hMakeS _ hLS o (bN.sub o) (bN.hAIn o))
             hbI hbPr hbR hbPo hbC hbF hqMax (bN.hAW hLiftW o q_sub wEx_sub hSub) ()),
       fun y hy () => by
         rw [P.step2AdvSubShared_comp]
         exact step2Shared_sim_eqOnAnsAt_runAdv2 (P := P_args) (R := R) hSem hNEOut (hC (E.f_ctx y))
           (hMakeS _ hLS (E.f_ctx y) (bN.sub (E.f_ctx y)) (bN.hAIn (E.f_ctx y)))
           htI htPr htR htPo htC htF hQP hSpec.hQOutSem (bN.hQGame y hy ()) (bN.hEq y hy ()) () (hIn.h4096 (E.f_ctx y) ())⟩)

/-- Top-level oracle-leaf closer (`ChainNode → CL.OracleCert`) via `closeAdvSub` or `guardCloseAdvSub`
+ `eqOnAnsAt_simPrimAdv_capInrChal_of_isQueryBoundP`. -/
private theorem chainCloseAdv
    (CL : ChainCloser E B.D_sess P_out)
    {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ)
    {n_W nAns_W d q_chal q_chal_max c_acc nIOCoeff quadCoeff instrAcc : ℕ}
    {A_sem : Y → Unit → OracleComp (unifSpec + W_leaf) Bool}
    (N : ChainNode E B W_leaf bChal n_W (fun _ => True) Unit 0 d q_chal c_acc nIOCoeff quadCoeff
      instrAcc A_sem)
    (hLawW : LawfulBitCodec W_leaf.Domain) (hNEW : ShortAnsNonemptyAt W_leaf bChal)
    (hSigmaW : ∀ (wq : W_leaf.Domain) (a : W_leaf.Range wq),
      ∃ ansBits : List Bool,
        BitCodec.encode (⟨wq, a⟩ : Σ q', W_leaf.Range q') = BitCodec.encode wq ++ ansBits)
    (hAnsWLe : ∀ wq : W_leaf.Domain, (BitCodec.encode wq).length ≤ n_W → bChal wq ≤ nAns_W)
    (hTotWBuf : n_W + nAns_W ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hWCase :
      (q_chal ≤ q + 3 ∧
        n_W ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3) ∧
        nAns_W ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3)) ∨
      (q_chal ≤ 2 * (q + 3) ∧ n_W ≤ 4096 ∧ nAns_W ≤ 2 ^ 17))
    (hqChalMax : q_chal ≤ q_chal_max)
    (hcAccLe : c_acc ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIOLe : nIOCoeff ≤ 16050) (hqdLe : quadCoeff ≤ 72) (hInstrLe : instrAcc ≤ B.maxInstr) :
    CL.OracleCert W_leaf bChal q_chal_max (fun y => A_sem y ()) := by
  let bA := N.adv W_leaf bChal
  let slotWords := ChainSlotW w ℓ qep q n
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  have hPow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) G_geom.hw_hi
  obtain ⟨hSlotQA1, hFitQA2, hBufQA2⟩ := hBuf (n_W + nAns_W) hTotWBuf
  have hSlotQA : wordsFor w (n_W + nAns_W) ≤ 2 * slotWords :=
    le_trans hSlotQA1 (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨hSlotAns, _, _⟩ := hBuf nAns_W (le_trans (Nat.le_add_left _ _) hTotWBuf)
  have hBufQA : wordsFor w (n_W + nAns_W + 1) ≤ bankSz w :=
    le_trans (wordsFor_mono w (Nat.add_le_add_left (by decide : 1 ≤ 2) _))
      (le_trans (Nat.le_add_left _ 1) hBufQA2)
  have hFitQA : Fits w (n_W + nAns_W + 1) :=
    lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) (Nat.le_of_lt hFitQA2)
  have hCallerLe64 : N.skel.numCallers ≤ 64 := by
    clear hPow64 hPow192; have := N.hCallers; have := N.hd_le; omega
  let chainExtraTime := chainExtraTimeOf ℓ qep q n c_acc nIOCoeff quadCoeff d
  let prol := E.prolAdv W_leaf bChal d N.hd_le N.skel.numCallers hCallerLe64 chainExtraTime c_acc
  obtain ⟨hProlCB, hProlNC, hProlCL, hProlIB, hProlSubT, hProlTotB⟩ :=
    E.hProlAdv_bounds W_leaf bChal d N.hd_le N.skel.numCallers hCallerLe64 chainExtraTime c_acc
  have hProlCompEq := E.hProlAdv_comp W_leaf bChal d N.hd_le N.skel.numCallers hCallerLe64
    chainExtraTime c_acc
  have hcAccCap : c_acc ≤ sessionPrimCap ℓ qep qInst := by
    clear hPow64 hPow192; unfold sessionPrimCap; omega
  have hFitQPrim : Fits w (c_exec + c_acc) := by
    have h := E.hFitsCExec; unfold Fits at h ⊢; clear hPow64 hPow192; omega
  have hFitQChal : Fits w q_chal := by
    have hq2 : q_chal ≤ 2 * (q + 3) := by
      rcases hWCase with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
      · exact le_trans h1 (Nat.le_mul_of_pos_left _ (by decide))
      · exact h1
    exact lt_of_lt_of_le (q_lt_pow64_and_immCapC E.hq32 hq2).1 hPow64
  have hCallersFit : N.skel.numCallers + prol.numCallers + 1 < 2 ^ 64 := by
    dsimp only [prol]; clear hPow64 hPow192; omega
  have hProgLenSmall : 1100 + 2 * (N.skel.numCallers + prol.numCallers) +
      prol.codeLen + N.skel.codeLen < immCapC := by
    have hDB : D_base < 2 ^ 192 := lt_of_lt_of_le E.hFitsDB hPow192
    have hCL := N.hCodeLen; have hd8 := N.hd_le
    have hd58 : d * B.codeSlack ≤ 8 * B.codeSlack := Nat.mul_le_mul_right _ hd8
    have hNum : 8 * B.codeSlack + 4 * 2 ^ 192 + 50000 < immCapC := B.hCodeImm
    dsimp only [prol]; clear hPow64 hPow192; omega
  have hProlNoChal := E.hProlAdv_noChal W_leaf bChal
  have hQB0 := E.hProlAdv_qb W_leaf bChal (fun o => (bA.sub o).comp ()) c_acc
    (fun o q_sub hSub =>
      isQueryBoundP_mono_pred
        (bA.hQB o q_sub (isQueryBoundP_mono_pred hSub (by rintro (_ | (_ | _)) h <;> simp at h ⊢) le_rfl) ())
        (by rintro (_ | (_ | _)) h <;> simp [liftPred, clsPredTwoSum] at h ⊢) le_rfl)
  rw [← hProlCompEq] at hProlNoChal hQB0
  have hSubTime : ∀ o, (bA.sub o).timeBudget ≤ prol.subTime o :=
    fun o => le_trans (bA.hTime o)
      (le_trans (by dsimp only [chainExtraTime, chainExtraTimeOf]; exact (by ring : _ = _).le) (hProlSubT o))
  have hT_le :
      (8 + prol.totalBudget +
        (q_chal * topChalStepCost w (N.skel.numCallers + prol.numCallers) n_W nAns_W + 10)) +
      sessGuardTimeSlack ℓ qep qInst n ≤
      sessionTimeH ℓ qep qInst T_base n := by
    unfold sessGuardTimeSlack
    exact chainCloseAdv_time_le G_geom.hw_lo E.hℓ E.hqInst N.hd_le N.hCallers hProlNC
      hcAccLe hnIOLe hqdLe hWCase hProlTotB
  have hD_le :
      (natFieldBits r_A + prol.instrBitsBound + N.skel.instrBitsBound +
        500 * (515 + 2 * (N.skel.numCallers + prol.numCallers)) + 800) +
      sessGuardDescSlack ≤
      sessionDescH B.D_sess D_base := by
    have hIB := N.hInstrBits
    have hNum : 150000 + instrAcc + 500 * (515 + 2 * 65) + 800 + sessGuardDescSlack ≤
        B.D_sess := B.closeAdv_l2_le hInstrLe
    dsimp only [prol] at hProlNC hProlIB ⊢; unfold sessionDescH
    clear hPow64 hPow192 hSlotQA1 hFitQA2 hBufQA2 hSlotQA hSlotAns hBufQA hFitQA
      hFitQPrim hFitQChal hCallersFit hProgLenSmall hProlNoChal hQB0 hSubTime
      hProlCompEq hBuf G_geom hT_le CL; omega
  have hQ_le : c_exec + c_acc ≤ c_base + sessionPrimCap ℓ qep qInst :=
    Nat.add_le_add E.hc_exec_le hcAccCap
  have hLeafSem : ∀ y ∈ support oa_ext,
      eqOnAnsAt (spec := W_leaf) bChal
        (simulateQ (simPrimAdv ambImpl W_leaf) (capInrChal q_chal ((bA.sub (E.f_ctx y)).comp ())))
        (A_sem y ()) :=
    fun y hy =>
      (eqOnAnsAt_simPrimAdv_capInrChal_of_isQueryBoundP ambImpl
        (bA.hQGame y hy ())).trans (bA.hEq y hy ())
  cases CL with
  | unguarded _ =>
      obtain ⟨g, hQChal, hQPrim, hTgt, hEqG⟩ :=
        closeAdvSub (E.AE_adv W_leaf bChal) (E.hSimAmbEq_adv W_leaf bChal) G_geom N.hd_le hLawW
          (shortAnsNonemptyAt_sum E.hNES₀ hNEW) hSigmaW hAnsWLe hSlotQA hSlotAns hBufQA hFitQA
          prol N.skel bA.sub hProlCB bA.hMatch bA.hAIn hSubTime
          (c_exec + c_acc) q_chal hFitQPrim hFitQChal hCallersFit
          (by clear hPow64 hPow192; omega) hProlNoChal hQB0
      rw [hProlCompEq] at hEqG
      exact ⟨fun o => capInrChal q_chal ((bA.sub o).comp ()),
        g, _, _, q_chal, c_exec + c_acc,
        hqChalMax, hT_le, hQ_le, hD_le, hQChal, hQPrim, hTgt, hEqG, hLeafSem⟩
  | guarded gh _ =>
      obtain ⟨_, hEllFit, hAbortFit, hSlackLe⟩ :=
        chainGuard_fits_and_slack_le E.hWin E.hℓ E.hqInst E.hW gh.hBExecLe
      have hGuardB := gh.hProlAdv_guardB W_leaf bChal
        (fun o => capInrChal q_chal ((bA.sub o).comp ()))
        hcAccLe (chain_wEx_le E.hqInst hcAccLe N.hd_le)
        (fun o q_sub wEx_sub hSub =>
          ambPrimWords_capInrChal q_chal _
            (bA.hAW (gh.hLiftW_adv W_leaf bChal) o q_sub wEx_sub hSub ()))
      rw [← hProlCompEq] at hGuardB
      obtain ⟨g', hQChal, hQPrim, hTgt, hEqG⟩ :=
        guardCloseAdvSub gh.kindAdv (gh.hSpecAdv W_leaf bChal) gh.hPtEq gh.hkPt
          (E.AE_adv W_leaf bChal) (E.hSimAmbEq_adv W_leaf bChal) G_geom N.hd_le hLawW
          (shortAnsNonemptyAt_sum E.hNES₀ hNEW) (shortAnsNonemptyAt_sum gh.hNE_head hNEW)
          hSigmaW hAnsWLe hSlotQA hSlotAns hBufQA hFitQA
          prol N.skel bA.sub hProlCB bA.hMatch bA.hAIn hSubTime
          (c_exec + c_acc) q_chal hFitQPrim hFitQChal hCallersFit gh.hrA hEllFit
          hProgLenSmall hAbortFit hProlNoChal hQB0 hGuardB
      rw [hProlCompEq] at hEqG
      exact ⟨fun o => capInrChal q_chal ((bA.sub o).comp ()),
        g', _, _, q_chal, c_exec + c_acc,
        hqChalMax, guardTime_le_of_slack hSlackLe hT_le, hQ_le, guardDesc_le_of_slack hD_le,
        hQChal, hQPrim, hTgt, hEqG, hLeafSem⟩

private abbrev CoinCloseRes (S₀ : OracleSpec.{0, 0} ι₀)
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    (bS₀ bTgt : S₀.Domain → ℕ) (w qPrim T D : ℕ)
    (comp : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Bool) : Prop :=
  ∃ g : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Bool,
    (∀ rc, IsQueryBoundP (g rc) (fun q' => q'.isRight = true) qPrim) ∧
    TargetRAMWithin S₀ w sessionWireMin bTgt T qPrim D g ∧
    ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
      eqOnAnsAt (spec := S₀) bS₀ (g rc) (comp rc)

private theorem chainCoinClose_core
    (CL : ChainCloser E B.D_sess P_out)
    {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Rel : OracleComp (unifSpec + G_in) Bool → OracleComp (unifSpec + G_in) Bool → Prop}
    (j : Fin 8) {c_acc nIOCoeff quadCoeff instrAcc qF c_map wExSum : ℕ}
    {A_sem : Y → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : ChainNodeRel E B G_in ansG_in n_in qPredIn Unit 0 Rel j.val qF c_acc nIOCoeff quadCoeff
      instrAcc A_sem)
    (G_geom : BankGeom w (ChainSlotW w ℓ qep q n))
    (inMode : StageInMode) (hInCodeLe : stageInCodeLen w inMode ≤ 60)
    (k0 addK unitSum : ℕ) (hk0 : k0 ≤ 1200) (hAddK : addK ≤ 6) (hUnits : unitSum ≤ 5 * B.tierL_B + 4000)
    (hqFLe : qF ≤ q + 2) (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (hcAccLe : c_acc + c_map ≤ 3 * sessionCostSum ℓ qep qInst)
    (hwEx : wExSum ≤ 64 * c_map + 4 * (qF + 1) * (n_red + 1))
    (evalC : Ctx → (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Bool)
    (D_sem : Y → PRGAdversary (BitVec 256 × BitVec 256))
    (T_fn D_fn : ℕ → ℕ → ℕ)
    (hQBStep : ∀ (o : Ctx) (q_sub : ℕ),
      ChainNodeQB (S₀ := S₀) (bS₀ := bS₀) E.ansSess ((E.baseSub_coin o).comp ()) q_sub →
      ∀ rc : BitVec 256 × BitVec 256,
        IsQueryBoundP (simulateQ (restrictAnsAt (spec := S₀) bS₀) (evalC o rc))
          (fun q' => q'.isRight = true) (q_sub + (c_acc + c_map)))
    (hAWStep : ∀ (_ : AmbEnvLiftWords E.CE_coin.AE w (guardQWordsMax ℓ qep qInst n))
      (_ : CoinTopEnvLiftWords E.CE_coin w (guardQWordsMax ℓ qep qInst n))
      (_ : 258 + wExSum / 2 ≤ guardQWordsMax ℓ qep qInst n)
      (o : Ctx) (q_sub wEx_sub : ℕ),
      ChainNodeAW (S₀ := S₀) (bS₀ := bS₀) E.ansSess w ℓ qep qInst n ((E.baseSub_coin o).comp ()) q_sub wEx_sub →
      ∀ rc : BitVec 256 × BitVec 256,
        AmbPrimWords (s0OfId (S₀ := S₀)) bS₀ w (guardQWordsMax ℓ qep qInst n)
          (simulateQ (restrictAnsAt (spec := S₀) bS₀) (evalC o rc))
          (q_sub + (c_acc + c_map)) (wEx_sub + ChainWEx ℓ qep q n c_acc j.val + wExSum))
    (hLeafSem : ∀ y ∈ support oa_ext, ∀ rc : BitVec 256 × BitVec 256,
      simulateQ (simPrimCoin ambImpl) (evalC (E.f_ctx y) rc) = D_sem y rc)
    (hTD : ∀ (prolTotB prolIB cBase : ℕ), cBase ≤ 50 →
      prolTotB ≤ T_base + q * (84 * (sessionIOBound ℓ qep n + 1) + 1600) +
        chainExtraTimeOf ℓ qep q n c_acc nIOCoeff quadCoeff j.val + 1000 →
      natFieldBits r_A + prolIB + E.baseSkel.instrBitsBound ≤ ramLinkFactor * D_base + 150000 →
      T_fn prolTotB cBase + sessGuardTimeSlack ℓ qep qInst n ≤ sessionTimeH ℓ qep qInst T_base n ∧
      D_fn prolIB cBase + sessGuardDescSlack ≤ sessionDescH B.D_sess D_base)
    (hClose : ∀ (hCallerLe64 : N.skel.numCallers ≤ 64),
      let prol := E.prolCoin (j.val + 1) j.isLt N.skel.numCallers hCallerLe64
        (chainExtraTimeOf ℓ qep q n c_acc nIOCoeff quadCoeff j.val) (c_acc + c_map)
      let cBase := N.skel.numCallers + prol.numCallers
      let T_l := T_fn prol.totalBudget cBase
      let D_l := D_fn prol.instrBitsBound cBase
      prol.callerBase = N.skel.numCallers →
      Fits w (c_exec + (c_acc + c_map)) →
      N.skel.numCallers + prol.numCallers + addK < 2 ^ 64 →
      k0 + 2 * (cBase + addK) + prol.codeLen + N.skel.codeLen + stageInCodeLen w inMode + unitSum < immCapC →
      (∀ o, (N.coin.sub o).timeBudget ≤ prol.subTime o) →
      (∀ rc : BitVec 256 × BitVec 256,
        IsQueryBoundP (simulateQ (restrictAnsAt (spec := S₀) bS₀) (prol.comp rc >>= fun o => evalC o rc))
          (fun q' => liftPred (clsPredOne 0) q' = true) (c_exec + (c_acc + c_map))) →
      CoinCloseRes S₀ bS₀ bS₀ w (c_exec + (c_acc + c_map)) T_l D_l (fun rc => prol.comp rc >>= fun o => evalC o rc) ∧
      ∀ {P_gh : SessLeafPreds Pt ℓ} (gh : GuardedChainHooks E P_gh),
        26 * ℓ + 20000 < 2 ^ w →
        (∀ o < 15 * bankSz w,
          Fits w (3 * guardQLenMax w ℓ qep qInst n + 9 * ℓ + 2 ^ 23 + 8) ∧
          Fits w (o + wordsFor w (3 * guardQLenMax w ℓ qep qInst n + 9 * ℓ + 2 ^ 23 + 8))) →
        (∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
          CompGuardBudget (clsPredOne 0) gh.isScannedCoin (guardQLenMax w ℓ qep qInst n) w
            (simulateQ (restrictAnsAt (spec := S₀) bS₀) (prol.comp rc >>= fun o => evalC o rc))
            (guardChainB0 ℓ qep qInst n gh.B_exec)) →
        CoinCloseRes S₀ bS₀ gh.bS₀_head w (c_exec + (c_acc + c_map))
          (T_l + guardChainB0 ℓ qep qInst n gh.B_exec + abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n))
          (D_l + 1050000) (fun rc => prol.comp rc >>= fun o => evalC o rc)) :
    CL.CoinCert D_sem := by
  have hCallerLe64 : N.skel.numCallers ≤ 64 := by have := N.hCallers; have := j.isLt; omega
  let chainExtraTime := chainExtraTimeOf ℓ qep q n c_acc nIOCoeff quadCoeff j.val
  let prol := E.prolCoin (j.val + 1) j.isLt N.skel.numCallers hCallerLe64 chainExtraTime (c_acc + c_map)
  obtain ⟨hProlCB, hProlNC, hProlCL, hProlIB, hProlSubT, hProlTotB⟩ :=
    E.hProlCoin_bounds (j.val + 1) j.isLt N.skel.numCallers hCallerLe64 chainExtraTime (c_acc + c_map)
  have hCBLe : N.skel.numCallers + prol.numCallers ≤ 50 := by
    dsimp only [prol] at hProlNC ⊢; have := N.hCallers; have := j.isLt; omega
  have hCallersFit : N.skel.numCallers + prol.numCallers + addK < 2 ^ 64 := by omega
  have hProgLenSmall : k0 + 2 * (N.skel.numCallers + prol.numCallers + addK) + prol.codeLen +
      N.skel.codeLen + stageInCodeLen w inMode + unitSum < immCapC :=
    chainCoinProgLenSmall_of_bits B j G_geom.hw_hi E.hFitsDB N.hCodeLen hProlCL
      hInCodeLe hk0 (by dsimp only [prol] at hCBLe ⊢; omega) hUnits
  obtain ⟨hT_le, hD_le⟩ := hTD prol.totalBudget prol.instrBitsBound _ hCBLe hProlTotB hProlIB
  have hTotCap : c_acc + c_map ≤ sessionPrimCap ℓ qep qInst := by unfold sessionPrimCap; omega
  have hFitQPrim : Fits w (c_exec + (c_acc + c_map)) := by
    have h := E.hFitsCExec; unfold Fits at h ⊢; omega
  have hQBPrim : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := S₀) bS₀) (prol.comp rc >>= fun o => evalC o rc))
        (fun q' => liftPred (clsPredOne 0) q' = true) (c_exec + (c_acc + c_map)) := fun rc => by
    rw [E.hProlCoin_comp (j.val + 1) j.isLt N.skel.numCallers hCallerLe64 chainExtraTime (c_acc + c_map) rc]
    exact E.hProlCoin_qb rc (fun o => evalC o rc) (c_acc + c_map) fun o q_sub hSub =>
      isQueryBoundP_mono_pred
        (hQBStep o q_sub (isQueryBoundP_mono_pred hSub (by rintro (_ | (_ | _)) h <;> simp at h ⊢) le_rfl) rc)
        (by rintro (_ | _) h <;> simp [liftPred, clsPredOne] at h ⊢) le_rfl
  have hSubTime : ∀ o, (N.coin.sub o).timeBudget ≤ prol.subTime o :=
    fun o => le_trans (N.coin.hTime o)
      (le_trans (by dsimp only [chainExtraTime, chainExtraTimeOf]; exact (by ring : _ = _).le) (hProlSubT o))
  have hQ_le : c_exec + (c_acc + c_map) ≤ c_base + sessionPrimCap ℓ qep qInst :=
    Nat.add_le_add E.hc_exec_le hTotCap
  obtain ⟨hUn, hGd⟩ := hClose hCallerLe64 hProlCB hFitQPrim hCallersFit hProgLenSmall hSubTime hQBPrim
  cases CL with
  | unguarded _ =>
      obtain ⟨g, hQPrim, hTgt, hEqG⟩ := hUn
      exact ⟨evalC, g, _, _, c_exec + (c_acc + c_map), hT_le, hQ_le, hD_le, hQPrim, hTgt,
        fun rc hrc => by
          rw [← E.hProlCoin_comp (j.val + 1) j.isLt N.skel.numCallers hCallerLe64 chainExtraTime
            (c_acc + c_map) rc]
          exact hEqG rc hrc, hLeafSem⟩
  | guarded gh _ =>
      obtain ⟨_, hEllFit, hAbortFit, hSlackLe⟩ :=
        chainGuard_fits_and_slack_le E.hWin E.hℓ E.hqInst E.hW gh.hBExecLe
      obtain ⟨hqMax, hWExMono⟩ := step_wEx_bounds E (c_acc := c_acc) (d := j.val) hqFLe hcMapLe hwEx
      have hGuardB : ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
          CompGuardBudget (clsPredOne 0) gh.isScannedCoin (guardQLenMax w ℓ qep qInst n) w
            (simulateQ (restrictAnsAt (spec := S₀) bS₀) (prol.comp rc >>= fun o => evalC o rc))
            (guardChainB0 ℓ qep qInst n gh.B_exec) := fun rc hrc => by
        rw [E.hProlCoin_comp (j.val + 1) j.isLt N.skel.numCallers hCallerLe64 chainExtraTime (c_acc + c_map) rc]
        exact gh.hProlCoin_guardB rc hrc (fun o => evalC o rc) hcAccLe
          (chain_wEx_le E.hqInst hcAccLe j.isLt) fun o q_sub wEx_sub hSub =>
            ambPrimWords_mono le_rfl (hWExMono wEx_sub)
              (hAWStep gh.hLiftW_coin gh.hLiftW_topCoin hqMax o q_sub wEx_sub hSub rc)
      obtain ⟨g', hQPrim, hTgt, hEqG⟩ := hGd gh hEllFit hAbortFit hGuardB
      exact ⟨evalC, g', _, _, c_exec + (c_acc + c_map),
        guardTime_le_of_slack hSlackLe hT_le, hQ_le, guardDesc_le_of_slack hD_le, hQPrim, hTgt,
        fun rc hrc => by
          rw [← E.hProlCoin_comp (j.val + 1) j.isLt N.skel.numCallers hCallerLe64 chainExtraTime
            (c_acc + c_map) rc]
          exact hEqG rc hrc, hLeafSem⟩

/-- Top-level 1-stage PRG distinguisher closer (`ChainNodeHonest → CL.CoinCert`). -/
private theorem chainCloseCoin1
    (CL : ChainCloser E B.D_sess P_out)
    {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {In : Type} [BitCodec In] (dIn : (BitVec 256 × BitVec 256) → In) (j : Fin 8)
    {c_acc nIOCoeff quadCoeff instrAcc qF c_map capB capCoinI : ℕ}
    {R : OracleRAMTransducer} (toIn : Ctx → (BitVec 256 × BitVec 256) → In) (inMode : StageInMode)
    {A_sem : Y → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : ChainNodeHonest E B G_in ansG_in n_in qPredIn Unit 0 ansPredIn j.val qF c_acc nIOCoeff
      quadCoeff instrAcc A_sem)
    (hnInBuf : ChainBufLe ℓ qep q n n_in) (hnInSplit : ChainSplitLe ℓ qep q n 4 n_in)
    (hqFLe : qF ≤ q + 2) (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (hcAccLe : c_acc + c_map ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIOLe : nIOCoeff ≤ 9000) (hqdLe : quadCoeff ≤ 36)
    (hIn : ChainInSpec E j j.val (topSlot28 w (ChainSlotW w ℓ qep q n)) 512 toIn inMode)
    (hSpec : SessCoin1Spec ℓ Pt G_in ansG_in n_in In w n_red qF c_map
      (sessPhaseTimeStd ℓ q qF c_map n_red) R qPredIn ansPredIn bPrim)
    (hCapBLe : capB ≤ B.tierL_B) (hCapB : red1Bits R ≤ capB)
    (hCoinI : relocTransducer1BitsCoinTight R ≤ capCoinI + 1518)
    (hCloseD : 150000 + instrAcc + capCoinI + 500 * 60 + 500 * (525 + 2 * 65) + 30000 + 2 ^ 21 ≤
      B.D_sess) :
    CL.CoinCert
      (fun y rc =>
        runCoin P_args (gameOf G_in) (dIn rc) () w qF c_map R (A_sem y)
          (toIn (E.f_ctx y) rc)) := by
  obtain ⟨G_geom, _, _, hSlotIn, hFitIn, hQFFit, hQFSm, _⟩ := chainStep_buf_and_qF E hnInBuf hqFLe
  obtain ⟨hTBank1, hwTime1⟩ :=
    stage_timeBank_and_wTime (tBudget := sessPhaseTimeStd ℓ q qF c_map n_red) E hqFLe hcMapLe
      (by decide) le_rfl (by decide) le_rfl
  let dIn₀ := dIn (0, 0)
  obtain ⟨tInit, tStep, tFin, Q_init, Q_step, Q_fin, Inv, hr', S_c1, hStepPred,
      htI, htS, htF, hTBnd, hQP, hbI, hbS, hbF, hwEx⟩ :=
    sessCoin1Spec_to_coin1Spec (r_A := r_A)
      (initP0 := ChainInitP0 w ℓ qep q n r_A E.ctxOf E.initP0_core)
      E.CE_coin E.hLawPt dIn₀ j G_geom toIn inMode hSlotIn hFitIn hIn.hFits hIn.hSmall hIn.hSpec hIn.h4096
      (env_initP0_pres E) hQFFit hQFSm hTBank1 hwTime1 hSpec
  let R' := tighten1 R tInit tStep tFin
  let ws := coinWire ℓ Pt (gameOf G_in) dIn₀ ()
  have hProgB' : ramProgramBits R'.initP + ramProgramBits R'.handleP +
      ramProgramBits R'.finishP ≤ B.tierL_B := hCapB.trans hCapBLe
  have hUnits : stageUnitLen r_A j hr' R'.initP + stageUnitLen r_A j hr' R'.handleP +
      stageUnitLen r_A j hr' R'.finishP ≤ 5 * B.tierL_B + 4000 := by
    have uI := stageUnitLen_le_two_bits (r_A := r_A) j hr' R'.initP
    have uH := stageUnitLen_le_two_bits (r_A := r_A) j hr' R'.handleP
    have uF := stageUnitLen_le_two_bits (r_A := r_A) j hr' R'.finishP; omega
  refine chainCoinClose_core E B CL j N G_geom inMode hIn.hCodeLe 1100 3 _ (by decide) (by decide) hUnits
    hqFLe hcMapLe hcAccLe hwEx
    (fun o rc => ambCoinEval1 E.CE_coin.liftCoin R' w RAMMacros.none ws (N.coin.sub o).comp (toIn o rc) qF) _
    (fun prolTotB cBase => 8 + prolTotB +
      (1 + stageInStepBound w inMode + coinPhaseCost w (cBase + 2) R'.tInit Q_init +
        qF * (21 * n_in + coinPhaseCost w (cBase + 2) R'.tStep Q_step + 20) +
        coinPhaseCost w (cBase + 2) R'.tFin Q_fin + 35))
    (fun prolIB cBase => natFieldBits r_A + prolIB + N.skel.instrBitsBound +
      relocTransducer1BitsCoinTight R' + 500 * stageInCodeLen w inMode + 500 * (527 + 2 * cBase) + 500)
    (fun o q_sub hSub rc => isQueryBoundP_mono_nat
      (coin1_isQueryBoundP_restrictAnsAt E.hSem_coin.liftQB S_c1 o (N.coin.hQB o q_sub hSub ()) rc)
      (step_add_qb_mono hQP))
    (fun hLC hLTC hqMax o q_sub wEx_sub hSub rc => ambPrimWords_mono (step_add_qb_mono hQP) le_rfl
      (coin1_ambPrimWords_restrictAnsAt hLTC S_c1 hbI hbS hbF hqMax o (N.coin.hAW hLC o q_sub wEx_sub hSub ()) rc))
    (fun y hy rc => coin1_sim_eq_runCoin (P := P_args) E.hSem_coin S_c1 hStepPred htI htS htF hQP
      (E.f_ctx y) (N.coin.hEq y hy ()) rc)
    (fun prolTotB prolIB cBase hCBLe hProlTotB hProlIB =>
      ⟨by dsimp only [R', tighten1]; unfold sessGuardTimeSlack
          exact chainCloseCoin1_time_le (j := j) G_geom.hw_hi E.hℓ E.hqInst E.hnRed hCBLe hqFLe
            hIn.hStepLe hbI hbS hbF hQP hwEx hTBnd hnInSplit hcAccLe hnIOLe hqdLe hProlTotB,
       by have hIB := N.hInstrBits; have hIC := hIn.hCodeLe
          have hCoinI' : relocTransducer1BitsCoinTight R' ≤ capCoinI + 1518 := hCoinI
          unfold sessionDescH sessGuardDescSlack; omega⟩)
    (fun hCallerLe64 hProlCB hFitQPrim hCallersFit hProgLenSmall hSubTime hQBPrim =>
      ⟨closeCoin1Tight E.CE_coin j G_geom E.hNES₀ _ N.skel N.coin.sub hProlCB N.coin.hMatch
        N.coin.hAIn hSubTime R' hr' ws toIn inMode qF Q_init Q_step Q_fin S_c1
        (c_exec + (c_acc + c_map)) hFitQPrim hCallersFit (by clear hwTime1; omega) hQBPrim,
       fun gh hEllFit hAbortFit hGuardB =>
        guardCloseCoin1Tight gh.kindCoin gh.hSpecCoin gh.hPtEq gh.hkPt E.CE_coin j G_geom
          E.hNES₀ gh.hNE_head _ N.skel N.coin.sub hProlCB N.coin.hMatch N.coin.hAIn hSubTime
          R' hr' ws toIn inMode qF Q_init Q_step Q_fin S_c1 (c_exec + (c_acc + c_map))
          hFitQPrim hCallersFit gh.hrA hEllFit (by simpa only [Nat.add_assoc] using hProgLenSmall)
          hAbortFit hQBPrim hGuardB⟩)

/-- Top-level 2-stage PRG distinguisher closer (`ChainNode → CL.CoinCert`). -/
private theorem chainCloseCoin2
    (CL : ChainCloser E B.D_sess P_out)
    {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {In : Type} [BitCodec In] (dIn : (BitVec 256 × BitVec 256) → In) (j : Fin 8)
    {c_acc nIOCoeff quadCoeff instrAcc qF c_map capB capCoinI : ℕ}
    {R : TwoStageRAMTransducer} (toIn : Ctx → (BitVec 256 × BitVec 256) → In) (inMode : StageInMode)
    {A_sem : Y → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : ChainNode E B G_in ansG_in n_in qPredIn Unit 0 j.val qF c_acc nIOCoeff quadCoeff instrAcc A_sem)
    (hnInBuf : ChainBufLe ℓ qep q n n_in) (hnInSplit : ChainSplitLe ℓ qep q n 4 n_in)
    (hAnsInLe : ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → ansG_in gq ≤ nAns_in)
    (hnAnsInSplit : nAns_in ≤ 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2) (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (hcAccLe : c_acc + c_map ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIOLe : nIOCoeff ≤ 9000) (hqdLe : quadCoeff ≤ 60)
    (hIn : ChainInSpec E j j.val (topSlot28 w (ChainSlotW w ℓ qep q n)) 512 toIn inMode)
    (hSpec : SessCoin2Spec ℓ Pt G_in ansG_in n_in In w n_red qF c_map
      (sessPhaseTimePrg2 ℓ q qF c_map n_red) R qPredIn bPrim)
    (hCapBLe : capB ≤ B.tierL_B) (hRedCap : Red2CoinCap capB capCoinI R)
    (hInstrLe : instrAcc ≤ B.fsDepth4Max + B.tierXS_I) (hCapC : capCoinI ≤ B.coin2_S_I) :
    CL.CoinCert
      (fun y rc =>
        runCoin2 P_args (gameOf G_in) (dIn rc) () w qF c_map R (A_sem y)
          (toIn (E.f_ctx y) rc)) := by
  obtain ⟨G_geom, _, _, hSlotIn, hFitIn, hQFFit, hQFSm, hBuf⟩ := chainStep_buf_and_qF E hnInBuf hqFLe
  obtain ⟨hSlotAnsIn, hFitAnsIn1⟩ := chainStep_bufAnsIn hBuf hnAnsInSplit
  obtain ⟨hTBank, hwTime⟩ :=
    stage_timeBank_and_wTime (tBudget := sessPhaseTimePrg2 ℓ q qF c_map n_red) E hqFLe hcMapLe
      le_rfl (by decide) le_rfl le_rfl
  let dIn₀ := dIn (0, 0)
  obtain ⟨tInit, tPre, tRes, tPost, tCD, tFin,
      Q_init, Q_pre, Q_res, Q_post, Q_cd, Q_fin, InvPre, InvPost, InvFin,
      hr', S_c2, htI, htPr, htR, htPo, htC, htF, hTBnd, hQP,
      hbI, hbPr, hbR, hbPo, hbC, hbF, hwEx⟩ :=
    sessCoin2Spec_to_coin2Spec (r_A := r_A)
      (initP0 := ChainInitP0 w ℓ qep q n r_A E.ctxOf E.initP0_core)
      E.CE_coin E.hLawPt dIn₀ j G_geom toIn inMode hSlotIn hFitIn hAnsInLe hSlotAnsIn hFitAnsIn1
      hIn.hFits hIn.hSmall hIn.hSpec hIn.h4096 (env_initP0_pres E) hQFFit hQFSm hTBank hwTime hSpec
  let R' := tighten2 R tInit tPre tRes tPost tCD tFin
  let ws := coinWire2 ℓ Pt (gameOf G_in) dIn₀ ()
  have hProgB' : ramProgramBits R'.initP + ramProgramBits R'.handlePreP +
      ramProgramBits R'.resumeP + ramProgramBits R'.handlePostP +
      ramProgramBits R'.chDoneP + ramProgramBits R'.finishP ≤ B.tierL_B := hRedCap.1.trans hCapBLe
  have hUnits : stageUnitLen r_A j hr' R'.initP + stageUnitLen r_A j hr' R'.handlePreP +
      stageUnitLen r_A j hr' R'.resumeP + stageUnitLen r_A j hr' R'.handlePostP +
      stageUnitLen r_A j hr' R'.chDoneP + stageUnitLen r_A j hr' R'.finishP ≤ 5 * B.tierL_B + 4000 := by
    have u1 := stageUnitLen_le_two_bits (r_A := r_A) j hr' R'.initP
    have u2 := stageUnitLen_le_two_bits (r_A := r_A) j hr' R'.handlePreP
    have u3 := stageUnitLen_le_two_bits (r_A := r_A) j hr' R'.resumeP
    have u4 := stageUnitLen_le_two_bits (r_A := r_A) j hr' R'.handlePostP
    have u5 := stageUnitLen_le_two_bits (r_A := r_A) j hr' R'.chDoneP
    have u6 := stageUnitLen_le_two_bits (r_A := r_A) j hr' R'.finishP; omega
  refine chainCoinClose_core E B CL j N G_geom inMode hIn.hCodeLe 1200 6 _ le_rfl le_rfl hUnits
    hqFLe hcMapLe hcAccLe hwEx
    (fun o rc => ambCoinEval2 E.CE_coin.liftCoin R' w RAMMacros.none ws (N.coin.sub o).comp (toIn o rc) qF qF) _
    (fun prolTotB cBase => 8 + prolTotB +
      (3 + stageInStepBound w inMode + coinPhaseCost w (cBase + 5) R'.tInit Q_init +
        qF * (21 * n_in + coinPhaseCost w (cBase + 5) R'.tPre Q_pre + 11 * nAns_in + 45) +
        (10 + coinPhaseCost w (cBase + 5) R'.tRes Q_res) +
        qF * (21 * n_in + coinPhaseCost w (cBase + 5) R'.tPost Q_post + 20) +
        25 + coinPhaseCost w (cBase + 5) R'.tCD Q_cd + coinPhaseCost w (cBase + 5) R'.tFin Q_fin + 20))
    (fun prolIB cBase => natFieldBits r_A + prolIB + N.skel.instrBitsBound +
      (ramProgramBits R'.initP + ramProgramBits R'.handlePreP + ramProgramBits R'.resumeP +
        ramProgramBits R'.handlePostP + ramProgramBits R'.chDoneP + ramProgramBits R'.finishP) +
      10000 * (R'.initP.length + R'.handlePreP.length + R'.resumeP.length +
        R'.handlePostP.length + R'.chDoneP.length + R'.finishP.length) +
      500 * stageInCodeLen w inMode + 500 * (615 + 2 * cBase) + 60000)
    (fun o q_sub hSub rc => isQueryBoundP_mono_nat
      (coin2_isQueryBoundP_restrictAnsAt E.hSem_coin.liftQB S_c2 o (N.coin.hQB o q_sub hSub ()) rc)
      (step_add_qb_mono hQP))
    (fun hLC hLTC hqMax o q_sub wEx_sub hSub rc => ambPrimWords_mono (step_add_qb_mono hQP) le_rfl
      (coin2_ambPrimWords_restrictAnsAt hLTC S_c2 hbI hbPr hbR hbPo hbC hbF hqMax o
        (N.coin.hAW hLC o q_sub wEx_sub hSub ()) rc))
    (fun y hy rc => coin2_sim_eq_runCoin2 (P := P_args) E.hSem_coin S_c2 htI htPr htR htPo htC htF hQP
      (E.f_ctx y) (N.coin.hEq y hy ()) rc)
    (fun prolTotB prolIB cBase hCBLe hProlTotB hProlIB =>
      ⟨by dsimp only [R', tighten2]; unfold sessGuardTimeSlack
          exact chainCloseCoin2_time_le (j := j) G_geom.hw_hi E.hℓ E.hqInst E.hnRed hCBLe hqFLe
            hIn.hStepLe hbI hbPr hbR hbPo hbC hbF hQP hwEx hTBnd hnInSplit hnAnsInSplit
            hcAccLe hnIOLe hqdLe hProlTotB,
       by have hIB := N.hInstrBits; have hIC := hIn.hCodeLe
          have hCoinI' := hRedCap.2; dsimp only [red2Bits, red2Len] at hCoinI'
          have hNum := B.closeCoin2_l2_le hInstrLe hCapC
          dsimp only [R', tighten2]; unfold sessionDescH sessGuardDescSlack; omega⟩)
    (fun hCallerLe64 hProlCB hFitQPrim hCallersFit hProgLenSmall hSubTime hQBPrim =>
      ⟨closeCoin2 E.CE_coin j G_geom E.hNES₀ _ N.skel N.coin.sub hProlCB N.coin.hMatch
        N.coin.hAIn hSubTime R' hr' ws toIn inMode qF qF Q_init Q_pre Q_res Q_post Q_cd Q_fin
        S_c2 (c_exec + (c_acc + c_map)) hFitQPrim hCallersFit (by clear hwTime; omega) hQBPrim,
       fun gh hEllFit hAbortFit hGuardB =>
        guardCloseCoin2 gh.kindCoin gh.hSpecCoin gh.hPtEq gh.hkPt E.CE_coin j G_geom
          E.hNES₀ gh.hNE_head _ N.skel N.coin.sub hProlCB N.coin.hMatch N.coin.hAIn hSubTime
          R' hr' ws toIn inMode qF qF Q_init Q_pre Q_res Q_post Q_cd Q_fin S_c2
          (c_exec + (c_acc + c_map)) hFitQPrim hCallersFit gh.hrA hEllFit
          (by simpa only [Nat.add_assoc] using hProgLenSmall) hAbortFit hQBPrim hGuardB⟩)

private theorem sessMixMapsPurePreds_of_closer
    (CL : ChainCloser E B.D_sess P_out)
    {R : SessionRAMReds}
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w n_red qep q P_args.impl R nAns_sess bPrim)
    (hEntry : SessEntryPhaseSpecsAt ℓ Pt w n_red qep q P_args.impl R E.ansSess bPrim)
    (hCaps : SessRedsRelocCapsAt P B qep q (withZeroHop2Prg R))
    (hHop2Cap : ∀ j < spkSwapHybridCount,
      red1Bits (R.spk.hop2PrgRedK j) ≤ B.tierM2_B ∧
      relocTransducer1BitsCoinTight (R.spk.hop2PrgRedK j) ≤ B.coin1_M2_I + 1518)
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    SessMixMapsPurePreds oa_ext idA_ext idB_ext qep q s_ext P_out
      (fun y => dynSessionMapsAt P_args w q qep (idA_ext y) (idB_ext y) R)
      A_ext := by
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  let D : SessMixDriver Ctx Y P_args w n qep q qInst n_red nAns_sess
      (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))
      oa_ext idA_ext idB_ext s_ext A_ext P_out bPrim B :=
    { hLawPt := E.hLawPt, hPtLe := E.hPtLe, hWin := E.hWin, hℓ := E.hℓ
      hqInst := E.hqInst, hnRed := E.hnRed, G_geom := G_geom
      hSlot768 := (hBuf 768 (le_bufBound_of_le_768 le_rfl)).1
      ctxOf := E.ctxOf, f_ctx := E.f_ctx, hCtxEq := E.hCtxEq
      Node := fun G _ _ _ ansG n_G qPred aIn _ outInLen d q_game c_acc nIOCoeff quadCoeff instrAcc A_sem =>
        Nonempty (ChainNode E B G ansG n_G qPred aIn outInLen d q_game c_acc nIOCoeff quadCoeff instrAcc A_sem)
      NodeHonest := fun G _ _ _ ansG n_G qPred aIn _ outInLen ansPred d q_game c_acc nIOCoeff quadCoeff instrAcc A_sem =>
        Nonempty (ChainNodeHonest E B G ansG n_G qPred aIn outInLen ansPred d q_game c_acc nIOCoeff quadCoeff instrAcc A_sem)
      toHonest := fun ansPred ⟨N⟩ => ⟨N.toHonest ansPred⟩
      mono := fun ⟨N⟩ hn hqd hI => ⟨N.mono le_rfl hn hqd hI⟩
      ansSess := E.ansSess
      base := ⟨chainBase E B⟩
      refuse := fun ⟨N₀⟩ => chainRefuse E B N₀
      step1 := fun hLawOut hNEOut dIn dA j k_io quad_in m_in m_out m_ans toIn inMode paMode
          ⟨N⟩ hnInB hnInS hAnsOut hTotOut hnOutS hnAnsOutS hqF hkIO hqIn hcMap htB
          hFits hSmall hCode hStep hInSpec hIn4096 hPa hSpec hCapBL hRedCap =>
        chainStep1 E B hLawOut hNEOut dIn dA j k_io quad_in m_in m_out m_ans toIn inMode paMode
          N hnInB hnInS hAnsOut hTotOut hnOutS hnAnsOutS hqF hkIO hqIn hcMap htB
          ⟨hFits, hSmall, hCode, hStep, fun o x c hInit hx => hInSpec o x c.data.mem hInit.1.2 hx, hIn4096⟩
          hPa hSpec hCapBL hRedCap
      step2 := fun hLawOut hNEOut dIn j toIn inMode
          ⟨N⟩ hnInB hnInS hAnsIn hnAnsInS hAnsOut hTotOut hnOutS hnAnsOutS hqF hcMap
          hFits hSmall hCode hStep hInSpec hIn4096 hSpec hCapBL hRedCap =>
        chainStep2 E B hLawOut hNEOut dIn j toIn inMode
          N hnInB hnInS hAnsIn hnAnsInS hAnsOut hTotOut hnOutS hnAnsOutS hqF hcMap
          ⟨hFits, hSmall, hCode, hStep, fun o x c hInit hx => hInSpec o x c.data.mem hInit.1.2 hx, hIn4096⟩
          hSpec hCapBL hRedCap
      OracleCert := fun W _ _ bW qMax D => CL.OracleCert W bW qMax D
      oracleCert_congr := fun hCert hEq => CL.oracleCert_congr hCert hEq
      closeAdv := fun ⟨N⟩ hLawW hNEW hSig hAnsW hTotW hWCase hqMax hcAcc hnIO hqd hI =>
        chainCloseAdv E B CL _ _ N hLawW hNEW hSig hAnsW hTotW hWCase hqMax hcAcc hnIO hqd hI
      close_cka := CL.leafClosers.close_cka, close_prng := CL.leafClosers.close_prng
      close_saltPrf := CL.leafClosers.close_saltPrf
      close_multiWireOtcca := fun _ D_sem hCert hEq =>
        CL.leafClosers.close_multiWireOtcca D_sem (CL.oracleCert_congr_eqOnAnsAt hCert hEq)
      hPrepBounds := prependIdsSlotParams_boundsOK E.hWin E.hℓ E.hqInst E.hW E.hnRed
      hPrepSpec := fun hqF =>
        prependIdsSlot_sessAdv1Spec (Pt := Pt) (c_map := 0) E.hLawPt E.hWin E.hℓ E.hqInst E.hW
          E.hnRed hqF P_args.impl E.hNEPrim
      hPrepRun := fun {_ _ _ _ A_slot} ⟨N6⟩ y hy => by
        have hEqSlot := N6.coin.hEq y hy ()
        have hQBSlot :
            IsQueryBoundP
              (simulateQ (restrictAnsAt (spec := SlotG Pt ℓ) (sessSlotAnsCap ℓ)) (A_slot y ()))
              (fun q' => q'.isRight = true) (fsQ q) := by
          rw [← hEqSlot]; exact N6.coin.hQGame y hy ()
        have hShortSlot :=
          allGameQueriesShortOn_of_sub_eq E.hSem_coin.ambSem.ambShort
            ((N6.coin.sub (E.f_ctx y)).hShort ()) hEqSlot
        exact runAdv_prependIdsSlot_eqOnAnsAt E.hLawPt E.hWin E.hℓ E.hqInst E.hW E.hnRed P_args
          (defaultIdKey, defaultIdKey) (E.ctxOf (E.f_ctx y)).1 (E.ctxOf (E.f_ctx y)).2.1
          (A_slot y ()) hQBSlot hShortSlot
      close_extractPrf := CL.leafClosers.close_extractPrf
      CoinCert := CL.CoinCert, coinCert_congr := fun hCert hEq => CL.coinCert_congr hCert hEq
      Coin1Cap := fun capB capCoinI R =>
        red1Bits R ≤ capB ∧ relocTransducer1BitsCoinTight R ≤ capCoinI + 1518
      Coin1CloseD := fun instrAcc capCoinI =>
        150000 + instrAcc + capCoinI + 500 * 60 + 500 * (525 + 2 * 65) + 30000 + 2 ^ 21 ≤ B.D_sess
      hCoin1Cap_of_red1 := fun h => ⟨h.1, relocTransducer1BitsCoinTight_le_coinCap h⟩
      hCloseD_M1 := B.closeCoin1_l2_le_M1 le_rfl le_rfl
      hCloseD_M2 := B.closeCoin1_l2_le_M2 rfl le_rfl
      closeCoin1 := fun dIn j toIn inMode ⟨N⟩ hnInB hnInS hqF hcMap hcAcc hnIO hqd
          hFits hSmall hCode hStep hInSpec hIn4096 hSpec hCapBL hCap hCloseD =>
        chainCloseCoin1 E B CL dIn j toIn inMode N hnInB hnInS hqF hcMap hcAcc hnIO hqd
          ⟨hFits, hSmall, hCode, hStep, fun o rc c hInit hrc => hInSpec o rc c.data.mem hInit.1.2 hrc, hIn4096⟩
          hSpec hCapBL hCap.1 hCap.2 hCloseD
      closeCoin2 := fun dIn j toIn inMode ⟨N⟩ hnInB hnInS hAnsIn hnAnsInS hqF hcMap hcAcc hnIO hqd
          hFits hSmall hCode hStep hInSpec hIn4096 hSpec hCapBL hRedCap hInstr hCapC =>
        chainCloseCoin2 E B CL dIn j toIn inMode N hnInB hnInS hAnsIn hnAnsInS hqF hcMap hcAcc hnIO hqd
          ⟨hFits, hSmall, hCode, hStep, fun o rc c hInit hrc => hInSpec o rc c.data.mem hInit.1.2 hrc, hIn4096⟩
          hSpec hCapBL hRedCap hInstr hCapC
      close_chainPrg := CL.leafClosers.close_chainPrg
      close_rootPrg := CL.leafClosers.close_rootPrg
      close_expandPrg := CL.leafClosers.close_expandPrg }
  exact sessMixMapsPurePreds_gen_at D hSpecs
    hEntry.simFig8 hEntry.simDeliverForge hEntry.epoch0Red hEntry.uniformStartRed
    hEntry.spkLeakRed hEntry.hop2PrgRedK hEntry.hop2PrfRedK hCaps hHop2Cap hPrep

end WithBudget

end ChainCombinators

private theorem sessRedsRelocCapsAt_splitHop2 {P : StageRelocPolicy} {B : SessRelocBudget P}
    {qep q : ℕ} {R : SessionRAMReds} (hCaps : SessRedsRelocCapsAt P B qep q R) :
    SessRedsRelocCapsAt P B qep q (withZeroHop2Prg R) ∧
    (∀ j < spkSwapHybridCount,
      red1Bits (R.spk.hop2PrgRedK j) ≤ B.tierM2_B ∧
      relocTransducer1BitsCoinTight (R.spk.hop2PrgRedK j) ≤ B.coin1_M2_I + 1518) := by
  have hGe12 : ∀ (R₀ : OracleRAMTransducer), 12 ≤ red1Bits R₀ := fun R₀ => by
    unfold red1Bits ramProgramBits natFieldBits; omega
  have h0 := hCaps.hop2PrgRedK 0 (by decide)
  have h12B : 12 ≤ B.tierM2_B := le_trans (hGe12 _) h0.1
  have h12I : 12 ≤ B.coin1_M2_I := le_trans (hGe12 _) (le_trans (Nat.le_add_right _ _) h0.2)
  have hDummy := dummyEmptyRed1_coinCap h12B h12I
  refine ⟨{ hCaps with hop2PrgRedK := fun _ _ => hDummy },
    fun j hj => ⟨(hCaps.hop2PrgRedK j hj).1,
      relocTransducer1BitsCoinTight_le_coinCap (hCaps.hop2PrgRedK j hj)⟩⟩

/-- **Master `8`-Hop Session Chain Theorem (`sessMixMapsPurePreds_of_phaseSpecs`, `#61` & `#67`):**
given any `SessionChainEnv` (`sessionChainEnv_l2*` for `#61`, or SC5's dynamic Stage-1/Stage-2
`HaltedPrefixPrologueSub` environment for `#67`) and any `SessionRedsPhaseSpecs` bundle `R`, links
every `1`- to `8`-hop reduction path of `SessMixMapsPurePreds` into native `OracleWordRAM` programs
inside `(sessionTimeH, sessionDescH sessionAdviceBudget, c_base + sessionPrimCap)` with **zero**
`capQ` wrappers on target programs. -/
theorem sessMixMapsPurePreds_of_phaseSpecs
    (E : SessionChainEnv (Ctx := Ctx) S₀ bS₀ P_args ambImpl w n qep q qInst T_base D_base c_exec
      c_base n_red nAns_sess r_A oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim)
    {R : SessionRAMReds}
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w n_red qep q P_args.impl R nAns_sess bPrim)
    (hAnsEq : E.ansSess = fun _ => nAns_sess := by rfl) :
    SessMixMapsPurePreds oa_ext idA_ext idB_ext qep q s_ext P_leaf
      (fun y => dynSessionMapsAt P_args w q qep (idA_ext y) (idB_ext y) R)
      A_ext :=
  let hSp := sessRedsRelocCapsAt_splitHop2 (SessRedsRelocCapsAt.ofPhaseSpecs hSpecs)
  sessMixMapsPurePreds_of_closer E (SessRelocBudget.ofSessChainBudget .legacy60)
    (.unguarded (.ofEnv E)) hSpecs (hAnsEq.symm ▸ SessEntryPhaseSpecsAt.ofUniform hSpecs) hSp.1 hSp.2

end ChainEngineCore

end InductiveChainEngine


/-! ## §4. L2 Specialization, `#61` `dynSessionChain_of_phaseSpecs`, & Full `8`-Hop Witnesses -/

section L2AndHeadlineBridges

/-- Single-session (`oa = pure ()`) collapse from `SessMixMapsPurePreds` to `SessMapsPurePreds`. -/
local macro "fsPure " e:term : term => `(⟨fun k hk => by
  simpa only [prefixPrgAvg_pure, prefixPrfAvg_pure] using ($e).1 k hk,
  fun la => by simpa only [prefixAdvAvg_pure] using ($e).2 la⟩)

theorem sessMapsPurePreds_of_mix_pure {Pt : Type} {ℓ qep q : ℕ} {idA idB : IdentityKey}
    {s : BitVec 256} {P : SessLeafPreds Pt ℓ} {M : SessionMaps Pt ℓ} {A : SessAdv ℓ}
    (hMix : SessMixMapsPurePreds (pure ()) (fun _ => idA) (fun _ => idB) qep q (fun _ => s)
      P (fun _ => M) (fun _ => A)) :
    SessMapsPurePreds idA idB qep q s P M A where
  fig8Auth tL htL :=
    ⟨by simpa only [prefixAdvAvg_pure] using (hMix.fig8Auth tL htL).1,
     fun t ht => ⟨by simpa only [prefixAdvAvg_pure] using ((hMix.fig8Auth tL htL).2 t ht).1,
       fun j hj => fsPure (((hMix.fig8Auth tL htL).2 t ht).2 j hj)⟩⟩
  fig8Priv i hi :=
    ⟨fun tL htL => by simpa only [prefixAdvAvg_pure] using (hMix.fig8Priv i hi).1 tL htL,
     fsPure (hMix.fig8Priv i hi).2.1, fsPure (hMix.fig8Priv i hi).2.2⟩
  hiddenSalt2 t ht :=
    ⟨by simpa only [prefixAdvAvg_pure] using (hMix.hiddenSalt2 t ht).1,
     by simpa only [prefixAdvAvg_pure] using (hMix.hiddenSalt2 t ht).2.1,
     fun j hj => fsPure ((hMix.hiddenSalt2 t ht).2.2 j hj)⟩
  hiddenSalt3 t ht :=
    ⟨by simpa only [prefixAdvAvg_pure] using (hMix.hiddenSalt3 t ht).1,
     by simpa only [prefixAdvAvg_pure] using (hMix.hiddenSalt3 t ht).2.1,
     fun j hj => fsPure ((hMix.hiddenSalt3 t ht).2.2 j hj)⟩
  hiddenSaltU tL htL par hpar :=
    ⟨by simpa only [prefixAdvAvg_pure] using (hMix.hiddenSaltU tL htL par hpar).1,
     fun t ht => ⟨by simpa only [prefixAdvAvg_pure] using ((hMix.hiddenSaltU tL htL par hpar).2 t ht).1,
       fun j hj => fsPure (((hMix.hiddenSaltU tL htL par hpar).2 t ht).2 j hj)⟩⟩
  epoch0 := by simpa only [prefixPrgAvg_pure] using hMix.epoch0
  uniformStart := by simpa only [prefixPrgAvg_pure] using hMix.uniformStart
  spkLeak := by simpa only [prefixPrfAvg_pure] using hMix.spkLeak
  spkLeakU := by simpa only [prefixPrfAvg_pure] using hMix.spkLeakU
  hop2Prg j hj := by simpa only [prefixPrgAvg_pure] using hMix.hop2Prg j hj
  hop2Prf j hj := by simpa only [prefixPrfAvg_pure] using hMix.hop2Prf j hj

/-- Reducible shorthand for the universal Session primitive-group quantifier shared by
`dynSessionChain_of_phaseSpecs` and `BankedSessionChainTight`. -/
abbrev SessGroupCtx (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (K_out : (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
      (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
      (δ_dh : ℝ≥0∞) → SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh → Prop) : Prop :=
  LawfulBitCodec Pt →
  (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  ∀ (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (δ_dh : ℝ≥0∞) (hOK : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh),
    K_out C K Dh encPt encT decT δ_dh hOK

/-- Reducible shorthand for the single-session L2 `SessMapsPurePreds` conclusion. -/
abbrev SessL2MapsOut (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (sP : SessPrimBundle ℓ Pt) (idA idB : IdentityKey) (s : BitVec 256)
    (w n qep q T_A D_A D_sess : ℕ) (R : SessionRAMReds) (A : SessAdvA ℓ) : Prop :=
  let P_args : SessPrimArgs ℓ Pt := ⟨sP.C, sP.K, sP.Dh, sP.encPt, sP.encT, sP.decT, sP.lam⟩
  let T_H := sessionTimeH ℓ qep q T_A n
  let D_H := sessionDescH D_sess D_A
  SessMapsPurePreds idA idB qep q s
    (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q (sessionPrimCap ℓ qep q))
    (dynSessionMapsAt P_args w q qep idA idB R) A

section L2MapsBridges

variable {ℓ : ℕ} {Pt : Type}
  [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

/-- **Single-session L2 `8`-hop chain theorem at `sessPrimAnsBudget ℓ`
(`sessMapsPurePreds_of_phaseSpecs_at_budget`):**
closes `SessMapsPurePreds` with **zero** `PrimCapGuard` when `SessionRedsPhaseSpecs` is instantiated
at `sessPrimAnsBudget ℓ`. -/
theorem sessMapsPurePreds_of_phaseSpecs_at_budget
    (hLawPt : LawfulBitCodec Pt) (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (sP : SessPrimBundle ℓ Pt) (idA idB : IdentityKey) (s : BitVec 256)
    {w n qep q T_A D_A : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hnMin : sessionWireMin ≤ n)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) (sessionIOBound ℓ qep n))
    (hFitsDA : Fits w D_A) {A : SessAdvA ℓ} (hAq : MakesAtMostQueries A q)
    (hARAM : GameAdvRAMWithinAt (SessGA ℓ) (4 * 2 ^ (w - 4)) w n
      (fun _ => sessionGameAnsBound ℓ qep n) T_A q D_A A)
    {R : SessionRAMReds}
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w n qep q
      (SessPrimArgs.mk sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam).impl R
      (sessionGameAnsBound ℓ qep n) (sessPrimAnsBudget ℓ)) :
    SessL2MapsOut ℓ Pt sP idA idB s w n qep q T_A D_A (2 ^ 60) R A := by
  obtain ⟨⟨Sp_A, r_A, p_A, dOut, hBitsA, hRunA⟩, hFitQ⟩ := hARAM
  obtain ⟨hHaltsA, hCanonA, hEqA⟩ := hRunA () (by simp [encode_unit_length])
  let E := sessionChainEnv_l2 hLawPt hPtLe sP idA idB s hWin hℓ hq32 hnMin hW hFitsDA
    p_A dOut A hAq hFitQ hBitsA hHaltsA hCanonA hEqA
  exact sessMapsPurePreds_of_mix_pure (sessMixMapsPurePreds_of_phaseSpecs E hSpecs)

section RelocL2Maps

variable {P : StageRelocPolicy} (B : SessRelocBudget P)
  (hLawPt : LawfulBitCodec Pt) (_hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
  (sP : SessPrimBundle ℓ Pt) (idA idB : IdentityKey) (s : BitVec 256)
  {w n qep q T_A D_A : ℕ}

include hLawPt _hPtLe

section AnsBudgetReloc

variable (ansSess : (SessG ℓ).Domain → ℕ) (hAnsSessPos : ∀ gq, 1 ≤ ansSess gq)
  (hAnsSessLe : ∀ gq, ansSess gq ≤ sessionGameAnsBound ℓ qep n)
  (hGuard : PrimCapGuard ℓ Pt sP w) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (_hnMin : sessionWireMin ≤ n)
  (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) (sessionIOBound ℓ qep n))
  (hFitsDA : Fits w D_A) {A : SessAdvA ℓ} (hAq : MakesAtMostQueries A q)
  (hARAM : GameAdvRAMWithinAt (SessGA ℓ) (4 * 2 ^ (w - 4)) w n ansSess T_A q D_A A)
  {R : SessionRAMReds}
  (hSpecs : SessionRedsPhaseSpecs ℓ Pt w n qep q
    (SessPrimArgs.mk sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam).impl R)
  (hEntry : SessEntryPhaseSpecsAt ℓ Pt w n qep q
    (SessPrimArgs.mk sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam).impl R ansSess)

include ansSess hAnsSessPos hAnsSessLe hGuard hWin hℓ hq32 _hnMin hW hFitsDA hAq hARAM hSpecs hEntry

/-- **Per-Query Answer-Budget Policy-Parametric Single-Session L2 `8`-Hop Chain Theorem with Tight
Site-Aware `hop2PrgRedK` (`sessMapsPurePreds_of_phaseSpecs_reloc_hop2Tight_ansBudget`).** -/
theorem sessMapsPurePreds_of_phaseSpecs_reloc_hop2Tight_ansBudget
    (hCaps : SessRedsRelocCapsAt P B qep q (withZeroHop2Prg R))
    (hHop2Cap : ∀ j < spkSwapHybridCount,
      red1Bits (R.spk.hop2PrgRedK j) ≤ B.tierM2_B ∧
      relocTransducer1BitsCoinTight (R.spk.hop2PrgRedK j) ≤ B.coin1_M2_I + 1518)
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    SessL2MapsOut ℓ Pt sP idA idB s w n qep q T_A D_A B.D_sess R A := by
  let _ := _hPtLe; let _ := _hnMin
  obtain ⟨kPt, hkPt, hPtEq⟩ := hGuard.hPtFixed
  obtain ⟨⟨Sp_A, r_A, p_A, dOut, hBitsA, hRunA⟩, hFitQ⟩ := hARAM
  obtain ⟨hHaltsA, hCanonA, hEqA⟩ := hRunA () (by simp [encode_unit_length])
  have hDA192 : D_A < 2 ^ 192 :=
    lt_of_lt_of_le hFitsDA (Nat.pow_le_pow_right (by decide) hWin.2)
  have hHaltsA0 : RAMPhaseHaltsStepAt (SessG ℓ) w p_A T_A q Sp_A ansSess
      (fun touched => ∀ a ∈ touched, a < 4 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty r_A) (BitCodec.encode ()) := hHaltsA
  have hCanonA0 : RAMPhaseCanonQueriesWhere (SessG ℓ) w
      (fun rawLen bs => rawLen ≤ n ∧ ∃ gq : (SessG ℓ).Domain, bs = BitCodec.encode gq)
      p_A T_A ansSess (RAMSnapshot.empty r_A) (BitCodec.encode ()) := hCanonA
  obtain ⟨hrA', hBitsA', hHaltsA', hCanonA', hEvalEqA'⟩ :=
    compressAdvProg_spec p_A dOut () hDA192 hBitsA hHaltsA0 hCanonA0
  have hEqA' : eqOnAnsAt (spec := SessG ℓ) ansSess
      (evalOracleRAM w RAMMacros.none (compressRAMProgram p_A) dOut T_A ()) A := by
    rwa [hEvalEqA']
  obtain ⟨E, ⟨gh, lc, hAnsE⟩⟩ := sessionChainEnv_l2_allCapBudget B.D_sess hLawPt hkPt hPtEq sP idA idB s hrA'
    ⟨hWin, hℓ, hq32, hW, hFitsDA, hAnsSessPos, hAnsSessLe, hAq, hFitQ, hBitsA', hHaltsA', hCanonA', hEqA'⟩
  exact sessMapsPurePreds_of_mix_pure
    (sessMixMapsPurePreds_of_closer E B (.guarded gh lc)
      (sessionRedsPhaseSpecs_to_allCapBudget hSpecs)
      (hAnsE.symm ▸ hEntry.to_allCapBudget) hCaps hHop2Cap hPrep)

/-- **Per-Query Answer-Budget Policy-Parametric Single-Session L2 `8`-Hop Chain Theorem
(`sessMapsPurePreds_of_phaseSpecs_reloc_ansBudget`):**
links every `1`- to `8`-hop reduction path of `SessMapsPurePreds` for any per-query `ansSess`
satisfying `∀ gq, 1 ≤ ansSess gq` and `∀ gq, ansSess gq ≤ sessionGameAnsBound ℓ qep n`. -/
theorem sessMapsPurePreds_of_phaseSpecs_reloc_ansBudget
    (hCaps : SessRedsRelocCapsAt P B qep q R)
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    SessL2MapsOut ℓ Pt sP idA idB s w n qep q T_A D_A B.D_sess R A :=
  let hSp := sessRedsRelocCapsAt_splitHop2 hCaps
  sessMapsPurePreds_of_phaseSpecs_reloc_hop2Tight_ansBudget B hLawPt _hPtLe sP idA idB s
    ansSess hAnsSessPos hAnsSessLe hGuard hWin hℓ hq32 _hnMin hW hFitsDA hAq hARAM hSpecs hEntry
    hSp.1 hSp.2 hPrep

end AnsBudgetReloc

section UniformReloc

variable (hGuard : PrimCapGuard ℓ Pt sP w) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (_hnMin : sessionWireMin ≤ n)
  (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) (sessionIOBound ℓ qep n))
  (hFitsDA : Fits w D_A) {A : SessAdvA ℓ} (hAq : MakesAtMostQueries A q)
  (hARAM : GameAdvRAMWithinAt (SessGA ℓ) (4 * 2 ^ (w - 4)) w n
    (fun _ => sessionGameAnsBound ℓ qep n) T_A q D_A A)
  {R : SessionRAMReds}
  (hSpecs : SessionRedsPhaseSpecs ℓ Pt w n qep q
    (SessPrimArgs.mk sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam).impl R)

include hGuard hWin hℓ hq32 _hnMin hW hFitsDA hAq hARAM hSpecs

/-- **Policy-Parametric Single-Session L2 `8`-Hop Chain Theorem
(`sessMapsPurePreds_of_phaseSpecs_reloc`):**
links every `1`- to `8`-hop reduction path of `SessMapsPurePreds` into native `OracleWordRAM`
programs inside `(sessionTimeH, sessionDescH B.D_sess D_A, sessionPrimCap)` for **any**
`StageRelocPolicy` `P`, `SessRelocBudget P` `B`, and `SessRedsRelocCapsAt P B qep q R`. -/
theorem sessMapsPurePreds_of_phaseSpecs_reloc
    (hCaps : SessRedsRelocCapsAt P B qep q R)
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    SessL2MapsOut ℓ Pt sP idA idB s w n qep q T_A D_A B.D_sess R A :=
  sessMapsPurePreds_of_phaseSpecs_reloc_ansBudget B hLawPt _hPtLe sP idA idB s
    (fun _ => sessionGameAnsBound ℓ qep n)
    (fun _ => by unfold sessionGameAnsBound sessionAnsSlack; omega) (fun _ => le_rfl)
    hGuard hWin hℓ hq32 _hnMin hW hFitsDA hAq hARAM hSpecs
    (SessEntryPhaseSpecsAt.ofUniform hSpecs) hCaps hPrep

/-- **Policy-Parametric Single-Session L2 `8`-Hop Chain Theorem with Tight Site-Aware `hop2PrgRedK`
(`sessMapsPurePreds_of_phaseSpecs_reloc_hop2Tight`):**
exact counterpart of `sessMapsPurePreds_of_phaseSpecs_reloc` where `hop2PrgRedK` is bounded under
the site-aware `relocTransducer1BitsCoinTight` budget (`2 ^ 33 = 1 GiB`!). -/
theorem sessMapsPurePreds_of_phaseSpecs_reloc_hop2Tight
    (hCaps : SessRedsRelocCapsAt P B qep q (withZeroHop2Prg R))
    (hHop2Cap : ∀ j < spkSwapHybridCount,
      red1Bits (R.spk.hop2PrgRedK j) ≤ B.tierM2_B ∧
      relocTransducer1BitsCoinTight (R.spk.hop2PrgRedK j) ≤ B.coin1_M2_I + 1518)
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    SessL2MapsOut ℓ Pt sP idA idB s w n qep q T_A D_A B.D_sess R A :=
  sessMapsPurePreds_of_phaseSpecs_reloc_hop2Tight_ansBudget B hLawPt _hPtLe sP idA idB s
    (fun _ => sessionGameAnsBound ℓ qep n)
    (fun _ => by unfold sessionGameAnsBound sessionAnsSlack; omega) (fun _ => le_rfl)
    hGuard hWin hℓ hq32 _hnMin hW hFitsDA hAq hARAM hSpecs
    (SessEntryPhaseSpecsAt.ofUniform hSpecs) hCaps hHop2Cap hPrep

end UniformReloc

end RelocL2Maps

/-- **Single-session L2 `8`-hop chain theorem at `sessAllPrimCap ℓ`
(`sessMapsPurePreds_of_phaseSpecs`):**
specializes `sessMixMapsPurePreds_of_phaseSpecs` via `sessionChainEnv_l2_guarded` (`PrimCapGuard`
from `SC4`) for any Bank-`0..3` `GameAdvRAMWithinAt (SessGA ℓ)` adversary `A` and any
`SessionRedsPhaseSpecs` bundle `R` at `sessAllPrimCap ℓ`. -/
theorem sessMapsPurePreds_of_phaseSpecs
    (hLawPt : LawfulBitCodec Pt) (_hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (sP : SessPrimBundle ℓ Pt) (idA idB : IdentityKey) (s : BitVec 256)
    {w n qep q T_A D_A : ℕ}
    (hGuard : PrimCapGuard ℓ Pt sP w) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hnMin : sessionWireMin ≤ n)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) (sessionIOBound ℓ qep n))
    (hFitsDA : Fits w D_A) {A : SessAdvA ℓ} (hAq : MakesAtMostQueries A q)
    (hARAM : GameAdvRAMWithinAt (SessGA ℓ) (4 * 2 ^ (w - 4)) w n
      (fun _ => sessionGameAnsBound ℓ qep n) T_A q D_A A)
    {R : SessionRAMReds}
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w n qep q
      (SessPrimArgs.mk sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam).impl R) :
    SessL2MapsOut ℓ Pt sP idA idB s w n qep q T_A D_A (2 ^ 60) R A :=
  sessMapsPurePreds_of_phaseSpecs_reloc (SessRelocBudget.ofSessChainBudget .legacy60) hLawPt _hPtLe
    sP idA idB s hGuard hWin hℓ hq32 hnMin hW hFitsDA hAq hARAM hSpecs
    (SessRedsRelocCapsAt.ofPhaseSpecs hSpecs)

end L2MapsBridges

/-- **Direct `#61 SESS-CHAIN-1` Closer (`dynSessionChain_of_phaseSpecs`):**
proves `DynSessionChainInLeafClasses sessionAdviceBudget ℓ hop2PrgF hop2PrfF` directly from
`SessionRedsPhaseSpecs` + `SessEntryPhaseSpecsAt ... (sessGameAnsBudget ℓ qep)` on
`dynSessionRAMReds` (`s1`–`s4`) + `PrimCapGuard` (`SC4`). -/
theorem dynSessionChain_of_phaseSpecs {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (hop2PrgF : (w n : ℕ) → RAMWordWindow w →
      (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
      (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
      (lam : Pt) → (qep q : ℕ) → ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      fun w n hWin C K Dh encPt encT decT lam qep q j =>
        mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
          (atomicSpqrStateSplitTbl ℓ Pt w) n q
          (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j))
    (hop2PrfF : (w n : ℕ) → RAMWordWindow w →
      (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
      (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
      (lam : Pt) → (qep q : ℕ) → ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      fun w n hWin C K Dh encPt encT decT lam qep q j =>
        mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
          (atomicSpqrStateSplitTbl ℓ Pt w) n q
          (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j))
    (hGuard : SessGroupCtx ℓ Pt fun C K Dh encPt encT decT _ _ =>
      ∀ (w : ℕ), RAMWordWindow w → PrimCapGuard ℓ Pt ⟨C, K, Dh, encPt, encT, decT, 0⟩ w)
    (hPhaseSpecs : SessGroupCtx ℓ Pt fun C K Dh encPt encT decT _ _ =>
      ∀ (qep q : ℕ), 2 * (q + 1) + 25002 < 2 ^ 32 →
      ∀ (w n T_A : ℕ) (hWin : RAMWordWindow w), sessionWireMin ≤ n →
        RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) (sessionIOBound ℓ qep n) →
        SessionRedsPhaseSpecs ℓ Pt w n qep q (SessPrimArgs.mk C K Dh encPt encT decT 0).impl
          (dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) n qep q
            (atomicSpqrStateSplitTbl ℓ Pt w)
            (hop2PrgF w n hWin C K Dh encPt encT decT 0 qep q)
            (hop2PrfF w n hWin C K Dh encPt encT decT 0 qep q) (dynFig8XS ℓ n q)))
    (hEntrySpecs : SessGroupCtx ℓ Pt fun C K Dh encPt encT decT _ _ =>
      ∀ (qep q : ℕ), 2 * (q + 1) + 25002 < 2 ^ 32 →
      ∀ (w n T_A : ℕ) (hWin : RAMWordWindow w), sessionWireMin ≤ n →
        RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) (sessionIOBound ℓ qep n) →
        SessEntryPhaseSpecsAt ℓ Pt w n qep q (SessPrimArgs.mk C K Dh encPt encT decT 0).impl
          (dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) n qep q
            (atomicSpqrStateSplitTbl ℓ Pt w)
            (hop2PrgF w n hWin C K Dh encPt encT decT 0 qep q)
            (hop2PrfF w n hWin C K Dh encPt encT decT 0 qep q) (dynFig8XS ℓ n q))
          (sessGameAnsBudget ℓ qep)) :
    DynSessionChainInLeafClasses (2 ^ 60) ℓ hop2PrgF hop2PrfF := by
  intro hLawPt hPtFixed C K Dh encPt encT decT idA idB s δ_dh hOK qep q hq32
    w n T_A D_A _nIO hWin hnMin hW hFitsDA A hAq hARAM
  obtain ⟨kPt, hk512, hkEq⟩ := hPtFixed
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hkEq p).le.trans hk512
  have hSp := hPhaseSpecs hLawPt ⟨kPt, hk512, hkEq⟩ C K Dh encPt encT decT δ_dh hOK qep q hq32
    w n T_A hWin hnMin hW
  have hEn := hEntrySpecs hLawPt ⟨kPt, hk512, hkEq⟩ C K Dh encPt encT decT δ_dh hOK qep q hq32
    w n T_A hWin hnMin hW
  exact sessMapsPurePreds_of_phaseSpecs_reloc_ansBudget (SessRelocBudget.ofSessChainBudget .legacy60)
    hLawPt hPtLe ⟨C, K, Dh, encPt, encT, decT, 0⟩ idA idB s
    (sessGameAnsBudget ℓ qep) (sessGameAnsBudget_pos ℓ qep)
    (sessGameAnsBudget_le_gameAnsBound hOK.plain_bound qep n)
    (hGuard hLawPt ⟨kPt, hk512, hkEq⟩ C K Dh encPt encT decT δ_dh hOK w hWin)
    hWin hOK.plain_bound hq32 hnMin hW hFitsDA hAq hARAM hSp hEn
    (SessRedsRelocCapsAt.ofPhaseSpecs hSp)

end L2AndHeadlineBridges

end Computational.Proofs.WordRAM.Session.BankedSessionChain
