/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import sessMPrimLeafPredsEqOn appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import SessMixMapsPurePreds appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain1 -- proof-setup: allow-public-import relocTransducer1BitsCoinTight, relocTransducer2BitsCoinTight appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import step2AdvSubSharedTight appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.HybGuardBase
public import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat -- proof-setup: allow-public-import HybS0, hybAmbEnv_adv, hybCoinTopEnv, hybImpl, hybS0CapBudget appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer1BitsTight, relocTransducer2BitsTight appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import BankGeom, immCapC, rChain, ctxSlotAddr appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers -- proof-setup: allow-public-import TopPrologue, SubSkel, SubMatchesSkel, capInrChal, topSlot28 appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import AdvSubWhere, StageInSmall appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStep -- proof-setup: allow-public-import AmbEnv, IsSavedMemBelow, PassAInMode, StageInFits, StageInMode, stageInBits, upGQSlot appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import CapMode, ShortAnsNonemptyAt, clsPredOne, clsPredTwoSum, linkRegs appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativeRelocCap -- proof-setup: allow-public-import liftPred appear in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionChain -- proof-setup: allow-public-import sessionChainSlotWords appear in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessionRedsPhaseSpecs appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynSessionBounded -- proof-setup: allow-public-import dynSessionMapsAt appear in public signatures
public import Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile -- proof-setup: allow-public-import SessHonestAns appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessChainGuardBridge -- proof-setup: allow-public-import AmbPrimWords appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch -- proof-setup: allow-public-import sessPrimAllCapBudget appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard -- proof-setup: allow-public-import GuardKind, GuardClass0Spec appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessStaticCapNumCheck -- proof-setup: allow-public-import stageCodeSlack appear in public signatures
public import Computational.Specifications.LibsignalCli.CliBudgets
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub
import Computational.Proofs.WordRAM.Form1.FlatLink.HybGuardClose
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Session.AbstractBoundCollapse
import Computational.Proofs.WordRAM.Session.AutoSessBankedChain
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.PrependIdsSlotCompile

/-! # Tight-Relocation `8`-Hop Session Chain Engine & Full `35`-Leaf Assembly (`FlatSessionPrologueAssembly`) -/

public section
set_option autoImplicit false
open scoped BigOperators ENNReal
open OracleComp OracleSpec
open SessionPrim (sessPrimSpec)
open PRGScheme (PRGAdversary)
open _root_.CryptoGames.SM (MakesAtMostQueries)
open CryptoVerification.E2E (SessAdv fsRatchetCostBudgetN prefixAdvAvg prefixPrfAvg
  prefixPrgAvg ratchetCostBudgetN ratchetFsAdapterBudgetN spkHopBudgetN spkSwapHybridCount)
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle MultiSlotWireGA
  SessMPrimOracleAdvRAMWithin SessMPrimPrgAdvRAMWithin ckaAnsBudget fsQA mprimAnsBudget
  multiSlotWireAnsBudget prngAnsBudget ptPrfAnsBudget saltPrfAnsBudget sessionCostSum
  sessionGameAnsBound sessionIOBound sessionPrimCap sessionTimeH simMPrimAdv simMPrimCoin)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG FsPubG PrefixCtx PrngG PtPrfG
  SaltPrfG SessG SessPrimArgs SessionRAMReds SlotG advWire advWire2 coinWire coinWire2
  fsQ gameOf runAdv runAdv2 runCoin runCoin2 sessionWireMin)
open CryptoVerification.E2E.RefuseB0 (refuseCorrB0)
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits LawfulBitCodec OracleRAMTransducer
  OracleRangeCodec RAMCfg RAMInstr RAMMacros RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow
  ShortAnsAt TargetRAMWithin TwoStageRAMTransducer ansBudgetSum eqOnAnsAt evalRAMPhase
  natFieldBits ramProgramBits restrictAnsAt specAnsAt stepFuel unpackWords wordsFor)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ primImpl)
open SignalPqxdh.Security.Abstract (SpqrOutBounded)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (deqOnAnsAt
  sessMPrimLeafPredsEqOn)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub (
  deqOnAnsAt_prefixAdvAvg_of_joint shortAnsNonemptyAt_mprim shortAnsNonemptyAt_mprim_leaf
  simMPrimAdv_eq_simPrimAdv)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (SessMixMapsPurePreds
  deq_bind_of_joint)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom InitBelow bankSz ctxSlotAddr
  immCapC rChain)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (SubMatchesSkel SubSkel TopPrologue
  ambCoinEval1 ambCoinEval2 ambCoinEval2Cont ambCoinHandleLoop ambCoinStage1Loop capInrChal
  coinTopEnv_l3 isQueryBoundP_mono_pred isQueryBoundP_restrictAnsAt isQueryBoundP_simPrimAdv_inr
  shortAnsNonemptyAt_sum skelOfAdvSub targetRAMWithin_mono topSlot28)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere AllGameQueriesShortWhere
  AmbEnvLiftSupp PhaseQSpec SplitQWithin StageInSmall ambEnvLiftSupp_l3Adv ambEnvLiftSupp_l3Coin
  ambEval1 ambEval2Shared ambHandleLoop ambPostCont ambStage1LoopShared ambStage2Cont
  passAInCodeLen shortAnsAt_of_pair_encode_append stageInCodeLen stageUnitLen stageUnitLen2
  stageUnitLen2_le_desc step1AdvSub step1CodeLen step1RawBridgeOff step2AdvSubCore
  step2AdvSubShared step2CodeLen step2RawBridgeOff support_restrictAnsAt_evalRAMPhase_of_halts)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AmbEnv IsSavedMemBelow PassAInMode
  StageInFits StageInMode stageInBits stageInStepBound upGQSlot)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ShortAnsNonemptyAt clsPredOne
  clsPredTwoSum linkRegs packBits_nil wordsFor_mono)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (isQueryBoundP_mono_nat liftPred)
open Computational.Proofs.WordRAM.Link.TransducerCompose (liftPrimInrAdv liftPrimInrCoin
  simPrimAdv simPrimCoin)
open Computational.Proofs.WordRAM.Session.AutoSessBankedChain (chainCloseAdv_time_le
  chainCloseCoin1_time_le chainCloseCoin2_time_le chainStep1_timeStep_le chainStep2_timeStep_le
  chainTime_add_step le_bufBound_of_le_768 q_lt_pow64_and_immCapC refuseStep_time_le_gen
  sessionGameCaps_gen stage_timeBank_and_wTime_gen)
open Computational.Proofs.WordRAM.Session.BankedSessionChain (PassAFitsProp
  isQueryBoundP_simPrimAdv_inr refuseBounds_sessionChain sessAdv1Spec_to_step1Spec_ctx
  sessAdv2Spec_to_step2Spec_ctx sessionChainGeom_of_widthOK sessionChainSlotWords
  sessionCostSum_ge_quad_and_lin sessionLayerBudgets_le sessionTimeH_ge_parts
  shortAnsNonemptyAt_ckaG shortAnsNonemptyAt_of_falseAnsGame shortAnsNonemptyAt_prngG
  shortAnsNonemptyAt_ptPrfG shortAnsNonemptyAt_saltPrfG sigmaAppend_ckaG sigmaAppend_prngG
  sigmaAppend_ptPrfG sigmaAppend_saltPrfG stageUnitLen_le_two_bits subMatchesSkel_step1_congr
  subMatchesSkel_step2Shared_congr)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec SessAdv2Spec
  SessAmbAdvSem SessCoin1Spec SessCoin2Spec SessCoinTopSem SessionRedsPhaseSpecs
  coin1_sim_eq_runCoin coin2_sim_eq_runCoin2 encode_prefixCtx_eq encode_prefixCtx_length
  eqOnAnsAt_simPrimAdv_capInrChal_of_isQueryBoundP eqOnHonest eqOnHonest_of_eqOnAnsAt
  refuseCorrB0_sim_eqOnHonest refuseCorrB0_step1Spec sessAmbAdvSem_l3Adv
  sessCoin1Spec_to_coin1Spec sessCoin2Spec_to_coin2Spec sessCoinTopSem_l3 sessFig8AnsCap
  sessFig8AnsCap_le_max sessFig8AnsCap_pos sessFig8AnsMax sessFig8DFAnsCap_le_max
  sessFig8DFAnsCap_pos sessFig8QPred sessFsAnsCap sessFsAnsCap_le_max sessFsAnsCap_pos
  sessFsAnsMax sessFsQPred sessPhaseTimeK sessPhaseTimeMulti sessPhaseTimePrg2 sessPhaseTimePub
  sessPhaseTimeSlot sessPhaseTimeStd sessPubAnsCap sessPubAnsCap_le_max sessPubAnsCap_pos
  sessPubAnsMax sessPubQPred sessQueryMaxCka sessQueryMaxF8 sessQueryMaxFs sessQueryMaxPrng
  sessQueryMaxPtPrf sessQueryMaxPub sessQueryMaxSaltPrf sessQueryMaxSlot sessQueryMaxWire
  sessRefuseCtCap sessSlotAnsCap sessSlotAnsCap_le_max sessSlotAnsCap_pos sessSlotAnsMax
  sessSlotQPred sessionDynIn_len_bv256 sessionDynIn_len_rc sessionDynIn_len_s_rc
  sessionDynIn_len_unit sessionStageIn_fits_and_small slotToHybridHopIndex_lt_fsHopBound
  step1_sim_eqOnAnsAt_runAdv step2Shared_sim_eqOnAnsAt_runAdv2 tighten1 tighten2
  unpackWords_ctx512_of_ctx768)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (HybBase HybS0 hybAmbEnv_adv
  hybBaseBudget hybCoinTopEnv hybImpl hybS0CapBudget shortAnsAt_hybBase_iff
  shortAnsNonemptyAt_hybS0Cap)
open Computational.Proofs.WordRAM.Form1.FlatLink.HybGuardBase (HybCompGuardBudget
  hybAmbLiftWords_adv hybAmbLiftWords_coin hybChainOfId hybChainOfSum hybChainWords_capInrChal
  hybChainWords_zero_coin_of_noChain hybChainWords_zero_of_noChain
  hybCoin1_chainWords_restrictAnsAt hybCoin2_chainWords_restrictAnsAt hybCompGuardBudget_mono
  hybCompGuardBudget_of_chain_pref_chal_adv hybCompGuardBudget_of_chain_pref_coin
  hybStep1_chainWords_restrictAnsAt hybStep2Shared_chainWords_restrictAnsAt hybTargetMap_adv
  hybTargetMap_coin hybToMPrimAdv hybToMPrimCoin isQueryBoundP_capInrChal_hyb
  simMPrimAdv_hybToMPrimAdv simMPrimCoin_hybToMPrimCoin)
open Computational.Proofs.WordRAM.Form1.FlatLink.HybGuardClose (hybGuardCloseAdvSub)
open Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile (RefuseParams SessHonestAns
  refuseCorrB0Transducer refuseCorrB0Transducer_descBits_lt)
open Computational.Proofs.WordRAM.Session.SessChainGuardBridge (AmbPrimWords
  ambPrimWords_bind_add ambPrimWords_mono chainGuard_fits_and_slack_le guardChainB0 guardQLenMax
  guardQWordsMax)
open Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch (mprimAllCapBudget
  mprimAllCapBudget_le_mprimAnsBudget mprim_shortAnsAt_allCap sessPrimAllCapBudget
  sessPrimImpl_shortAnsAt_allCapBudget shortAnsNonemptyAt_sessPrimAllCapBudget
  simMPrimAdv_eqOnAnsAt_of_allCap simMPrimCoin_eq_of_eqOnAnsAt_allCap)
open Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard (GuardClass0Spec GuardKind
  abortOnceCost guardClass0Spec_l3Adv guardClass0Spec_l3Coin isScannedL3Adv isScannedL3Coin)
open Computational.Proofs.WordRAM.Session.SessStaticCapNumCheck (sessProgBitsCap stageCodeSlack
  stage_codeLen_le)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (advSubWhere_withTightBits
  relocPhaseBitsTight relocTransducer1BitsTight relocTransducer2BitsTight step1AdvSubTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (step2AdvSubSharedTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain1 (
  hybGuardCloseCoin1Tight hybGuardCloseCoin2Tight refuseCorrB0Transducer_relocBitsTight_le
  relocTransducer1BitsCoinTight relocTransducer2BitsCoinTight)

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueAssembly

/-! ## §1. Prefix-Query Preservation & Joint-Coupling Leaf Closers -/

section PrefixQBAndJointClosers
@[expose] def flatHybQWordsMax (ℓ qep qInst n : ℕ) : ℕ :=
  guardQWordsMax ℓ qep qInst n - 1
private theorem flatHybQWordsMax_add_one (ℓ qep qInst n : ℕ) :
    flatHybQWordsMax ℓ qep qInst n + 1 = guardQWordsMax ℓ qep qInst n := by
  unfold flatHybQWordsMax guardQWordsMax; omega
private theorem flatHybQWordsMax_phase_le {ℓ qep q qInst n c_map qF n_red : ℕ}
    (hqInst : q ≤ qInst) (hc : c_map ≤ sessionCostSum ℓ qep qInst)
    (hqF : qF ≤ q + 2) (hnR : n_red ≤ sessionIOBound ℓ qep n) :
    258 + (64 * c_map + 4 * ((qF + 1) * (n_red + 1))) / 2 ≤ flatHybQWordsMax ℓ qep qInst n := by
  have hMul := Nat.mul_le_mul (show qF + 1 ≤ qInst + 3 by omega)
    (show n_red + 1 ≤ sessionIOBound ℓ qep n + 1 by omega)
  have hPos := Nat.mul_le_mul (show 3 ≤ qInst + 3 by omega) (Nat.succ_pos (sessionIOBound ℓ qep n))
  unfold flatHybQWordsMax guardQWordsMax
  generalize sessionCostSum ℓ qep qInst = C_S at hc ⊢
  generalize (qF + 1) * (n_red + 1) = P1 at hMul ⊢
  generalize (qInst + 3) * (sessionIOBound ℓ qep n + 1) = P2 at hMul hPos ⊢
  clear * - hc hMul hPos; omega
abbrev mpSArgs {ℓ : ℕ} {Pt : Type} (MP : ModelPrimBundle ℓ Pt) : SessPrimArgs ℓ Pt :=
  ⟨MP.sP.C, MP.sP.K, MP.sP.Dh, MP.sP.encPt, MP.sP.encT, MP.sP.decT, MP.sP.lam⟩

section HybSem
variable {w ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
private def flatHybBaseImpl (MP : ModelPrimBundle ℓ Pt) : QueryImpl (HybBase (w - 1) ℓ Pt) ProbComp
  | ⟨.inl pq₀⟩ => primImpl MP.P pq₀
  | ⟨.inr spq⟩ => (mpSArgs MP).impl spq
private theorem flatHybBaseImpl_short (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) :
    ∀ bq a, a ∈ support (flatHybBaseImpl (w := w) MP bq) →
      ShortAnsAt (HybBase (w - 1) ℓ Pt) (hybBaseBudget ℓ) bq a := by
  intro ⟨mpq⟩ a ha
  exact (shortAnsAt_hybBase_iff mpq a).2
    (le_trans (mprim_shortAnsAt_allCap hPt MP hP hSpqr mpq a (by rcases mpq with _ | _ <;> exact ha))
      (Nat.add_le_add_left (mprimAllCapBudget_le_mprimAnsBudget ℓ mpq) _))
private theorem flatHybAdv_sem (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW) [BitCodec W_leaf.Domain]
    [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)] (bChal : W_leaf.Domain → ℕ) :
    SessAmbAdvSem (hybAmbEnv_adv w ℓ Pt W_leaf bChal) (mpSArgs MP).impl (hybImpl (w := w) MP) := by
  have h := sessAmbAdvSem_l3Adv (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt) W_leaf
    (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ) bChal (flatHybBaseImpl (w := w) MP)
    (mpSArgs MP).impl (flatHybBaseImpl_short hPt MP hP hSpqr)
    (sessPrimImpl_shortAnsAt_allCapBudget hPt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam)
  unfold hybAmbEnv_adv hybS0CapBudget; convert h using 1; funext q; rcases q with ⟨_ | _⟩ | _ <;> rfl
theorem flatHybCoin_sem (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) :
    SessCoinTopSem (hybCoinTopEnv w ℓ Pt) (mpSArgs MP).impl (hybImpl (w := w) MP) := by
  have h := sessCoinTopSem_l3 (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt) (hybBaseBudget ℓ)
    (sessPrimAllCapBudget ℓ) (flatHybBaseImpl (w := w) MP) (mpSArgs MP).impl
    (flatHybBaseImpl_short hPt MP hP hSpqr)
    (sessPrimImpl_shortAnsAt_allCapBudget hPt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam)
  unfold hybCoinTopEnv hybS0CapBudget; convert h using 1; funext q; rcases q with ⟨_ | _⟩ | _ <;> rfl
end HybSem

private theorem isQueryBoundP_bind_zero_left_c {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {α β : Type} {P : spec.Domain → Prop} [DecidablePred P]
    {m : OracleComp spec α} {k : α → OracleComp spec β} {n : ℕ}
    (hm : IsQueryBoundP m P 0) (hk : ∀ a ∈ support m, IsQueryBoundP (k a) P n) :
    IsQueryBoundP (m >>= k) P n := by
  induction m using OracleComp.inductionOn with
  | pure a => rw [pure_bind]; exact hk a (by simp)
  | query_bind q _ ih =>
      rw [isQueryBoundP_query_bind_iff] at hm; have hNot : ¬ P q := hm.1.resolve_right (by omega)
      rw [bind_assoc, isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl hNot, fun r => by
        simp only [hNot, ↓reduceIte]
        exact ih r (by simpa [hNot] using hm.2 r) fun a ha =>
          hk a ((mem_support_bind_iff _ _ _).2 ⟨r, by simp, ha⟩)⟩
private theorem isQueryBoundP_bind_pure_zero {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {α β : Type} {P : spec.Domain → Prop} [DecidablePred P]
    {m : OracleComp spec α} (f : α → β) (hm : IsQueryBoundP m P 0) :
    IsQueryBoundP (m >>= fun a => pure (f a)) P 0 :=
  isQueryBoundP_bind_zero_left_c hm fun _ _ => isQueryBoundP_pure _ _ _
@[expose] def flatHybPrefPredSum (w ℓ : ℕ) (Pt : Type) {ιG : Type}
    (G : OracleSpec.{0, 0} ιG) : (unifSpec + (HybS0 w ℓ Pt + G)).Domain → Prop :=
  fun q => liftPred (fun d : (HybS0 w ℓ Pt + G).Domain =>
    match d with | .inl (.inl _) => true | _ => false) q = true
@[expose] def flatHybPrefPredCoin (w ℓ : ℕ) (Pt : Type) :
    (unifSpec + HybS0 w ℓ Pt).Domain → Prop :=
  fun q => liftPred (fun d : (HybS0 w ℓ Pt).Domain =>
    match d with | .inl _ => true | _ => false) q = true
instance {w ℓ : ℕ} {Pt : Type} {ιG : Type} {G : OracleSpec.{0, 0} ιG} :
    DecidablePred (flatHybPrefPredSum w ℓ Pt G) := fun _ => inferInstanceAs (Decidable (_ = true))
instance {w ℓ : ℕ} {Pt : Type} :
    DecidablePred (flatHybPrefPredCoin w ℓ Pt) := fun _ => inferInstanceAs (Decidable (_ = true))
private theorem isQueryBoundP_liftPrim_pref_zero {ι₁ ι₂ : Type}
    {S₁ : OracleSpec.{0, 0} ι₁} {S₂ : OracleSpec.{0, 0} ι₂}
    [BitCodec S₂.Domain] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
    {ans₂ : S₂.Domain → ℕ} {P : (unifSpec + specAnsAt S₂ ans₂).Domain → Prop} [DecidablePred P]
    (emb : S₁.Domain → S₂.Domain) (hEq : ∀ q, S₂.Range (emb q) = S₁.Range q)
    (lift : QueryImpl (unifSpec + S₁) (OracleComp (unifSpec + S₂)))
    (hUnif : ∀ u, lift (.inl u) = liftM (OracleSpec.query (spec := unifSpec + S₂) (.inl u)))
    (hInr : ∀ q, lift (.inr q) = (fun a => hEq q ▸ a) <$>
      liftM (OracleSpec.query (spec := unifSpec + S₂) (.inr (emb q))))
    (hPU : ∀ u, ¬ P (.inl u)) (hPI : ∀ q, ¬ P (.inr (emb q)))
    {α : Type} (X : OracleComp (unifSpec + S₁) α) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := S₂) ans₂) (simulateQ lift X)) P 0 := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q _ ih =>
      rcases q with u | s
      · simp only [simulateQ_bind, simulateQ_spec_query, hUnif, restrictAnsAt]
        exact (isQueryBoundP_query_bind_iff _ _ _ _).2
          ⟨Or.inl (hPU u), fun r => by simpa [hPU u] using ih r⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, hInr, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        exact (isQueryBoundP_query_bind_iff _ _ _ _).2
          ⟨Or.inl (hPI s), fun a => by simpa [hPI s] using ih (hEq s ▸ a.1)⟩
private theorem isQueryBoundP_liftPrimInrAdv_pref_zero {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιW : Type} (W : OracleSpec.{0, 0} ιW) [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)] (ansW : W.Domain → ℕ)
    {α : Type} (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansW))
        (simulateQ (liftPrimInrAdv (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt) W) X))
      (flatHybPrefPredSum w ℓ Pt W) 0 :=
  isQueryBoundP_liftPrim_pref_zero (Sum.map Sum.inr id) (fun q => by rcases q with _ | _ <;> rfl)
    _ (fun _ => rfl) (fun q => by rcases q with _ | _ <;> simp [liftPrimInrAdv])
    (fun _ => by simp [flatHybPrefPredSum, liftPred])
    (fun q => by rcases q with _ | _ <;> simp [flatHybPrefPredSum, liftPred]) X
private theorem isQueryBoundP_flatHybLiftCoin_pref_zero {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {α : Type} (X : OracleComp (unifSpec + sessPrimSpec ℓ Pt) α) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
        ((hybCoinTopEnv w ℓ Pt).liftCoin X))
      (flatHybPrefPredCoin w ℓ Pt) 0 :=
  isQueryBoundP_liftPrim_pref_zero Sum.inr (fun _ => rfl)
    _ (fun _ => rfl) (fun _ => by simp [liftPrimInrCoin])
    (fun _ => by simp [flatHybPrefPredCoin, liftPred])
    (fun _ => by simp [flatHybPrefPredCoin, liftPred]) X
private theorem support_restrictAnsAt_liftCoin_hyb_c {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {α : Type} (X : OracleComp (unifSpec + sessPrimSpec ℓ Pt) α) {a : α}
    (ha : a ∈ support (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
      ((hybCoinTopEnv w ℓ Pt).liftCoin X))) :
    a ∈ support (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt)
      (sessPrimAllCapBudget ℓ)) X) := by
  induction X using OracleComp.inductionOn with
  | pure b => simpa [hybCoinTopEnv, coinTopEnv_l3] using ha
  | query_bind q mx ih =>
      rcases q with u | spq
      · simp only [hybCoinTopEnv, coinTopEnv_l3, simulateQ_bind, simulateQ_spec_query,
          liftPrimInrCoin, restrictAnsAt, mem_support_bind_iff] at ha ⊢
        rcases ha with ⟨r, hr, hmx⟩; exact ⟨r, hr, ih r hmx⟩
      · simp only [hybCoinTopEnv, coinTopEnv_l3, simulateQ_bind, simulateQ_spec_query,
          liftPrimInrCoin, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp,
          pure_bind, mem_support_bind_iff] at ha ⊢
        rcases ha with ⟨sub, _, hmx⟩
        exact ⟨⟨sub.1, (shortAnsAt_sum_inr_iff (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt)
          (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ) spq sub.1).1 sub.2⟩, by simp, ih sub.1 hmx⟩

section PrefixQBLoops
variable {Pt : Type} [BitCodec Pt] {w ℓ : ℕ} {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
  [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
  {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
private structure PrefOut (w ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {ιPh ιOut : Type} (spec_ph : OracleSpec.{0, 0} ιPh) (spec_out : OracleSpec.{0, 0} ιOut)
    [BitCodec spec_ph.Domain] [BitCodec (Σ q : spec_ph.Domain, spec_ph.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    (ansPh : spec_ph.Domain → ℕ) (ansOut : spec_out.Domain → ℕ)
    (P_out : (unifSpec + spec_out).Domain → Prop) [DecidablePred P_out]
    (liftPh : ∀ {α : Type}, OracleComp (unifSpec + spec_ph) α →
      OracleComp (unifSpec + spec_out) α) where
  embH : (HybS0 w ℓ Pt).Domain → spec_out.Domain
  hRange : ∀ hq, spec_out.Range (embH hq) = (HybS0 w ℓ Pt).Range hq
  hShOut : ∀ hq (a : spec_out.Range (embH hq)), ShortAnsAt spec_out ansOut (embH hq) a →
    ShortAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) hq (hRange hq ▸ a)
  hPUnif : ∀ u, ¬ P_out (.inl u)
  hPInl : ∀ hmpq, P_out (.inr (embH (.inl hmpq)))
  hPInr : ∀ spq, ¬ P_out (.inr (embH (.inr spq)))
  hLiftZero : ∀ {α : Type} (X : OracleComp (unifSpec + spec_ph) α),
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (liftPh X)) P_out 0
  hLiftSupp : ∀ {α : Type} (X : OracleComp (unifSpec + spec_ph) α) {a : α},
    a ∈ support (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (liftPh X)) →
    a ∈ support (simulateQ (restrictAnsAt (spec := spec_ph) ansPh) X)
abbrev HybAmbEnv (w ℓ : ℕ) (Pt : Type) [BitCodec Pt] {ιOut : Type}
    (spec_out : OracleSpec.{0, 0} ιOut)
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    (ansOut : spec_out.Domain → ℕ) (mode : CapMode) (clsP : Fin 4 → spec_out.Domain → Bool) :=
  AmbEnv (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)
    (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) spec_out ansOut mode clsP
private abbrev LiftZeroPred (w ℓ : ℕ) (Pt : Type) [BitCodec Pt] {ιOut : Type}
    {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (AE : HybAmbEnv w ℓ Pt spec_out ansOut mode clsP) : Prop :=
  ∀ {ιW' : Type} (W : OracleSpec.{0, 0} ιW') [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)] (ansW : W.Domain → ℕ) {α : Type}
    (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α),
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansW)) (AE.liftComp W X))
      (flatHybPrefPredSum w ℓ Pt W) 0
private def prefOut_adv {ιW ιOut : Type} {G_out : OracleSpec.{0, 0} ιW}
    {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : HybAmbEnv w ℓ Pt spec_out ansOut mode clsP}
    (hLiftSupp : AmbEnvLiftSupp AE) (hLiftZero : LiftZeroPred w ℓ Pt AE)
    (ansG_out : G_out.Domain → ℕ) :
    PrefOut w ℓ Pt (sessPrimSpec ℓ Pt + G_out) (HybS0 w ℓ Pt + G_out)
      (ansBudgetSum (sessPrimAllCapBudget ℓ) ansG_out)
      (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out)
      (flatHybPrefPredSum w ℓ Pt G_out) (AE.liftComp G_out) where
  embH := Sum.inl; hRange := fun _ => rfl
  hShOut := fun hq a h => (shortAnsAt_sum_inl_iff _ _ _ _ hq a).1 h
  hPUnif := fun _ => by simp [flatHybPrefPredSum, liftPred]
  hPInl := fun _ => rfl
  hPInr := fun _ => by simp [flatHybPrefPredSum, liftPred]
  hLiftZero := fun X => hLiftZero G_out ansG_out X
  hLiftSupp := fun X _ ha => hLiftSupp.1 X ha
private def prefOut_coin :
    PrefOut w ℓ Pt (sessPrimSpec ℓ Pt) (HybS0 w ℓ Pt)
      (sessPrimAllCapBudget ℓ) (hybS0CapBudget w ℓ)
      (flatHybPrefPredCoin w ℓ Pt) (hybCoinTopEnv w ℓ Pt).liftCoin where
  embH := id; hRange := fun _ => rfl; hShOut := fun _ _ h => h
  hPUnif := fun _ => by simp [flatHybPrefPredCoin, liftPred]
  hPInl := fun _ => rfl
  hPInr := fun _ => by simp [flatHybPrefPredCoin, liftPred]
  hLiftZero := fun X => isQueryBoundP_flatHybLiftCoin_pref_zero X
  hLiftSupp := fun X _ ha => support_restrictAnsAt_liftCoin_hyb_c X ha
local notation "simSum" => simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
  (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in))
local notation "shortIn" =>
  AllGameQueriesShortWhere (HybS0 w ℓ Pt) G_in (hybS0CapBudget w ℓ) ansG_in n_in qPredIn
local notation "qIn" => OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + G_in))
private theorem prefixQB_gq_next {q_rem : ℕ} {gq : G_in.Domain}
    {mx : G_in.Range gq → OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool}
    (hP : IsQueryBoundP (simSum (liftM (qIn (.inr (.inr gq))) >>= mx))
      (flatHybPrefPredSum w ℓ Pt G_in) q_rem)
    {ans : G_in.Range gq} (hShAns : ShortAnsAt G_in ansG_in gq ans) :
    IsQueryBoundP (simSum (mx ans)) (flatHybPrefPredSum w ℓ Pt G_in) q_rem := by
  simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp,
    bind_assoc, Function.comp, pure_bind] at hP
  have hP' := (isQueryBoundP_query_bind_iff _ _ _ _).1 hP
  simpa only [flatHybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte] using
    hP'.2 ⟨ans, (shortAnsAt_sum_inr_iff _ _ (hybS0CapBudget w ℓ) ansG_in gq _).2 hShAns⟩

section WithPrefOut
variable {ιPh ιOut : Type}
  {spec_ph : OracleSpec.{0, 0} ιPh} {spec_out : OracleSpec.{0, 0} ιOut}
  [BitCodec spec_ph.Domain] [BitCodec (Σ q : spec_ph.Domain, spec_ph.Range q)]
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {ansPh : spec_ph.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
  {P_out : (unifSpec + spec_out).Domain → Prop} [DecidablePred P_out]
  {liftPh : ∀ {α : Type}, OracleComp (unifSpec + spec_ph) α →
    OracleComp (unifSpec + spec_out) α}
local notation "simOut" => simulateQ (restrictAnsAt (spec := spec_out) ansOut)
local notation "simPh" => simulateQ (restrictAnsAt (spec := spec_ph) ansPh)
local notation "evPh" => evalRAMPhase (spec := spec_ph) w RAMMacros.none
local notation "qOut" => OracleSpec.query (spec := unifSpec + spec_out)
private abbrev gqAnsOK (game : _root_.MainSecurity.GameWireCodec G_in)
    (ansG : G_in.Domain → ℕ) (gq : G_in.Domain) (bits : List Bool) : Prop :=
  bits.length ≤ ansG gq ∧
    BitCodec.encode (⟨gq, game.decR gq bits⟩ : Σ q', G_in.Range q') =
      BitCodec.encode gq ++ bits
private structure HandleLoopOps
    (O : PrefOut w ℓ Pt spec_ph spec_out ansPh ansOut P_out liftPh)
    {r : ℕ} (handleP : RAMProgram r) (tStep : G_in.Domain → ℕ)
    (game : _root_.MainSecurity.GameWireCodec G_in)
    (cAOut : _root_.MainSecurity.WireCodec Bool) where
  loop : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool → ℕ → RAMSnapshot r →
    OracleComp (unifSpec + spec_out) (Bool × RAMSnapshot r)
  hPure : ∀ b fuel snap, loop (pure b) fuel snap = pure (b, snap)
  hUnif : ∀ u mx fuel snap,
    loop (liftM (qIn (.inl u)) >>= mx) fuel snap =
      liftM (qOut (.inl u)) >>= fun r => loop (mx r) fuel snap
  hHyb : ∀ (hq : (HybS0 w ℓ Pt).Domain) mx fuel snap,
    loop (liftM (qIn (.inr (.inl hq))) >>= mx) fuel snap =
      liftM (qOut (.inr (O.embH hq))) >>= fun a => loop (mx (O.hRange hq ▸ a)) fuel snap
  hZero : ∀ gq mx snap,
    loop (liftM (qIn (.inr (.inr gq))) >>= mx) 0 snap = pure (cAOut.defaultVal, snap)
  hSucc : ∀ gq mx fuel' snap,
    loop (liftM (qIn (.inr (.inr gq))) >>= mx) (fuel' + 1) snap =
      liftPh (evPh handleP (tStep gq) snap (game.encQ gq)) >>=
        fun p => loop (mx (game.decR gq p.1)) fuel' p.2
private def prefixQB_loop_adv_ops {ιW ιO : Type} {G_out : OracleSpec.{0, 0} ιW}
    {spec_o : OracleSpec.{0, 0} ιO}
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_o.Domain] [BitCodec (Σ q : spec_o.Domain, spec_o.Range q)]
    {ansO : spec_o.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_o.Domain → Bool}
    {AE : HybAmbEnv w ℓ Pt spec_o ansO mode clsP}
    (hLiftSupp : AmbEnvLiftSupp AE) (hLiftZero : LiftZeroPred w ℓ Pt AE)
    (ansG_out : G_out.Domain → ℕ)
    {r : ℕ} (handleP : RAMProgram r) (tStep : G_in.Domain → ℕ)
    (game : _root_.MainSecurity.GameWireCodec G_in)
    (cAOut : _root_.MainSecurity.WireCodec Bool) :
    HandleLoopOps (prefOut_adv hLiftSupp hLiftZero ansG_out) handleP tStep game cAOut where
  loop := ambHandleLoop AE.liftComp w RAMMacros.none handleP tStep game cAOut
  hPure := fun _ _ _ => rfl; hUnif := fun _ _ _ _ => rfl
  hHyb := fun hq _ _ _ => by rcases hq with _ | _ <;> rfl
  hZero := fun _ _ _ => rfl; hSucc := fun _ _ _ _ => rfl
private def prefixQB_loop_coin_ops {r : ℕ} (handleP : RAMProgram r) (tStep : G_in.Domain → ℕ)
    (game : _root_.MainSecurity.GameWireCodec G_in)
    (cAOut : _root_.MainSecurity.WireCodec Bool) :
    HandleLoopOps (prefOut_coin (Pt := Pt) (w := w) (ℓ := ℓ)) handleP tStep game cAOut where
  loop := ambCoinHandleLoop (hybCoinTopEnv w ℓ Pt).liftCoin w RAMMacros.none handleP tStep
    game cAOut
  hPure := fun _ _ _ => rfl; hUnif := fun _ _ _ _ => rfl
  hHyb := fun hq _ _ _ => by rcases hq with _ | _ <;> rfl
  hZero := fun _ _ _ => rfl; hSucc := fun _ _ _ _ => rfl
private theorem prefixQB_loop
    (O : PrefOut w ℓ Pt spec_ph spec_out ansPh ansOut P_out liftPh)
    {St Out : Type} (P_st : St → Prop)
    (F : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool → St →
      OracleComp (unifSpec + spec_out) Out)
    (hPure : ∀ b st, P_st st → IsQueryBoundP (simOut (F (pure b) st)) P_out 0)
    (hUnif : ∀ u mx st,
      F (liftM (qIn (.inl u)) >>= mx) st = liftM (qOut (.inl u)) >>= fun r => F (mx r) st)
    (hHyb : ∀ (hq : (HybS0 w ℓ Pt).Domain) mx st,
      F (liftM (qIn (.inr (.inl hq))) >>= mx) st =
        liftM (qOut (.inr (O.embH hq))) >>= fun a => F (mx (O.hRange hq ▸ a)) st)
    (hGame : ∀ (gq : G_in.Domain) mx (q_rem : ℕ) (st : St),
      P_st st → shortIn (liftM (qIn (.inr (.inr gq))) >>= mx) →
      IsQueryBoundP (simSum (liftM (qIn (.inr (.inr gq))) >>= mx))
        (flatHybPrefPredSum w ℓ Pt G_in) q_rem →
      (∀ a q' st', P_st st' → shortIn (mx a) →
        IsQueryBoundP (simSum (mx a)) (flatHybPrefPredSum w ℓ Pt G_in) q' →
        IsQueryBoundP (simOut (F (mx a) st')) P_out q') →
      IsQueryBoundP (simOut (F (liftM (qIn (.inr (.inr gq))) >>= mx) st)) P_out q_rem) :
    ∀ (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (q_rem : ℕ) (st : St),
      P_st st → shortIn oa → IsQueryBoundP (simSum oa) (flatHybPrefPredSum w ℓ Pt G_in) q_rem →
      IsQueryBoundP (simOut (F oa st)) P_out q_rem := by
  let bS₀ := hybS0CapBudget (Pt := Pt) w ℓ
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure b => intro _ st hSt _ _; exact isQueryBoundP_mono_nat (hPure b st hSt) (Nat.zero_le _)
  | query_bind q mx ih =>
      intro q_rem st hSt hSh hP
      rcases q with u | (hq | gq)
      · rw [hUnif]; simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hP ⊢
        have hP' := (isQueryBoundP_query_bind_iff _ _ _ _).1 hP
        exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (O.hPUnif u), fun r => by
          simpa [O.hPUnif u] using ih r q_rem st hSt (hSh r)
            (by simpa [flatHybPrefPredSum, liftPred] using hP'.2 r)⟩
      · rw [hHyb hq]; simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp,
          bind_assoc, Function.comp, pure_bind] at hP ⊢
        have hP' := (isQueryBoundP_query_bind_iff _ _ _ _).1 hP
        rcases hq with hmpq | spq
        · refine (isQueryBoundP_query_bind_iff _ _ _ _).2
            ⟨Or.inr (hP'.1.resolve_left (by simp [flatHybPrefPredSum, liftPred])), fun a => ?_⟩
          simp only [O.hPInl hmpq, ↓reduceIte]; have hS := O.hShOut (.inl hmpq) a.1 a.2
          exact ih _ (q_rem - 1) st hSt (hSh _ hS) (by
            simpa [flatHybPrefPredSum, liftPred] using hP'.2 ⟨O.hRange (.inl hmpq) ▸ a.1,
              (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in (.inl hmpq) _).2 hS⟩)
        · refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (O.hPInr spq), fun a => ?_⟩
          simp only [O.hPInr spq, ↓reduceIte]; have hS := O.hShOut (.inr spq) a.1 a.2
          exact ih _ q_rem st hSt (hSh _ hS) (by
            simpa [flatHybPrefPredSum, liftPred] using hP'.2 ⟨O.hRange (.inr spq) ▸ a.1,
              (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in (.inr spq) _).2 hS⟩)
      · exact hGame gq mx q_rem st hSt hSh hP ih
private theorem prefixQB_handle
    {O : PrefOut w ℓ Pt spec_ph spec_out ansPh ansOut P_out liftPh}
    {r : ℕ} {handleP : RAMProgram r} {tStep : G_in.Domain → ℕ}
    {game : _root_.MainSecurity.GameWireCodec G_in} {cAOut : _root_.MainSecurity.WireCodec Bool}
    {Out : Type} (HL : HandleLoopOps O handleP tStep game cAOut)
    {cont : Bool × RAMSnapshot r → OracleComp (unifSpec + spec_out) Out}
    {Inv : ℕ → RAMSnapshot r → Prop}
    (hFinP : ∀ snap b, IsQueryBoundP (simOut (cont (b, snap))) P_out 0)
    (hStep : ∀ fuel' snap, Inv (fuel' + 1) snap → ∀ gq : G_in.Domain, qPredIn gq →
      (BitCodec.encode gq).length ≤ n_in → ∀ p,
      p ∈ support (simPh (evPh handleP (tStep gq) snap (game.encQ gq))) →
      gqAnsOK game ansG_in gq p.1 ∧ Inv fuel' p.2)
    (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (q_rem fuel : ℕ)
    (snap : RAMSnapshot r) (hSh : shortIn oa)
    (hP : IsQueryBoundP (simSum oa) (flatHybPrefPredSum w ℓ Pt G_in) q_rem)
    (hInv : Inv fuel snap) :
    IsQueryBoundP (simOut (HL.loop oa fuel snap >>= cont)) P_out q_rem :=
  prefixQB_loop (ansG_in := ansG_in) (n_in := n_in) (qPredIn := qPredIn) O
    (fun st : ℕ × RAMSnapshot r => Inv st.1 st.2)
    (fun oa' st => HL.loop oa' st.1 st.2 >>= cont)
    (fun b st _ => by rw [HL.hPure, pure_bind]; exact hFinP st.2 b)
    (fun u mx st => by rw [HL.hUnif, bind_assoc])
    (fun hq mx st => by rw [HL.hHyb, bind_assoc])
    (fun gq mx q' ⟨fuel, snap⟩ hSt hSh' hP' ih => by
      cases fuel with
      | zero =>
          rw [HL.hZero, pure_bind]
          exact isQueryBoundP_mono_nat (hFinP snap cAOut.defaultVal) (Nat.zero_le _)
      | succ fuel' =>
          simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh'
          obtain ⟨hqP, hgqFit, hShNext⟩ := hSh'
          rw [HL.hSucc, bind_assoc, simulateQ_bind]
          refine isQueryBoundP_bind_zero_left_c (O.hLiftZero _) fun p hp => ?_
          obtain ⟨⟨hLen, hSig⟩, hInv'⟩ := hStep fuel' snap hSt gq hqP hgqFit p (O.hLiftSupp _ hp)
          have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
          exact ih _ q' (fuel', p.2) hInv' (hShNext _ hShAns) (prefixQB_gq_next hP' hShAns))
    oa q_rem (fuel, snap) hInv hSh hP
private theorem prefixQB_stage1
    {O : PrefOut w ℓ Pt spec_ph spec_out ansPh ansOut P_out liftPh}
    {r : ℕ} {initP handleP finishP : RAMProgram r} {tInit tFin : ℕ} {tStep : G_in.Domain → ℕ}
    {game : _root_.MainSecurity.GameWireCodec G_in} {cAOut : _root_.MainSecurity.WireCodec Bool}
    {cOut : _root_.MainSecurity.WireCodec Bool} {initSnap : RAMSnapshot r} {initBits : List Bool}
    (HL : HandleLoopOps O handleP tStep game cAOut)
    {Inv : ℕ → RAMSnapshot r → Prop} {qFuel q_sub : ℕ}
    (hInit : ∀ p₀, p₀ ∈ support (simPh (evPh initP tInit initSnap initBits)) → Inv qFuel p₀.2)
    (hStep : ∀ fuel' snap, Inv (fuel' + 1) snap → ∀ gq : G_in.Domain, qPredIn gq →
      (BitCodec.encode gq).length ≤ n_in → ∀ p,
      p ∈ support (simPh (evPh handleP (tStep gq) snap (game.encQ gq))) →
      gqAnsOK game ansG_in gq p.1 ∧ Inv fuel' p.2)
    {oa : List Bool → OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool}
    (hSh : ∀ b, shortIn (oa b))
    (hSubPref : ∀ b, IsQueryBoundP (simSum (oa b)) (flatHybPrefPredSum w ℓ Pt G_in) q_sub) :
    IsQueryBoundP (simOut
      (liftPh (evPh initP tInit initSnap initBits) >>= fun p₀ =>
        HL.loop (oa p₀.1) qFuel p₀.2 >>= fun (b, snap) =>
          liftPh (evPh finishP tFin snap (cAOut.encode b)) >>= fun p =>
            pure (cOut.decodeOut p.1))) P_out q_sub := by
  rw [simulateQ_bind]
  refine isQueryBoundP_bind_zero_left_c (O.hLiftZero _) fun p₀ hp₀ =>
    prefixQB_handle HL
      (fun _ _ => by rw [simulateQ_bind]; exact isQueryBoundP_bind_pure_zero _ (O.hLiftZero _))
      hStep (oa p₀.1) q_sub qFuel p₀.2 (hSh p₀.1) (hSubPref p₀.1) (hInit p₀ (O.hLiftSupp _ hp₀))
private theorem prefixQB_stage2
    {O : PrefOut w ℓ Pt spec_ph spec_out ansPh ansOut P_out liftPh}
    {r : ℕ} {initP handlePreP resumeP handlePostP chDoneP finishP : RAMProgram r}
    {tInit tRes tCD tFin : ℕ} {tPre tPost : G_in.Domain → ℕ}
    {game : _root_.MainSecurity.GameWireCodec G_in} {cAOut : _root_.MainSecurity.WireCodec Bool}
    {cOut : _root_.MainSecurity.WireCodec Bool} {initSnap : RAMSnapshot r}
    {initBits in2Bits : List Bool}
    (stage1 : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool → ℕ → RAMSnapshot r →
      OracleComp (unifSpec + spec_out) Bool)
    (HL : HandleLoopOps O handlePostP tPost game cAOut) (postFuel : ℕ → ℕ)
    (hS1Pure : ∀ b fuel snap, stage1 (pure b) fuel snap =
      liftPh (evPh chDoneP tCD snap (cAOut.encode b)) >>= fun p =>
        liftPh (evPh finishP tFin p.2 (cAOut.encode b ++ in2Bits)) >>=
          fun (outBits, _) => pure (cOut.decodeOut outBits))
    (hS1Unif : ∀ u mx fuel snap,
      stage1 (liftM (qIn (.inl u)) >>= mx) fuel snap =
        liftM (qOut (.inl u)) >>= fun r => stage1 (mx r) fuel snap)
    (hS1Hyb : ∀ (hq : (HybS0 w ℓ Pt).Domain) mx fuel snap,
      stage1 (liftM (qIn (.inr (.inl hq))) >>= mx) fuel snap =
        liftM (qOut (.inr (O.embH hq))) >>= fun a => stage1 (mx (O.hRange hq ▸ a)) fuel snap)
    (hS1Zero : ∀ gq mx snap,
      stage1 (liftM (qIn (.inr (.inr gq))) >>= mx) 0 snap = stage1 (pure cAOut.defaultVal) 0 snap)
    (hS1Succ : ∀ gq mx fuel' snap,
      stage1 (liftM (qIn (.inr (.inr gq))) >>= mx) (fuel' + 1) snap =
        liftPh (evPh handlePreP (tPre gq) snap (game.encQ gq)) >>= fun p =>
          match p.1 with
          | true :: _ =>
              liftPh (evPh resumeP tRes p.2 in2Bits) >>= fun p₂ =>
                HL.loop (mx (game.decR gq p₂.1)) (postFuel fuel') p₂.2 >>= fun (b, s) =>
                  liftPh (evPh finishP tFin s (cAOut.encode b ++ in2Bits)) >>=
                    fun (outBits, _) => pure (cOut.decodeOut outBits)
          | rest => stage1 (mx (game.decR gq rest.tail)) fuel' p.2)
    {InvPre InvPost : ℕ → RAMSnapshot r → Prop} {qFuel₁ q_sub : ℕ}
    (hInit : ∀ p₀, p₀ ∈ support (simPh (evPh initP tInit initSnap initBits)) → InvPre qFuel₁ p₀.2)
    (hPre : ∀ fuel' snap, InvPre (fuel' + 1) snap → ∀ gq : G_in.Domain, qPredIn gq →
      (BitCodec.encode gq).length ≤ n_in → ∀ p,
      p ∈ support (simPh (evPh handlePreP (tPre gq) snap (game.encQ gq))) →
      match p.1 with
      | true :: _ =>
          ∀ p₂, p₂ ∈ support (simPh (evPh resumeP tRes p.2 in2Bits)) →
            gqAnsOK game ansG_in gq p₂.1 ∧ InvPost (postFuel fuel') p₂.2
      | rest => gqAnsOK game ansG_in gq rest.tail ∧ InvPre fuel' p.2)
    (hPost : ∀ fuel' snap, InvPost (fuel' + 1) snap → ∀ gq : G_in.Domain, qPredIn gq →
      (BitCodec.encode gq).length ≤ n_in → ∀ p,
      p ∈ support (simPh (evPh handlePostP (tPost gq) snap (game.encQ gq))) →
      gqAnsOK game ansG_in gq p.1 ∧ InvPost fuel' p.2)
    {oa : List Bool → OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool}
    (hSh : ∀ b, shortIn (oa b))
    (hSubPref : ∀ b, IsQueryBoundP (simSum (oa b)) (flatHybPrefPredSum w ℓ Pt G_in) q_sub) :
    IsQueryBoundP (simOut
      (liftPh (evPh initP tInit initSnap initBits) >>= fun p₀ => stage1 (oa p₀.1) qFuel₁ p₀.2))
      P_out q_sub := by
  have hFinP (snap : RAMSnapshot r) (b : Bool) :
      IsQueryBoundP (simOut (liftPh (evPh finishP tFin snap (cAOut.encode b ++ in2Bits)) >>=
        fun (outBits, _) => pure (cOut.decodeOut outBits))) P_out 0 := by
    rw [simulateQ_bind]; exact isQueryBoundP_bind_pure_zero _ (O.hLiftZero _)
  have hPure0 (b : Bool) (fuel : ℕ) (snap : RAMSnapshot r) :
      IsQueryBoundP (simOut (stage1 (pure b) fuel snap)) P_out 0 := by
    rw [hS1Pure, simulateQ_bind]
    exact isQueryBoundP_bind_zero_left_c (O.hLiftZero _) fun p _ => hFinP p.2 b
  rw [simulateQ_bind]
  refine isQueryBoundP_bind_zero_left_c (O.hLiftZero _) fun p₀ hp₀ =>
    prefixQB_loop (ansG_in := ansG_in) (n_in := n_in) (qPredIn := qPredIn) O
      (fun st : ℕ × RAMSnapshot r => InvPre st.1 st.2) (fun oa' st => stage1 oa' st.1 st.2)
      (fun b st _ => hPure0 b st.1 st.2) (fun u mx st => hS1Unif u mx st.1 st.2)
      (fun hq mx st => hS1Hyb hq mx st.1 st.2)
      (fun gq mx q' ⟨fuel, snap⟩ hSt hSh' hP' ih => by
        cases fuel with
        | zero => rw [hS1Zero]; exact isQueryBoundP_mono_nat (hPure0 _ 0 snap) (Nat.zero_le _)
        | succ fuel' =>
            simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh'
            obtain ⟨hqP, hgqFit, hShNext⟩ := hSh'; rw [hS1Succ, simulateQ_bind]
            refine isQueryBoundP_bind_zero_left_c (O.hLiftZero _) fun p hp => ?_
            have hPPost := hPre fuel' snap hSt gq hqP hgqFit p (O.hLiftSupp _ hp)
            match hOut : p.1 with
            | true :: _ =>
                simp only [hOut] at hPPost ⊢; rw [simulateQ_bind]
                refine isQueryBoundP_bind_zero_left_c (O.hLiftZero _) fun p₂ hp₂ => ?_
                obtain ⟨⟨hLen2, hSig2⟩, hInvPost⟩ := hPPost p₂ (O.hLiftSupp _ hp₂)
                have hS := shortAnsAt_of_pair_encode_append hLen2 hSig2
                exact prefixQB_handle HL hFinP hPost (mx _) q' (postFuel fuel') p₂.2
                  (hShNext _ hS) (prefixQB_gq_next hP' hS) hInvPost
            | [] | false :: _ =>
                simp only [hOut, List.tail_nil, List.tail_cons] at hPPost ⊢
                have hS := shortAnsAt_of_pair_encode_append hPPost.1.1 hPPost.1.2
                exact ih _ q' (fuel', p.2) hPPost.2 (hShNext _ hS) (prefixQB_gq_next hP' hS))
      (oa p₀.1) q_sub (qFuel₁, p₀.2) (hInit p₀ (O.hLiftSupp _ hp₀)) (hSh p₀.1) (hSubPref p₀.1)
end WithPrefOut

end PrefixQBLoops

private theorem isQueryBoundP_cls0_of_pref_and_chain_gen {ι₀ ι : Type}
    {S₀ : OracleSpec.{0, 0} ι₀} {spec : OracleSpec.{0, 0} ι}
    [BitCodec S₀.Domain] [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ans : spec.Domain → ℕ} {w qWordsMax : ℕ}
    (s0Of : spec.Domain → Option S₀.Domain) (cls0 : spec.Domain → Bool)
    (P_pref : (unifSpec + specAnsAt spec ans).Domain → Prop) [DecidablePred P_pref]
    (hSplit : ∀ q : (unifSpec + specAnsAt spec ans).Domain,
      (liftPred cls0 q = true →
        P_pref q ∨ (match q with | .inl _ => false | .inr s => (s0Of s).isSome) = true) ∧
      (P_pref q → (match q with | .inl _ => false | .inr s => (s0Of s).isSome) = false))
    {α : Type} {qPref qChain wEx : ℕ} {t : OracleComp (unifSpec + specAnsAt spec ans) α}
    (hPref : IsQueryBoundP t P_pref qPref)
    (hChain : AmbPrimWords s0Of ans w qWordsMax t qChain wEx) :
    IsQueryBoundP t (fun q => liftPred cls0 q = true) (qPref + qChain) := by
  induction t using OracleComp.inductionOn generalizing qPref qChain wEx with
  | pure _ => simp
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hPref ⊢
      simp only [AmbPrimWords, OracleComp.construct_query_bind] at hChain
      have ⟨hOr, hDisj⟩ := hSplit q
      have hNonChain : (liftPred cls0 q = true → P_pref q) →
          (∀ a, AmbPrimWords s0Of ans w qWordsMax (mx a) qChain wEx) →
          (¬liftPred cls0 q = true ∨ 0 < qPref + qChain) ∧
          ∀ a, IsQueryBoundP (mx a) (fun q => liftPred cls0 q = true)
            (if liftPred cls0 q = true then qPref + qChain - 1 else qPref + qChain) := fun hOr' hCh => by
        by_cases hC0 : liftPred cls0 q = true
        · have hP := hOr' hC0; have hPos : 0 < qPref := hPref.1.resolve_left (not_not.2 hP)
          refine ⟨Or.inr (by omega), fun a => by
            simp only [hC0, ↓reduceIte, show qPref + qChain - 1 = (qPref - 1) + qChain by omega]
            exact ih a (by simpa [hP] using hPref.2 a) (hCh a)⟩
        · refine ⟨Or.inl hC0, fun a => by
            simp only [hC0]; have hP' := hPref.2 a; split_ifs at hP'
            · exact ih a (isQueryBoundP_mono_nat hP' (Nat.sub_le _ _)) (hCh a)
            · exact ih a hP' (hCh a)⟩
      rcases q with u | s
      · exact hNonChain (fun hC0 => (hOr hC0).resolve_right (by simp)) (by simpa [AmbPrimWords] using hChain)
      · cases hs : s0Of s with
        | none =>
            exact hNonChain (fun hC0 => (hOr hC0).resolve_right (by simp [hs]))
              (by simpa [AmbPrimWords, hs] using hChain)
        | some _ =>
            simp only [hs] at hChain; obtain ⟨hq0, _, _, hCont⟩ := hChain
            have hNP : ¬ P_pref (.inr s) := fun hp => by have := hDisj hp; simp [hs] at this
            by_cases hC0 : liftPred cls0 (.inr s) = true
            · refine ⟨Or.inr (by omega), fun a => by
                simp only [hC0, ↓reduceIte, show qPref + qChain - 1 = qPref + (qChain - 1) by omega]
                exact ih a (by simpa [hNP] using hPref.2 a) (hCont a)⟩
            · refine ⟨Or.inl hC0, fun a => by
                simp only [hC0]
                exact isQueryBoundP_mono_nat (ih a (by simpa [hNP] using hPref.2 a) (hCont a))
                  (Nat.add_le_add_left (Nat.sub_le _ _) _)⟩

section JointLeafClosers
variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  {ℓ w T_linked T_H D_linked D_H q_prim c_H : ℕ}
  (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
  (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
  (hSpqr : SpqrOutBounded MP.P)
  {Y Ctx : Type} {oa_ram : ProbComp Y} {oa_ctx : ProbComp Ctx}
  (J : ProbComp (Y × Ctx)) (hJ1 : Prod.fst <$> J =ᵈ oa_ram) (hJ2 : Prod.snd <$> J =ᵈ oa_ctx)
include hPt hP hSpqr hJ1 hJ2
private theorem flat_mprimOracleLeaf_close {q_chal q_chal_max : ℕ}
    {ιW : Type} {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bChal : W_leaf.Domain → ℕ}
    {prolComp : OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) Ctx}
    (hProlSim : simulateQ (simPrimAdv (hybImpl (w := w) MP) W_leaf) prolComp =
      (liftM oa_ctx : OracleComp (unifSpec + W_leaf) Ctx))
    {G_ctx : Ctx → OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) Bool}
    {D_ram : Y → OracleComp (unifSpec + W_leaf) Bool}
    (hLeafEq : ∀ p ∈ support J, eqOnAnsAt (spec := W_leaf) bChal
      (simulateQ (simPrimAdv (hybImpl (w := w) MP) W_leaf) (G_ctx p.2)) (D_ram p.1))
    {g' : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + W_leaf)) Bool}
    (hQChal : IsQueryBoundP (g' ()) (fun q => q matches .inr (.inr _)) q_chal)
    (hQPrim : IsQueryBoundP (g' ()) (fun q => q matches .inr (.inl _)) q_prim)
    (hTgt : TargetRAMWithin (MPrimGA ℓ Pt + W_leaf) w 0
      (ansBudgetSum (mprimAnsBudget ℓ) bChal) T_linked (q_chal + q_prim) D_linked g')
    (hEqG : eqOnAnsAt (spec := MPrimGA ℓ Pt + W_leaf) (ansBudgetSum (mprimAllCapBudget ℓ) bChal)
      (g' ()) (simulateQ (hybToMPrimAdv w ℓ Pt W_leaf) (prolComp >>= G_ctx)))
    (hqChalMax : q_chal ≤ q_chal_max) (hT : T_linked ≤ T_H) (hQ : q_prim ≤ c_H)
    (hD : D_linked ≤ D_H) :
    ∃ B_ram : OracleComp (unifSpec + W_leaf) Bool,
      IsQueryBoundP B_ram (fun q => q matches .inr _) q_chal_max ∧
      SessMPrimOracleAdvRAMWithin ℓ Pt W_leaf bChal MP w T_H D_H q_chal_max c_H B_ram ∧
      deqOnAnsAt (spec := W_leaf) bChal (prefixAdvAvg oa_ram D_ram) B_ram := by
  let B_ram := simulateQ (simMPrimAdv ℓ Pt MP W_leaf) (g' ())
  have hQChal' := isQueryBoundP_mono_nat hQChal hqChalMax
  have hQPrim' := isQueryBoundP_mono_nat hQPrim hQ
  have hEqB : eqOnAnsAt (spec := W_leaf) bChal B_ram
      (prefixAdvAvg oa_ctx fun o =>
        simulateQ (simPrimAdv (hybImpl (w := w) MP) W_leaf) (G_ctx o)) := by
    have h1 := simMPrimAdv_eqOnAnsAt_of_allCap hPt MP hP hSpqr W_leaf bChal hEqG
    rw [simMPrimAdv_hybToMPrimAdv w ℓ MP W_leaf] at h1
    simpa only [B_ram, prefixAdvAvg, simulateQ_bind, hProlSim] using h1
  refine ⟨B_ram, ?_,
    ⟨g', isQueryBoundP_mono_pred hQChal' (by rintro (_ | (_ | _)) h <;> simp at h ⊢) le_rfl,
      isQueryBoundP_mono_pred hQPrim' (by rintro (_ | (_ | _)) h <;> simp at h ⊢) le_rfl,
      targetRAMWithin_mono hTgt hT (Nat.add_le_add hqChalMax hQ) hD, rfl⟩,
    (deqOnAnsAt_prefixAdvAvg_of_joint J hJ1 hJ2 D_ram _ fun p hp =>
      (deqOnAnsAt.of_eqOnAnsAt (hLeafEq p hp)).symm).trans
      (deqOnAnsAt.of_eqOnAnsAt hEqB).symm⟩
  dsimp only [B_ram]; rw [simMPrimAdv_eq_simPrimAdv]
  exact isQueryBoundP_mono_pred (Session.BankedSessionChain.isQueryBoundP_simPrimAdv_inr
    (fun q : (MPrimGA ℓ Pt).Domain => match q with
      | .inl p => primImpl MP.P p | .inr p => (mpSArgs MP).impl p)
    (isQueryBoundP_mono_pred hQChal' (by rintro (_ | (_ | _)) h <;> simp at h ⊢) le_rfl))
    (by rintro (_ | _) h <;> simp at h ⊢) le_rfl
private theorem flat_mprimCoinLeaf_close
    {prolComp : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + HybS0 w ℓ Pt) Ctx}
    (hProlSim : ∀ rc, simulateQ (simPrimCoin (hybImpl (w := w) MP)) (prolComp rc) = oa_ctx)
    {G_coin : Ctx → (BitVec 256 × BitVec 256) → OracleComp (unifSpec + HybS0 w ℓ Pt) Bool}
    {D_ram : Y → PRGAdversary (BitVec 256 × BitVec 256)}
    (hCoinEq : ∀ p ∈ support J, ∀ rc : BitVec 256 × BitVec 256,
      simulateQ (simPrimCoin (hybImpl (w := w) MP)) (G_coin p.2 rc) = D_ram p.1 rc)
    {g' : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + MPrimGA ℓ Pt) Bool}
    (hQPrim : ∀ rc, IsQueryBoundP (g' rc) (fun q => q.isRight = true) q_prim)
    (hTgt : TargetRAMWithin (MPrimGA ℓ Pt) w sessionWireMin
      (mprimAnsBudget ℓ) T_linked q_prim D_linked g')
    (hEqG : ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
      eqOnAnsAt (spec := MPrimGA ℓ Pt) (mprimAllCapBudget ℓ) (g' rc)
        (simulateQ (hybToMPrimCoin w ℓ Pt) (prolComp rc >>= fun o => G_coin o rc)))
    (hT : T_linked ≤ T_H) (hQ : q_prim ≤ c_H) (hD : D_linked ≤ D_H) :
    ∃ B_ram : PRGAdversary (BitVec 256 × BitVec 256),
      SessMPrimPrgAdvRAMWithin ℓ Pt MP w T_H D_H c_H B_ram ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        prefixPrgAvg oa_ram D_ram rc =ᵈ B_ram rc := by
  let B_ram : PRGAdversary (BitVec 256 × BitVec 256) :=
    fun rc => simulateQ (simMPrimCoin ℓ Pt MP) (g' rc)
  refine ⟨B_ram,
    ⟨g', fun rc => isQueryBoundP_mono_nat (hQPrim rc) hQ,
      targetRAMWithin_mono hTgt hT hQ hD, fun _ _ => rfl⟩,
    fun rc hrc => ?_⟩
  have hEqCoin : B_ram rc =
      (oa_ctx >>= fun o => simulateQ (simPrimCoin (hybImpl (w := w) MP)) (G_coin o rc)) := by
    have h1 := simMPrimCoin_eq_of_eqOnAnsAt_allCap hPt MP hP hSpqr (hEqG rc hrc)
    rw [simMPrimCoin_hybToMPrimCoin w ℓ MP, simulateQ_bind, hProlSim rc] at h1; exact h1
  rw [hEqCoin]
  exact deq_bind_of_joint J hJ1 hJ2 (fun y => D_ram y rc)
    (fun o => simulateQ (simPrimCoin (hybImpl (w := w) MP)) (G_coin o rc))
    fun p hp => by rw [hCoinEq p hp rc]
end JointLeafClosers

end PrefixQBAndJointClosers

/-! ## §2. Abstract `FlatSessBaseEnv` & Branch-Unified Chain Nodes -/

section FlatChainEngine
abbrev simHybSum (w ℓ : ℕ) (Pt : Type) [BitCodec Pt] {ιG : Type}
    (G : OracleSpec.{0, 0} ιG) [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansG : G.Domain → ℕ) {α : Type} (X : OracleComp (unifSpec + (HybS0 w ℓ Pt + G)) α) :=
  simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G) (ansBudgetSum (hybS0CapBudget w ℓ) ansG)) X
abbrev noChainPredSum (w ℓ : ℕ) (Pt : Type) {ιG : Type} (G : OracleSpec.{0, 0} ιG) :
    (unifSpec + (HybS0 w ℓ Pt + G)).Domain → Prop :=
  fun q' => liftPred (fun d' : (HybS0 w ℓ Pt + G).Domain =>
    match d' with | .inl (.inr _) => true | _ => false) q' = true

section BaseEnvDef
abbrev simHybCoin (w ℓ : ℕ) (Pt : Type) [BitCodec Pt] {α : Type}
    (X : OracleComp (unifSpec + HybS0 w ℓ Pt) α) :=
  simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) X
/-- Abstract Bank-`0..3` flat prologue + Stage-2 coroutine environment shared by both Model
composition (`A → R_pref → Session`) and CLI (`A → R_adapt → R_pref → Session`). -/
structure FlatSessBaseEnv
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (MP : ModelPrimBundle ℓ Pt) {w n qep q qInst T_ki D_base c_pref : ℕ} {St : Type}
    (oa_ram : ProbComp (PrefixCtx × St)) (A_sm_ram : PrefixCtx × St → SessAdv ℓ) where
  hLawPt : LawfulBitCodec Pt
  kPt : ℕ
  hkPt : kPt ≤ 512
  hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt
  hP : CryptoWellFormedPrimitivesδ MP.P
  hSpqr : SpqrOutBounded MP.P
  hWin : RAMWordWindow w
  hℓ : ℓ < 10 ^ 6
  hqInst : q ≤ qInst
  hq32 : 2 * (q + 1) + 25002 < 2 ^ 32
  hnMin : sessionWireMin ≤ n
  hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) (sessionIOBound ℓ qep n)
  hBaseAq : ∀ y ∈ support oa_ram, MakesAtMostQueries (A_sm_ram y) q
  hBaseFit : ∀ y ∈ support oa_ram, MainSecurity.AllGameQueriesFit (sessionIOBound ℓ qep n) (A_sm_ram y)
  r_base : ℕ
  hr_base : r_base + 4096 < immCapC
  Ctx : Type
  ctxOf : Ctx → PrefixCtx
  dfltCtx : Ctx
  initP0 : Ctx → (ℕ → ℕ) → (Fin r_base → ℕ) → Prop
  hInitP0_pres : ∀ (o : Ctx) {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_base → ℕ}, initP0 o m₁ r₁ →
    (∀ a, IsSavedMemBelow w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) 0 a → m₂ a = m₁ a) →
    (∀ k, r₂ k = r₁ k) → initP0 o m₂ r₂
  hInitP0_ctx : ∀ (o : Ctx) (m : ℕ → ℕ) (r : Fin r_base → ℕ), initP0 o m r →
    unpackWords w m (ctxSlotAddr w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))) 768 =
      BitCodec.encode (ctxOf o)
  (baseSkel_adv baseSkel_coin : SubSkel r_base)
  (baseCodeLenMax prolCodeLenMax baseInstrBits prolInstrBits : ℕ)
  hBaseCallers_adv : baseSkel_adv.numCallers ≤ 1
  hBaseCallers_coin : baseSkel_coin.numCallers ≤ 1
  hBaseCodeLen_adv : baseSkel_adv.codeLen ≤ baseCodeLenMax
  hBaseCodeLen_coin : baseSkel_coin.codeLen ≤ baseCodeLenMax
  hCodeLenTotal : prolCodeLenMax + baseCodeLenMax < 3 * 2 ^ 193
  hBaseInstr_adv : baseSkel_adv.instrBitsBound ≤ baseInstrBits
  hBaseInstr_coin : baseSkel_coin.instrBitsBound ≤ baseInstrBits
  hDescBase : natFieldBits r_base + prolInstrBits + baseInstrBits ≤ D_base
  baseSub_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW) [BitCodec W_leaf.Domain]
    [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)] (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    AdvSubWhere (G := SessG ℓ) (hybAmbEnv_adv w ℓ Pt W_leaf bChal)
      (fun _ => sessionGameAnsBound ℓ qep n) (sessionIOBound ℓ qep n) (fun _ => True)
      Unit r_base w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) (initP0 o) 0
  baseSub_coin : ∀ o : Ctx,
    AdvSubWhere (G := SessG ℓ) (hybCoinTopEnv w ℓ Pt).AE
      (fun _ => sessionGameAnsBound ℓ qep n) (sessionIOBound ℓ qep n) (fun _ => True)
      Unit r_base w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) (initP0 o) 0
  hBaseMatch_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW) [BitCodec W_leaf.Domain]
    [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)] (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    SubMatchesSkel baseSkel_adv (baseSub_adv W_leaf bChal o)
  hBaseMatch_coin : ∀ o : Ctx, SubMatchesSkel baseSkel_coin (baseSub_coin o)
  hBaseAIn_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW) [BitCodec W_leaf.Domain]
    [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)] (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    (baseSub_adv W_leaf bChal o).aInLen = 0
  hBaseAIn_coin : ∀ o : Ctx, (baseSub_coin o).aInLen = 0
  baseTime : Ctx → ℕ
  hBaseTime_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW) [BitCodec W_leaf.Domain]
    [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)] (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    (baseSub_adv W_leaf bChal o).timeBudget ≤ baseTime o
  hBaseTime_coin : ∀ o : Ctx, (baseSub_coin o).timeBudget ≤ baseTime o
  stage2PrefBound : Ctx → ℕ → Prop
  hBasePref_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW) [BitCodec W_leaf.Domain]
    [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)] (bChal : W_leaf.Domain → ℕ) (o : Ctx) (q_sub : ℕ),
    stage2PrefBound o q_sub →
    IsQueryBoundP (simHybSum w ℓ Pt (SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n)
      ((baseSub_adv W_leaf bChal o).comp ())) (flatHybPrefPredSum w ℓ Pt (SessG ℓ)) q_sub
  hBasePref_coin : ∀ (o : Ctx) (q_sub : ℕ), stage2PrefBound o q_sub →
    IsQueryBoundP (simHybSum w ℓ Pt (SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n)
      ((baseSub_coin o).comp ())) (flatHybPrefPredSum w ℓ Pt (SessG ℓ)) q_sub
  hBaseNoChain_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW) [BitCodec W_leaf.Domain]
    [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)] (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    IsQueryBoundP (simHybSum w ℓ Pt (SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n)
      ((baseSub_adv W_leaf bChal o).comp ())) (noChainPredSum w ℓ Pt (SessG ℓ)) 0
  hBaseNoChain_coin : ∀ (o : Ctx),
    IsQueryBoundP (simHybSum w ℓ Pt (SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n)
      ((baseSub_coin o).comp ())) (noChainPredSum w ℓ Pt (SessG ℓ)) 0
  Q_P_tot : ℕ
  hQP_le_cPref : Q_P_tot ≤ c_pref
  hQP_le_Tki : Q_P_tot ≤ T_ki
  prol_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW) [BitCodec W_leaf.Domain]
    [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)] (bChal : W_leaf.Domain → ℕ)
    (d : ℕ) (_hd : d ≤ 8) (callerBase : ℕ) (_hCB : callerBase ≤ 58) (_chainExtraTime : ℕ),
    TopPrologue (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
      .twoSum clsPredTwoSum Unit Ctx 0 r_base w
      (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) d initP0 false
  prol_coin : ∀ (d : ℕ) (_hd : d ≤ 8) (callerBase : ℕ) (_hCB : callerBase ≤ 58) (_chainExtraTime : ℕ),
    TopPrologue (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) .one clsPredOne (BitVec 256 × BitVec 256)
      Ctx 512 r_base w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) d initP0 true
  hProl_adv_props : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW) [BitCodec W_leaf.Domain]
    [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)] (bChal : W_leaf.Domain → ℕ)
    d hd callerBase hCB chainExtraTime,
    let P := prol_adv W_leaf bChal d hd callerBase hCB chainExtraTime
    P.numCallers = 1 ∧ P.callerBase = callerBase ∧ P.codeLen ≤ prolCodeLenMax ∧
      P.instrBitsBound ≤ prolInstrBits ∧ (∀ o, baseTime o + chainExtraTime ≤ P.subTime o) ∧
      P.totalBudget + 18 * Q_P_tot + 16 ≤
        T_ki + q * (84 * (sessionIOBound ℓ qep n + 1) + 1600) + chainExtraTime + 1000
  hProl_coin_props : ∀ d hd callerBase hCB chainExtraTime,
    let P := prol_coin d hd callerBase hCB chainExtraTime
    P.numCallers = 1 ∧ P.callerBase = callerBase ∧ P.codeLen ≤ prolCodeLenMax ∧
      P.instrBitsBound ≤ prolInstrBits ∧ (∀ o, baseTime o + chainExtraTime ≤ P.subTime o) ∧
      P.totalBudget + 18 * Q_P_tot + 16 ≤
        T_ki + q * (84 * (sessionIOBound ℓ qep n + 1) + 1600) + chainExtraTime + 1000
  hProl_adv_noChal : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW) [BitCodec W_leaf.Domain]
    [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)] (bChal : W_leaf.Domain → ℕ)
    d hd callerBase hCB chainExtraTime,
    IsQueryBoundP (simHybSum w ℓ Pt W_leaf bChal
      ((prol_adv W_leaf bChal d hd callerBase hCB chainExtraTime).comp ()))
      (fun q' => liftPred (clsPredTwoSum 1) q' = true) 0
  hProl_adv_noChain : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW) [BitCodec W_leaf.Domain]
    [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)] (bChal : W_leaf.Domain → ℕ)
    d hd callerBase hCB chainExtraTime,
    IsQueryBoundP (simHybSum w ℓ Pt W_leaf bChal
      ((prol_adv W_leaf bChal d hd callerBase hCB chainExtraTime).comp ()))
      (noChainPredSum w ℓ Pt W_leaf) 0
  hProl_coin_noChain : ∀ d hd callerBase hCB chainExtraTime rc,
    IsQueryBoundP (simHybCoin w ℓ Pt ((prol_coin d hd callerBase hCB chainExtraTime).comp rc))
      (fun q' => liftPred (fun d' : (HybS0 w ℓ Pt).Domain => match d' with | .inr _ => true | _ => false) q' = true) 0
  hProl_adv_pref : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW) [BitCodec W_leaf.Domain]
    [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)] (bChal : W_leaf.Domain → ℕ)
    d hd callerBase hCB chainExtraTime (K : Ctx → OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) Bool),
    (∀ o q_sub, stage2PrefBound o q_sub →
      IsQueryBoundP (simHybSum w ℓ Pt W_leaf bChal (K o)) (flatHybPrefPredSum w ℓ Pt W_leaf) q_sub) →
    IsQueryBoundP (simHybSum w ℓ Pt W_leaf bChal
      ((prol_adv W_leaf bChal d hd callerBase hCB chainExtraTime).comp () >>= K))
      (flatHybPrefPredSum w ℓ Pt W_leaf) Q_P_tot
  hProl_coin_pref : ∀ d hd callerBase hCB chainExtraTime (K : Ctx → OracleComp (unifSpec + HybS0 w ℓ Pt) Bool),
    (∀ o q_sub, stage2PrefBound o q_sub →
      IsQueryBoundP (simHybCoin w ℓ Pt (K o)) (flatHybPrefPredCoin w ℓ Pt) q_sub) →
    ∀ rc, IsQueryBoundP (simHybCoin w ℓ Pt ((prol_coin d hd callerBase hCB chainExtraTime).comp rc >>= K))
      (flatHybPrefPredCoin w ℓ Pt) Q_P_tot
  oa_ctx : ProbComp Ctx
  J : ProbComp ((PrefixCtx × St) × Ctx)
  hJ1 : Prod.fst <$> J =ᵈ oa_ram
  hJ2 : Prod.snd <$> J =ᵈ oa_ctx
  hJ_ctx : ∀ p ∈ support J, ctxOf p.2 = p.1.1
  hProlSim_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW) [BitCodec W_leaf.Domain]
    [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)] (bChal : W_leaf.Domain → ℕ)
    d hd callerBase hCB chainExtraTime,
    simulateQ (simPrimAdv (hybImpl (w := w) MP) W_leaf)
      ((prol_adv W_leaf bChal d hd callerBase hCB chainExtraTime).comp ()) =
    (liftM oa_ctx : OracleComp (unifSpec + W_leaf) Ctx)
  hProlSim_coin : ∀ d hd callerBase hCB chainExtraTime rc,
    simulateQ (simPrimCoin (hybImpl (w := w) MP))
      ((prol_coin d hd callerBase hCB chainExtraTime).comp rc) = oa_ctx
  hStage2Eq_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW) [BitCodec W_leaf.Domain]
    [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)] (bChal : W_leaf.Domain → ℕ) p, p ∈ support J →
    eqOnAnsAt (spec := SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n)
      (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessG ℓ))
        ((baseSub_adv W_leaf bChal p.2).comp ())) (A_sm_ram p.1)
  hStage2Eq_coin : ∀ p, p ∈ support J →
    eqOnAnsAt (spec := SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n)
      (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessG ℓ)) ((baseSub_coin p.2).comp ())) (A_sm_ram p.1)
end BaseEnvDef

section WithBaseEnv
variable
  {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_base c_pref : ℕ} {St : Type}
  {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
local notation "BaseE" => FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q)
  (qInst := qInst) (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram
local notation "nIO" => sessionIOBound ℓ qep n
local notation "nAns" => sessionGameAnsBound ℓ qep n
local notation "cSum" => sessionCostSum ℓ qep qInst
local notation "bufLim" => 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3)
local notation "qWords" => flatHybQWordsMax ℓ qep qInst n
local notation "suppHalt" => support_restrictAnsAt_evalRAMPhase_of_halts
@[expose] def chainExtra (q nIO' ℓ c_acc nIOCoeff quadCoeff d : ℕ) : ℕ :=
  154000 * c_acc + nIOCoeff * ((q + 3) * (nIO' + 1)) +
    quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))
private theorem chainExtra_add_step {subT base q nIO' ℓ c_acc c_map nIOc dn qdc dq d : ℕ}
    (h0 : subT ≤ base + chainExtra q nIO' ℓ c_acc nIOc qdc d) :
    subT + 154000 * c_map + dn * ((q + 3) * (nIO' + 1)) +
      dq * (2 ^ 40 * (q + 3) ^ 2) + 2 * 2 ^ 24 * (q + 2) * (ℓ + 1) ≤
    base + chainExtra q nIO' ℓ (c_acc + c_map) (nIOc + dn) (qdc + dq) (d + 1) := by
  unfold chainExtra at h0 ⊢
  exact (chainTime_add_step (by simpa [Nat.add_assoc] using h0)).trans (by omega)
abbrev FlatSessBaseEnv.slotW (_E : BaseE) : ℕ := sessionChainSlotWords w ℓ q nIO
abbrev FlatSessBaseEnv.P_args (_E : BaseE) : SessPrimArgs ℓ Pt := mpSArgs MP
theorem FlatSessBaseEnv.hPtLe (E : BaseE) : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 :=
  fun p => (E.hPtEq p).le.trans E.hkPt
/-- Bundled stage-input wiring shared by `flatChainStep1`/`2` and `flatChainCloseCoin1`/`2`. -/
structure FlatStageIn (E : BaseE) (j : Fin 8) (Arg In : Type) [BitCodec Arg] [BitCodec In]
    (initDepth slotAddr slotBits : ℕ) where
  toIn : E.Ctx → Arg → In
  toInY : PrefixCtx → Arg → In
  hToInEq : ∀ p ∈ support E.J, ∀ x, toIn p.2 x = toInY p.1.1 x
  inMode : StageInMode
  hFits : StageInFits w E.slotW j.val inMode
  hSmall : StageInSmall w E.slotW inMode
  hCodeLe : stageInCodeLen w inMode ≤ 60
  hStepLe : stageInStepBound w inMode ≤ 30000
  hSpec : ∀ (o : E.Ctx) (x : Arg) (c : RAMCfg (linkRegs rChain E.r_base)),
    InitBelow w (E.initP0 o) initDepth c →
    unpackWords w c.data.mem slotAddr slotBits = BitCodec.encode x →
    stageInBits w E.slotW c.data.mem inMode = BitCodec.encode (toIn o x)
  hLen4096 : ∀ (o : E.Ctx) (x : Arg), (BitCodec.encode (toIn o x)).length ≤ 4096

section WithE
variable (E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
  (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram)
private theorem hFits_qPrim {c_chain : ℕ} (hc : c_chain ≤ 3 * cSum) :
    Fits w (E.Q_P_tot + c_chain) ∧ E.Q_P_tot + c_chain ≤ c_pref + sessionPrimCap ℓ qep qInst := by
  obtain ⟨G_geom, hTH_bank, _, _⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hParts := Session.BankedSessionChain.sessionTimeH_ge_parts ℓ qep qInst T_ki n
  have hBankLtPow : bankSz w < 2 ^ w :=
    Nat.pow_lt_pow_right (by decide) (by have := G_geom.hw_lo; omega)
  exact ⟨by have := E.hQP_le_Tki; unfold Fits; omega,
    by unfold sessionPrimCap; have := E.hQP_le_cPref; omega⟩
private structure FlatAmbProps {ιOut : Type} {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (AE : HybAmbEnv w ℓ Pt spec_out ansOut mode clsP) where
  hLiftSupp : AmbEnvLiftSupp AE
  hLiftZero : LiftZeroPred w ℓ Pt AE
  hLiftWords : ∀ {ιW' : Type} {W : OracleSpec.{0, 0} ιW'}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} {bW qP wEx qG : ℕ}
    (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α),
    bW ≤ 512 → 258 + wEx / 2 ≤ qWords →
    SplitQWithin w (sessPrimAllCapBudget ℓ) ansW bW
      (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + W)
        (ansBudgetSum (sessPrimAllCapBudget ℓ) ansW)) X) qP wEx qG →
    AmbPrimWords (hybChainOfSum w ℓ Pt W) (ansBudgetSum (hybS0CapBudget w ℓ) ansW) w qWords
      (simHybSum w ℓ Pt W ansW (AE.liftComp W X)) qP wEx
  hSem : SessAmbAdvSem AE E.P_args.impl (hybImpl (w := w) MP)
private theorem flatAmbProps_adv {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) : FlatAmbProps E (hybAmbEnv_adv w ℓ Pt W_leaf bChal) :=
  ⟨ambEnvLiftSupp_l3Adv (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt) W_leaf
      (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ) bChal,
   fun W _ _ ansW _ X => isQueryBoundP_liftPrimInrAdv_pref_zero W ansW X,
   hybAmbLiftWords_adv w ℓ W_leaf bChal qWords,
   flatHybAdv_sem E.hPtLe MP E.hP E.hSpqr W_leaf bChal⟩
private theorem flatAmbProps_coin : FlatAmbProps E (hybCoinTopEnv w ℓ Pt).AE :=
  ⟨ambEnvLiftSupp_l3Coin (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt)
      (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ),
   fun W _ _ ansW _ X => isQueryBoundP_liftPrimInrAdv_pref_zero W ansW X,
   hybAmbLiftWords_coin w ℓ qWords,
   (flatHybCoin_sem E.hPtLe MP E.hP E.hSpqr).ambSem⟩
/-- Single-branch inductive chain state shared between the `adv` and `coin` branches. -/
structure FlatSessBranch {ιOut : Type} {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (AE : HybAmbEnv w ℓ Pt spec_out ansOut mode clsP)
    {ιG : Type} (G : OracleSpec.{0, 0} ιG)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansG : G.Domain → ℕ) (n_G : ℕ) (qPred : G.Domain → Prop)
    (aIn : Type) [BitCodec aIn] (outInLen d q_game c_acc nIOCoeff quadCoeff extraBits : ℕ)
    (SemEq : OracleComp (unifSpec + G) Bool → OracleComp (unifSpec + G) Bool → Prop)
    (A_sem : PrefixCtx × St → aIn → OracleComp (unifSpec + G) Bool) where
  hd_le : d ≤ 8
  skel : SubSkel E.r_base
  hCallers : skel.numCallers ≤ 1 + 6 * d
  hCodeLen : skel.codeLen ≤ E.baseCodeLenMax + d * stageCodeSlack
  hInstrBits : skel.instrBitsBound ≤ E.baseInstrBits + extraBits
  sub : ∀ o : E.Ctx, AdvSubWhere (G := G) AE ansG n_G qPred aIn E.r_base w E.slotW (E.initP0 o) d
  hMatch : ∀ o : E.Ctx, SubMatchesSkel skel (sub o)
  hInstr_dflt : (sub E.dfltCtx).instrBitsBound ≤ skel.instrBitsBound
  hAIn : ∀ o : E.Ctx, (sub o).aInLen = outInLen
  hTime : ∀ o : E.Ctx, (sub o).timeBudget ≤ E.baseTime o + chainExtra q nIO ℓ c_acc nIOCoeff quadCoeff d
  hPref : ∀ (o : E.Ctx) (q_sub : ℕ), E.stage2PrefBound o q_sub → ∀ a : aIn,
    IsQueryBoundP (simHybSum w ℓ Pt G ansG ((sub o).comp a)) (flatHybPrefPredSum w ℓ Pt G) q_sub
  hAW : ∀ (o : E.Ctx) (a : aIn),
    AmbPrimWords (hybChainOfSum w ℓ Pt G) (ansBudgetSum (hybS0CapBudget w ℓ) ansG) w qWords
      (simHybSum w ℓ Pt G ansG ((sub o).comp a))
      c_acc (64 * c_acc + 4 * d * ((q + 3) * (nIO + 1)))
  hQGame : ∀ (p : (PrefixCtx × St) × E.Ctx), p ∈ support E.J → ∀ a : aIn,
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := G) ansG)
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) G) ((sub p.2).comp a)))
      (fun q' => q'.isRight = true) q_game
  hEq : ∀ (p : (PrefixCtx × St) × E.Ctx), p ∈ support E.J → ∀ a : aIn,
    SemEq (simulateQ (simPrimAdv (hybImpl (w := w) MP) G) ((sub p.2).comp a)) (A_sem p.1 a)
/-- Paired `adv`/`coin` inductive tight-relocation flat chain node at depth `d ≤ 8`. -/
structure FlatSessChainNodeGen
    {ιG : Type} (G : OracleSpec.{0, 0} ιG)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansG : G.Domain → ℕ) (n_G : ℕ) (qPred : G.Domain → Prop)
    (aIn : Type) [BitCodec aIn] (outInLen d q_game c_acc nIOCoeff quadCoeff extraBits : ℕ)
    (SemEq : OracleComp (unifSpec + G) Bool → OracleComp (unifSpec + G) Bool → Prop)
    (A_sem : PrefixCtx × St → aIn → OracleComp (unifSpec + G) Bool) where
  adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ),
    FlatSessBranch E (hybAmbEnv_adv w ℓ Pt W_leaf bChal) G ansG n_G qPred aIn outInLen
      d q_game c_acc nIOCoeff quadCoeff extraBits SemEq A_sem
  coin : FlatSessBranch E (hybCoinTopEnv w ℓ Pt).AE G ansG n_G qPred aIn outInLen
    d q_game c_acc nIOCoeff quadCoeff extraBits SemEq A_sem
abbrev FlatSessChainNode
    {ιG : Type} (G : OracleSpec.{0, 0} ιG) [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansG : G.Domain → ℕ) (n_G : ℕ) (qPred : G.Domain → Prop)
    (aIn : Type) [BitCodec aIn] (outInLen d q_game c_acc nIOCoeff quadCoeff extraBits : ℕ)
    (A_sem : PrefixCtx × St → aIn → OracleComp (unifSpec + G) Bool) :=
  FlatSessChainNodeGen E G ansG n_G qPred aIn outInLen d q_game c_acc nIOCoeff quadCoeff
    extraBits (eqOnAnsAt (spec := G) ansG) A_sem
abbrev FlatSessChainNodeHonest
    {ιG : Type} (G : OracleSpec.{0, 0} ιG) [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansG : G.Domain → ℕ) (n_G : ℕ) (qPred : G.Domain → Prop)
    (aIn : Type) [BitCodec aIn] (outInLen : ℕ)
    (ansPred : (gq : G.Domain) → G.Range gq → Prop)
    (d q_game c_acc nIOCoeff quadCoeff extraBits : ℕ)
    (A_sem : PrefixCtx × St → aIn → OracleComp (unifSpec + G) Bool) :=
  FlatSessChainNodeGen E G ansG n_G qPred aIn outInLen d q_game c_acc nIOCoeff quadCoeff
    extraBits (eqOnHonest G ansG ansPred) A_sem

section WithEImp
variable {E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
  (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram}
  {ιG : Type} {G : OracleSpec.{0, 0} ιG} [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
  {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop} {aIn : Type} [BitCodec aIn]
  {outInLen d q_game c_acc c_acc' nIOCoeff nIOCoeff' quadCoeff quadCoeff' extraBits extraBits' : ℕ}
  {A_sem : PrefixCtx × St → aIn → OracleComp (unifSpec + G) Bool}
private def FlatSessBranch.map {ιOut : Type} {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : HybAmbEnv w ℓ Pt spec_out ansOut mode clsP}
    {SemEq SemEq' : OracleComp (unifSpec + G) Bool → OracleComp (unifSpec + G) Bool → Prop}
    (B : FlatSessBranch E AE G ansG n_G qPred aIn outInLen d q_game c_acc nIOCoeff quadCoeff
      extraBits SemEq A_sem)
    (hc : c_acc ≤ c_acc') (hn : nIOCoeff ≤ nIOCoeff') (hqd : quadCoeff ≤ quadCoeff')
    (he : extraBits ≤ extraBits') (hSem : ∀ {C₁ C₂}, SemEq C₁ C₂ → SemEq' C₁ C₂) :
    FlatSessBranch E AE G ansG n_G qPred aIn outInLen d q_game c_acc' nIOCoeff' quadCoeff'
      extraBits' SemEq' A_sem :=
  { B with
    hInstrBits := le_trans B.hInstrBits (Nat.add_le_add_left he _)
    hTime := fun o => by
      have h0 := B.hTime o; unfold chainExtra at h0 ⊢
      have := Nat.mul_le_mul_left 154000 hc
      have := Nat.mul_le_mul_right ((q + 3) * (nIO + 1)) hn
      have := Nat.mul_le_mul_right (2 ^ 40 * (q + 3) ^ 2) hqd; omega
    hAW := fun o a =>
      ambPrimWords_mono hc (Nat.add_le_add_right (Nat.mul_le_mul_left 64 hc) _) (B.hAW o a)
    hEq := fun p hp a => hSem (B.hEq p hp a) }
def FlatSessChainNode.toHonest
    (N : FlatSessChainNode E G ansG n_G qPred aIn outInLen d q_game c_acc nIOCoeff quadCoeff
      extraBits A_sem) (ansPred : (gq : G.Domain) → G.Range gq → Prop) :
    FlatSessChainNodeHonest E G ansG n_G qPred aIn outInLen ansPred d q_game c_acc nIOCoeff
      quadCoeff extraBits A_sem :=
  ⟨fun W_leaf _ _ bChal =>
      (N.adv W_leaf bChal).map le_rfl le_rfl le_rfl le_rfl (eqOnHonest_of_eqOnAnsAt ansPred),
   N.coin.map le_rfl le_rfl le_rfl le_rfl (eqOnHonest_of_eqOnAnsAt ansPred)⟩
def FlatSessChainNode.mono
    (N : FlatSessChainNode E G ansG n_G qPred aIn outInLen d q_game c_acc nIOCoeff quadCoeff
      extraBits A_sem)
    (hc : c_acc ≤ c_acc') (hn : nIOCoeff ≤ nIOCoeff') (hqd : quadCoeff ≤ quadCoeff')
    (he : extraBits ≤ extraBits') :
    FlatSessChainNode E G ansG n_G qPred aIn outInLen d q_game c_acc' nIOCoeff' quadCoeff'
      extraBits' A_sem :=
  ⟨fun W_leaf _ _ bChal => (N.adv W_leaf bChal).map hc hn hqd he id,
   N.coin.map hc hn hqd he id⟩
end WithEImp

private def mkBaseBranch {ιOut : Type} {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : HybAmbEnv w ℓ Pt spec_out ansOut mode clsP}
    (skel : SubSkel E.r_base) (hCallers : skel.numCallers ≤ 1)
    (hCodeLen : skel.codeLen ≤ E.baseCodeLenMax) (hInstr : skel.instrBitsBound ≤ E.baseInstrBits)
    (sub : ∀ o : E.Ctx, AdvSubWhere (G := SessG ℓ) AE (fun _ => nAns) nIO (fun _ => True)
      Unit E.r_base w E.slotW (E.initP0 o) 0)
    (hMatch : ∀ o, SubMatchesSkel skel (sub o)) (hAIn : ∀ o, (sub o).aInLen = 0)
    (hTime : ∀ o, (sub o).timeBudget ≤ E.baseTime o)
    (hPref : ∀ o q_sub, E.stage2PrefBound o q_sub →
      IsQueryBoundP (simHybSum w ℓ Pt (SessG ℓ) (fun _ => nAns) ((sub o).comp ()))
        (flatHybPrefPredSum w ℓ Pt (SessG ℓ)) q_sub)
    (hNoChain : ∀ o,
      IsQueryBoundP (simHybSum w ℓ Pt (SessG ℓ) (fun _ => nAns) ((sub o).comp ()))
        (noChainPredSum w ℓ Pt (SessG ℓ)) 0)
    (hEq : ∀ p ∈ support E.J,
      eqOnAnsAt (spec := SessG ℓ) (fun _ => nAns)
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessG ℓ)) ((sub p.2).comp ()))
        (A_sm_ram p.1)) :
    FlatSessBranch E AE (SessG ℓ) (fun _ => nAns) nIO (fun _ => True) Unit 0 0 q 0 0 0 0
      (eqOnAnsAt (spec := SessG ℓ) (fun _ => nAns)) (fun y () => A_sm_ram y) where
  hd_le := Nat.zero_le _
  skel := skel
  hCallers := hCallers
  hCodeLen := by simpa using hCodeLen
  hInstrBits := by simpa using hInstr
  sub := fun o => advSubWhere_withTightBits (sub o) skel.instrBitsBound
    fun basePC qUpPC hDonePC midPrimPC faultPC h1 h2 h3 h4 h5 => by
      rw [(hMatch o).2.2.2.2.2]; rw [(hMatch o).2.2.1] at h1
      exact skel.hInstrBits basePC qUpPC hDonePC midPrimPC faultPC h1 h2 h3 h4 h5
  hMatch := hMatch
  hInstr_dflt := le_rfl
  hAIn := hAIn
  hTime := fun o => by unfold advSubWhere_withTightBits chainExtra; simpa using hTime o
  hPref := fun o q_sub hQ () => hPref o q_sub hQ
  hAW := fun o () => by
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    exact hybChainWords_zero_of_noChain (isQueryBoundP_mono_pred (hNoChain o)
      (by rintro (_ | ((_ | _) | _)) h <;> simp [noChainPredSum, liftPred] at h ⊢) le_rfl)
  hQGame := fun p hp () => by
    dsimp only [advSubWhere_withTightBits]
    have hEq' := hEq p hp; unfold eqOnAnsAt at hEq'; rw [hEq']
    have hy : p.1 ∈ support oa_ram := by
      rw [← OracleComp.support_eq_of_evalDistEq E.hJ1, support_map]; exact Set.mem_image_of_mem _ hp
    exact isQueryBoundP_mono_pred (isQueryBoundP_restrictAnsAt (fun _ => nAns) (fun _ => true)
      (isQueryBoundP_mono_pred (E.hBaseAq p.1 hy) (by rintro (_ | _) h <;> exact h) le_rfl))
      (by rintro (_ | _) h <;> exact h) le_rfl
  hEq := fun p hp () => hEq p hp
/-- Base `d = 0` `FlatSessChainNode` (`extraBits = 0`). -/
noncomputable def flatChainBase :
    FlatSessChainNode E (SessG ℓ) (fun _ => nAns) nIO (fun _ => True) Unit 0 0 q 0 0 0 0
      (fun y () => A_sm_ram y) where
  adv := fun W_leaf _ _ bChal =>
    mkBaseBranch E E.baseSkel_adv E.hBaseCallers_adv E.hBaseCodeLen_adv E.hBaseInstr_adv
      (E.baseSub_adv W_leaf bChal) (E.hBaseMatch_adv W_leaf bChal) (E.hBaseAIn_adv W_leaf bChal)
      (E.hBaseTime_adv W_leaf bChal) (E.hBasePref_adv W_leaf bChal)
      (E.hBaseNoChain_adv W_leaf bChal) (E.hStage2Eq_adv W_leaf bChal)
  coin :=
    mkBaseBranch E E.baseSkel_coin E.hBaseCallers_coin E.hBaseCodeLen_coin E.hBaseInstr_coin
      E.baseSub_coin E.hBaseMatch_coin E.hBaseAIn_coin E.hBaseTime_coin E.hBasePref_coin
      E.hBaseNoChain_coin E.hStage2Eq_coin

/-! ## §3. Arithmetic, Buffer & Cost Helpers -/

private theorem flatChain_bufProps {L : ℕ}
    (hBuf : ∀ L', L' ≤ bufLim →
      wordsFor w L' ≤ E.slotW ∧ Fits w (L' + 2) ∧ 1 + wordsFor w (L' + 2) ≤ bankSz w)
    (hL : L ≤ bufLim) :
    wordsFor w L ≤ E.slotW ∧ Fits w L ∧ Fits w (L + 1) ∧
      wordsFor w L ≤ bankSz w ∧ wordsFor w (L + 1) ≤ bankSz w := by
  obtain ⟨hS, hF2, hB2⟩ := hBuf L hL
  exact ⟨hS, lt_of_lt_of_le (by omega) (Nat.le_of_lt hF2),
    lt_of_lt_of_le (by omega) (Nat.le_of_lt hF2),
    le_trans (wordsFor_mono w (by omega)) (le_trans (Nat.le_add_left _ 1) hB2),
    le_trans (wordsFor_mono w (by omega)) (le_trans (Nat.le_add_left _ 1) hB2)⟩
private theorem flatChain_ansIn_buf {nAns_in : ℕ} (h : nAns_in ≤ 2 ^ 28 * (q + 3)) :
    nAns_in ≤ bufLim :=
  le_trans h (le_trans (Nat.mul_le_mul_right (q + 3) (by decide : 2 ^ 28 ≤ 2 ^ 29)) (Nat.le_add_left _ _))
private theorem flatChain_phase_wEx_bounds {qF c_map wEx : ℕ}
    (hqInst : q ≤ qInst) (hcMap : c_map ≤ cSum) (hqF : qF ≤ q + 2)
    (hwEx : wEx ≤ 64 * c_map + 4 * (qF + 1) * (nIO + 1)) :
    (258 + wEx / 2 ≤ qWords) ∧ (wEx ≤ 64 * c_map + 4 * ((q + 3) * (nIO + 1))) :=
  ⟨le_trans (Nat.add_le_add_left (Nat.div_le_div_right (by rw [← Nat.mul_assoc 4]; exact hwEx)) 258)
     (flatHybQWordsMax_phase_le hqInst hcMap hqF le_rfl),
   le_trans (by rw [← Nat.mul_assoc 4]; exact hwEx)
     (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (by omega))) _)⟩
private theorem flatChain_awAcc_step {c_acc c_map j wEx : ℕ}
    (hwEx : wEx ≤ 64 * c_map + 4 * ((q + 3) * (nIO + 1))) :
    64 * c_acc + 4 * j * ((q + 3) * (nIO + 1)) + wEx ≤
      64 * (c_acc + c_map) + 4 * (j + 1) * ((q + 3) * (nIO + 1)) := by
  calc _ ≤ 64 * c_acc + 4 * j * ((q + 3) * (nIO + 1)) +
          (64 * c_map + 4 * ((q + 3) * (nIO + 1))) := by gcongr
    _ = _ := by ring
private theorem flatChain_guardB_le {d c_acc q_ex : ℕ}
    (hqInst : q ≤ qInst) (hd8 : d ≤ 8) (hcAcc : c_acc ≤ 3 * cSum) (hqEx : q_ex ≤ 2 * (q + 3)) :
    18 * E.Q_P_tot + 2895 * c_acc + 3 * (64 * c_acc + 4 * d * ((q + 3) * (nIO + 1))) + 4 * q_ex ≤
      18 * E.Q_P_tot + guardChainB0 ℓ qep qInst n (31 * cSum) := by
  have hCSLB := Session.BankedSessionChain.sessionCostSum_ge_quad_and_lin ℓ qep qInst
  have hDMul : (4 * d) * ((q + 3) * (nIO + 1)) ≤ 32 * ((qInst + 3) * (nIO + 1)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
  unfold guardChainB0; clear * - hcAcc hqEx hCSLB hqInst hDMul; omega
private theorem flatChain_progLen_lt_immCapC {c0 pC pL cL baseMax prolMax d uSum extra : ℕ}
    (hd : d ≤ 8) (hc0 : c0 ≤ 58) (hpC : pC = 1) (hpL : pL ≤ prolMax)
    (hcL : cL ≤ baseMax + d * stageCodeSlack) (hTot : prolMax + baseMax < 3 * 2 ^ 193)
    (hu : uSum ≤ 5 * sessProgBitsCap + 40000) (hEx : extra ≤ 2000) :
    extra + 2 * (c0 + pC) + pL + cL + uSum < immCapC := by
  have hd8 := Nat.mul_le_mul_right stageCodeSlack hd
  have hNum : 8 * stageCodeSlack + 5 * sessProgBitsCap + 3 * 2 ^ 193 + 100000 < immCapC := by
    norm_num [stageCodeSlack, sessProgBitsCap, immCapC]
  omega
private theorem flatChain_stage_setup {n_in qF : ℕ}
    (hnInBuf : n_in ≤ bufLim) (hqFLe : qF ≤ q + 2) :
    ∃ _ : BankGeom w E.slotW,
      sessionTimeH ℓ qep qInst T_ki n < bankSz w ∧ w * sessionTimeH ℓ qep qInst T_ki n < 2 ^ w ∧
      (∀ L', L' ≤ bufLim → wordsFor w L' ≤ E.slotW ∧ Fits w (L' + 2) ∧ 1 + wordsFor w (L' + 2) ≤ bankSz w) ∧
      wordsFor w n_in ≤ E.slotW ∧ Fits w n_in ∧ Fits w qF ∧ qF < immCapC := by
  obtain ⟨G_geom, hTH_bank, hwTH, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  obtain ⟨hSlotIn, hFitIn, _, _, _⟩ := flatChain_bufProps E hBuf hnInBuf
  obtain ⟨hQF64, hQFSm⟩ := q_lt_pow64_and_immCapC (qF := qF) E.hq32 (by omega)
  exact ⟨G_geom, hTH_bank, hwTH, hBuf, hSlotIn, hFitIn, lt_of_lt_of_le hQF64 hPow64, hQFSm⟩
private theorem stageUnitLen2_sum3 {r_A r : ℕ} (j : Fin 8) (hr : r ≤ 256)
    (p₁ p₂ p₃ : RAMProgram r) :
    stageUnitLen2 r_A j hr p₁ + stageUnitLen2 r_A j hr p₂ + stageUnitLen2 r_A j hr p₃ ≤
      5 * (ramProgramBits p₁ + ramProgramBits p₂ + ramProgramBits p₃) + 1200 := by
  have := stageUnitLen2_le_desc r_A j hr p₁; have := stageUnitLen2_le_desc r_A j hr p₂
  have := stageUnitLen2_le_desc r_A j hr p₃; omega
private theorem stageUnitLen2_sum6 {r_A r : ℕ} (j : Fin 8) (hr : r ≤ 256)
    (p₁ p₂ p₃ p₄ p₅ p₆ : RAMProgram r) :
    stageUnitLen2 r_A j hr p₁ + stageUnitLen2 r_A j hr p₂ + stageUnitLen2 r_A j hr p₃ +
      stageUnitLen2 r_A j hr p₄ + stageUnitLen2 r_A j hr p₅ + stageUnitLen2 r_A j hr p₆ ≤
      5 * (ramProgramBits p₁ + ramProgramBits p₂ + ramProgramBits p₃ +
        ramProgramBits p₄ + ramProgramBits p₅ + ramProgramBits p₆) + 2400 := by
  have := stageUnitLen2_sum3 (r_A := r_A) j hr p₁ p₂ p₃
  have := stageUnitLen2_sum3 (r_A := r_A) j hr p₄ p₅ p₆; omega
private theorem stageUnitLen_sum3 {r_A r : ℕ} (j : Fin 8) (hr : r ≤ 256)
    (p₁ p₂ p₃ : RAMProgram r) :
    stageUnitLen r_A j hr p₁ + stageUnitLen r_A j hr p₂ + stageUnitLen r_A j hr p₃ ≤
      5 * (ramProgramBits p₁ + ramProgramBits p₂ + ramProgramBits p₃) + 1500 := by
  have := stageUnitLen_le_two_bits (r_A := r_A) j hr p₁
  have := stageUnitLen_le_two_bits (r_A := r_A) j hr p₂
  have := stageUnitLen_le_two_bits (r_A := r_A) j hr p₃; omega
private theorem flatChain_closeTime_add {prolTB stageT qp gB abC S_B T_H : ℕ}
    (hSlack : gB + abC ≤ S_B) (hMain : (8 + (prolTB + 18 * qp + 16) + stageT) + S_B ≤ T_H) :
    8 + prolTB + stageT + (18 * qp + gB) + abC + 16 ≤ T_H := by omega

/-! ## §4. Branch-Unified Stage Combinators (`flatChainRefuse`, `flatChainStep1`, `flatChainStep2`) -/

private theorem subMatchesSkel_withTightBits_both {ιP ιA ιG ιOut : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA} {G : OracleSpec ιG}
    {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {ansG : G.Domain → ℕ} {n_in : ℕ} {qPred : G.Domain → Prop}
    {aIn : Type} [BitCodec aIn] {r_A w slotWords : ℕ}
    {initP₁ initP₂ : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {d : ℕ}
    {sub₁ : AdvSubWhere AE ansG n_in qPred aIn r_A w slotWords initP₁ d}
    {sub₂ : AdvSubWhere AE ansG n_in qPred aIn r_A w slotWords initP₂ d}
    {b₁ b₂ : ℕ} {hb₁ hb₂} (h : SubMatchesSkel (skelOfAdvSub sub₁) sub₂) :
    SubMatchesSkel (skelOfAdvSub (advSubWhere_withTightBits sub₁ b₁ hb₁))
      (advSubWhere_withTightBits sub₂ b₂ hb₂) := h
private theorem flatChain_mkBoth
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {aIn outIn : Type} [BitCodec aIn] [BitCodec outIn]
    {inLen outLen d d' q1 q2 c1 c2 n1 n2 qd1 qd2 e1 e2 : ℕ}
    {Sem1 : OracleComp (unifSpec + G_in) Bool → OracleComp (unifSpec + G_in) Bool → Prop}
    {Sem2 : OracleComp (unifSpec + G_out) Bool → OracleComp (unifSpec + G_out) Bool → Prop}
    {A1 : PrefixCtx × St → aIn → OracleComp (unifSpec + G_in) Bool}
    {A2 : PrefixCtx × St → outIn → OracleComp (unifSpec + G_out) Bool}
    (N : FlatSessChainNodeGen E G_in ansG_in n_in qPredIn aIn inLen d q1 c1 n1 qd1 e1 Sem1 A1)
    (f : ∀ {ιOut : Type} {spec_out : OracleSpec.{0, 0} ιOut}
      [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
      {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
      {AE : HybAmbEnv w ℓ Pt spec_out ansOut mode clsP},
      FlatAmbProps E AE →
      FlatSessBranch E AE G_in ansG_in n_in qPredIn aIn inLen d q1 c1 n1 qd1 e1 Sem1 A1 →
      FlatSessBranch E AE G_out ansG_out n_out qPredOut outIn outLen d' q2 c2 n2 qd2 e2 Sem2 A2) :
    Nonempty (FlatSessChainNodeGen E G_out ansG_out n_out qPredOut outIn outLen
      d' q2 c2 n2 qd2 e2 Sem2 A2) :=
  ⟨⟨fun W_leaf _ _ bChal => f (flatAmbProps_adv E W_leaf bChal) (N.adv W_leaf bChal),
    f (flatAmbProps_coin E) N.coin⟩⟩
set_option maxRecDepth 4096 in
/-- Stage-`0` tight-relocation `refuseCorrB0` node (`extraBits = 1,367,000`). -/
theorem flatChainRefuse
    (N₀ : FlatSessChainNode E (SessG ℓ) (fun _ => nAns) nIO (fun _ => True) Unit 0 0 q 0 0 0 0
      (fun y () => A_sm_ram y)) :
    Nonempty (FlatSessChainNodeHonest E (SessG ℓ) (fun _ => nAns) nIO (fun _ => True) Unit 0
      (SessHonestAns (ℓ := ℓ) (sessRefuseCtCap ℓ) w)
      1 q 0 283 1 1367000 (fun y () => refuseCorrB0 (A_sm_ram y))) := by
  let M : RefuseParams := ⟨sessRefuseCtCap ℓ, w, nIO, nAns, q⟩; let R_ref := refuseCorrB0Transducer M
  have hrRef : R_ref.r ≤ 256 := by
    dsimp only [R_ref, refuseCorrB0Transducer, Session.RefuseCorrB0Compile.rRefuse]; decide
  obtain ⟨G_geom, hTH_bank, hwTH, hBuf, hSlotN, _, hQFit, hQSm⟩ :=
    flatChain_stage_setup E (n_in := nIO) (qF := q)
      (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 8))
        (le_trans (Nat.le_add_right _ (256 * ℓ)) (Nat.le_add_right _ _))) (by omega)
  have hnAnsLe : nAns ≤ nIO := by unfold sessionIOBound; omega
  have hnAnsPos : 1 ≤ nAns := by unfold sessionGameAnsBound CryptoVerification.E2E.Abstract.sessionAnsSlack; omega
  obtain ⟨hRefB, hRefStepB, hwRefStep⟩ :=
    refuseBounds_sessionChain E.hWin E.hℓ E.hqInst le_rfl hnAnsLe hnAnsPos hTH_bank hwTH
  have hCodeRef : 5 * 1048576 + 10000 ≤ stageCodeSlack := by unfold stageCodeSlack; decide
  have hDesc : ramProgramBits R_ref.initP + ramProgramBits R_ref.handleP + ramProgramBits R_ref.finishP < 1048576 := by
    have h0 := refuseCorrB0Transducer_descBits_lt M hRefB
    unfold OracleRAMTransducer.descBits at h0; dsimp only [R_ref, refuseCorrB0Transducer] at h0 ⊢; omega
  have hRelocRef := refuseCorrB0Transducer_relocBitsTight_le M hRefB
  have hQMaxW : 258 + (⟨0, 0, 512, 0⟩ : PhaseQSpec).wPrimExtra / 2 ≤ qWords := by
    have hP : 3 ≤ (qInst + 3) * (nIO + 1) := Nat.mul_le_mul (show 3 ≤ qInst + 3 by omega) (Nat.succ_pos _)
    unfold flatHybQWordsMax guardQWordsMax; dsimp only [PhaseQSpec.wPrimExtra] at hP ⊢; omega
  have hJMem : ∀ p ∈ support E.J, p.1 ∈ support oa_ram := fun p hp => by
    rw [← OracleComp.support_eq_of_evalDistEq E.hJ1, support_map]; exact Set.mem_image_of_mem _ hp
  have hNEPrim := shortAnsNonemptyAt_sessPrimAllCapBudget (ℓ := ℓ) E.hPtLe
  let wsRef := advWire ℓ Pt (SessG ℓ) (gameOf (SessG ℓ)) () ()
  have hUSum := stageUnitLen2_sum3 (r_A := E.r_base) ⟨0, by decide⟩ hrRef
    R_ref.initP R_ref.handleP R_ref.finishP
  refine flatChain_mkBoth E N₀ fun AP B => by
    have hCall : ∀ o : E.Ctx, (B.sub o).numCallers + 3 < immCapC := fun o => by
      have := (B.hMatch o).1; have := B.hCallers; unfold immCapC; omega
    have S_ref := fun o : E.Ctx =>
      refuseCorrB0_step1Spec _ AP.hLiftSupp E.hLawPt hNEPrim ⟨0, by decide⟩ M G_geom hRefB
        (B.sub o) hSlotN (E.hInitP0_pres o) (B.hAIn o) hQFit hQSm hRefStepB hwRefStep
    let next := fun o : E.Ctx =>
      step1AdvSubTight ⟨0, by decide⟩ G_geom (B.sub o) (hCall o) R_ref hrRef wsRef 0 id
        (.constBits []) .unitAIn q ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩ (S_ref o)
    have hSim := fun p (hp : p ∈ support E.J) =>
      refuseCorrB0_sim_eqOnHonest (P := E.P_args) AP.hSem M hRefB (hCall p.2)
        (S_ref p.2) (E.hBaseAq p.1 (hJMem p hp)) (E.hBaseFit p.1 (hJMem p hp)) (B.hEq p hp ())
    exact
      { hd_le := by decide, skel := skelOfAdvSub (next E.dfltCtx)
        hCallers := by change (B.sub E.dfltCtx).numCallers + 3 ≤ 1 + 6 * 1; rw [(B.hMatch E.dfltCtx).1]; have := B.hCallers; omega
        hCodeLen := by
          dsimp only [skelOfAdvSub, next, step1AdvSubTight, advSubWhere_withTightBits, step1AdvSub,
            step1CodeLen, step1RawBridgeOff, stageInCodeLen, passAInCodeLen]
          rw [packBits_nil, (B.hMatch E.dfltCtx).2.2.1]; simp only [List.length_nil]
          have hCL := B.hCodeLen; clear * - hCL hUSum hDesc hCodeRef; omega
        hInstrBits := by
          dsimp only [skelOfAdvSub, next, step1AdvSubTight, advSubWhere_withTightBits, stageInCodeLen,
            passAInCodeLen, R_ref]
          rw [packBits_nil]; simp only [List.length_nil]
          have hD := B.hInstr_dflt; have hI := B.hInstrBits; clear * - hD hI hRelocRef; omega
        sub := next
        hMatch := fun o => subMatchesSkel_withTightBits_both (subMatchesSkel_step1_congr
          (B.hMatch E.dfltCtx) (B.hMatch o) (hCall E.dfltCtx) (hCall o) (S_ref E.dfltCtx) (S_ref o))
        hInstr_dflt := le_rfl, hAIn := fun _ => rfl
        hTime := fun o => by
          have hT0 := B.hTime o; have hC := B.hCallers; rw [← (B.hMatch o).1] at hC
          unfold chainExtra at hT0 ⊢; simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at hT0 ⊢
          exact le_trans (refuseStep_time_le_gen G_geom.hw_lo G_geom.hw_hi E.hℓ le_rfl hnAnsLe (by omega))
            (by clear * - hT0; omega)
        hPref := fun o q_sub hSub () => by
          dsimp only [next, step1AdvSubTight, advSubWhere_withTightBits, step1AdvSub, ambEval1]
          exact prefixQB_stage1 (prefixQB_loop_adv_ops AP.hLiftSupp AP.hLiftZero (fun _ => nAns)
              R_ref.handleP (stepFuel w R_ref.tStep R_ref.tStepK wsRef.game) wsRef.game wsRef.cAOut)
            (fun p₀ hp₀ => (suppHalt ((S_ref o).hInit ()).1 p₀ hp₀).2)
            (fun f' s hI gq hqP hgq p hp => let h := suppHalt ((S_ref o).hStep f' s hI gq hqP hgq).1 p hp; ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
            (fun _ => (B.sub o).hShort _) (fun _ => B.hPref o q_sub hSub _)
        hAW := fun o () => ambPrimWords_mono (by simp) (by simp)
          (hybStep1_chainWords_restrictAnsAt AP.hLiftWords (S_ref o) le_rfl le_rfl le_rfl hQMaxW (B.hAW o) ())
        hQGame := fun p hp () => (hSim p hp).2, hEq := fun p hp () => (hSim p hp).1 }
/-- Parametric 1-stage tight-relocation `FlatSessChainNodeHonest → FlatSessChainNode` combinator. -/
theorem flatChainStep1
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)] [∀ t, Inhabited (G_out t)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    (hLawOut : LawfulBitCodec G_out.Domain) (hNEOut : ShortAnsNonemptyAt G_out ansG_out)
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec In] [BitCodec aIn]
    (dIn : In) (dA : aIn) (j : Fin 8) (k_io quad_in m_in m_out m_ans : ℕ)
    {c_acc nIOCoeff quadCoeff extraBits c_reloc qF qOut c_map tBudget outInLen : ℕ}
    {R : OracleRAMTransducer}
    (SI : FlatStageIn E j outIn In (j.val + 1) (upGQSlot w E.slotW (j.val + 1)) outInLen)
    (paMode : PassAInMode)
    {A_sem : PrefixCtx × St → aIn → OracleComp (unifSpec + G_in) Bool}
    (N : FlatSessChainNodeHonest E G_in ansG_in n_in qPredIn aIn paMode.bitLen ansPredIn j.val qF
      c_acc nIOCoeff quadCoeff extraBits A_sem)
    (hReloc : relocTransducer1BitsTight R ≤ c_reloc)
    (hnInBuf : n_in ≤ bufLim) (hnInSplit : n_in ≤ m_in * nIO + 2 ^ 28 * (q + 3))
    (hAnsOutLe : ∀ gq : G_out.Domain, qPredOut gq → (BitCodec.encode gq).length ≤ n_out →
      ansG_out gq ≤ nAns_out)
    (hTotOutBuf : n_out + nAns_out ≤ bufLim)
    (hnOutSplit : n_out ≤ m_out * nIO + 2 ^ 28 * (q + 3))
    (hnAnsOutSplit : nAns_out ≤ m_ans * nIO + 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2) (hkIOLe : k_io ≤ 2048) (hqInLe : quad_in ≤ 8) (hcMapLe : c_map ≤ cSum)
    (htBLe : tBudget ≤ 65536 * c_map + quad_in * 2 ^ 40 * (q + 3) ^ 2 +
      2 ^ 24 * (q + 2) * (ℓ + 1) + k_io * (qF + 1) * (nIO + 1) + 1024)
    (hPassALe : paMode.bitLen ≤ 256)
    (hSpec : SessAdv1Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In aIn dA paMode
      w nIO qF qOut c_map tBudget E.P_args.impl R qPredIn qPredOut ansPredIn
      (sessPrimAllCapBudget ℓ)) :
    Nonempty (FlatSessChainNode E G_out ansG_out n_out qPredOut outIn outInLen (j.val + 1) qOut
      (c_acc + c_map) (nIOCoeff + (2 * k_io + 144 + m_in + 4 * (4 * m_out + 22 * m_ans)))
      (quadCoeff + (2 * quad_in + 1)) (extraBits + c_reloc + 167000)
      (fun y x_out =>
        runAdv E.P_args G_out (gameOf G_in) dIn dA w qF qOut c_map R (A_sem y)
          (SI.toInY y.1 x_out))) := by
  obtain ⟨G_geom, hTH_bank, hwTH, hBuf, hSlotIn, hFitIn, hQFFit, hQFSm⟩ :=
    flatChain_stage_setup E hnInBuf hqFLe
  obtain ⟨hSlotOut, _, _, _, _⟩ := flatChain_bufProps E hBuf (le_trans (Nat.le_add_right _ _) hTotOutBuf)
  obtain ⟨_, _, hFitTotOut, hBufOut, _⟩ := flatChain_bufProps E hBuf hTotOutBuf
  have hPassAFits : PassAFitsProp w E.slotW paMode := by
    cases paMode with
    | unitAIn => trivial
    | slotAIn aLen =>
        obtain ⟨hS, hF, _, _, _⟩ := flatChain_bufProps E hBuf
          (le_trans hPassALe (le_trans (le_trans (by norm_num : 256 ≤ 2 ^ 29 * 3)
            (Nat.mul_le_mul_left _ (by omega))) (Nat.le_add_left _ _)))
        exact ⟨hF, hS⟩
  obtain ⟨hTBank1, hwTime1⟩ := stage_timeBank_and_wTime_gen E.hℓ E.hqInst le_rfl hTH_bank hwTH
    hqFLe hcMapLe (le_trans htBLe (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hqInLe)) _) _)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hkIOLe))) (by decide : 1024 ≤ 2048)))
  obtain ⟨tInit, tStep, tFin, Q_init, Q_step, Q_fin, Inv, hr', hMakeS, hStepPred,
      htI, htS, htF, hTBnd, hQP, hQGI, hQGS, hQGF, hbI, hbS, hbF, hwEx⟩ :=
    sessAdv1Spec_to_step1Spec_ctx E.hLawPt hLawOut dIn dA j G_geom outInLen SI.toIn SI.inMode paMode
      hSlotIn hFitIn hSlotOut hAnsOutLe hFitTotOut hBufOut SI.hFits SI.hSmall SI.hSpec SI.hLen4096
      E.hInitP0_pres hPassAFits hQFFit hQFSm hTBank1 hwTime1 hSpec
  let R' := tighten1 R tInit tStep tFin
  let ws := advWire ℓ Pt G_out (gameOf G_in) dIn dA
  have hPaCode : passAInCodeLen paMode ≤ 24 := by cases paMode <;> simp [passAInCodeLen]
  have hProgB' : ramProgramBits R'.initP + ramProgramBits R'.handleP +
      ramProgramBits R'.finishP ≤ sessProgBitsCap := hSpec.hProgBits
  have hUSum := stageUnitLen2_sum3 (r_A := E.r_base) j hr' R'.initP R'.handleP R'.finishP
  have hSC := stage_codeLen_le hProgB'
  have hReloc' : relocTransducer1BitsTight R' ≤ c_reloc := hReloc
  obtain ⟨hqMax, hwExStep⟩ := flatChain_phase_wEx_bounds E.hqInst hcMapLe hqFLe hwEx
  have hInCodeLe := SI.hCodeLe
  refine flatChain_mkBoth E N fun AP B => by
    have hCall : ∀ o : E.Ctx, (B.sub o).numCallers + 3 < immCapC := fun o => by
      have := (B.hMatch o).1; have := B.hCallers; have := j.isLt; unfold immCapC; omega
    have S_b := fun o : E.Ctx => hMakeS _ AP.hLiftSupp o (B.sub o) (B.hAIn o)
    let next := fun o : E.Ctx =>
      step1AdvSubTight j G_geom (B.sub o) (hCall o) R' hr' ws outInLen (SI.toIn o) SI.inMode paMode
        qF Q_init Q_step Q_fin (S_b o)
    have hSim := fun p (hp : p ∈ support E.J) x_out =>
      step1_sim_eqOnAnsAt_runAdv (P := E.P_args) AP.hSem hNEOut (hCall p.2) (S_b p.2) hStepPred
        htI htS htF hQP hSpec.hQOutSem (B.hQGame p hp) (B.hEq p hp) x_out (SI.hLen4096 p.2 x_out)
    exact
      { hd_le := j.isLt, skel := skelOfAdvSub (next E.dfltCtx)
        hCallers := by
          change (B.sub E.dfltCtx).numCallers + 3 ≤ 1 + 6 * (j.val + 1)
          rw [(B.hMatch E.dfltCtx).1]; clear hwTime1; have := B.hCallers; omega
        hCodeLen := by
          dsimp only [skelOfAdvSub, next, step1AdvSubTight, advSubWhere_withTightBits, step1AdvSub,
            step1CodeLen, step1RawBridgeOff]
          rw [(B.hMatch E.dfltCtx).2.2.1, Nat.add_mul, Nat.one_mul]
          have hCL := B.hCodeLen; clear * - hCL hUSum hSC hInCodeLe hPaCode; omega
        hInstrBits := by
          dsimp only [skelOfAdvSub, next, step1AdvSubTight, advSubWhere_withTightBits]
          have hD := B.hInstr_dflt; have hI := B.hInstrBits; clear * - hD hI hReloc' hInCodeLe hPaCode; omega
        sub := next
        hMatch := fun o => subMatchesSkel_withTightBits_both (subMatchesSkel_step1_congr
          (B.hMatch E.dfltCtx) (B.hMatch o) (hCall E.dfltCtx) (hCall o) (S_b E.dfltCtx) (S_b o))
        hInstr_dflt := le_rfl, hAIn := fun _ => rfl
        hTime := fun o =>
          le_trans (chainStep1_timeStep_le (j := j) G_geom.hw_hi le_rfl
            (by rw [(B.hMatch o).1]; exact B.hCallers) hqFLe SI.hStepLe hPassALe hbI hbS hbF
            hQGI hQGS hQGF hQP hwEx hTBnd htBLe hnInSplit hnOutSplit hnAnsOutSplit)
            (chainExtra_add_step (B.hTime o))
        hPref := fun o q_sub hSub x_out => by
          dsimp only [next, step1AdvSubTight, advSubWhere_withTightBits, step1AdvSub, ambEval1]
          exact prefixQB_stage1 (prefixQB_loop_adv_ops AP.hLiftSupp AP.hLiftZero ansG_out
              R'.handleP (stepFuel w R'.tStep R'.tStepK ws.game) ws.game ws.cAOut)
            (fun p₀ hp₀ => (suppHalt ((S_b o).hInit x_out).1 p₀ hp₀).2)
            (fun f' s hI gq hqP hgq p hp => let h := suppHalt ((S_b o).hStep f' s hI gq hqP hgq).1 p hp; ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
            (fun _ => (B.sub o).hShort _) (fun _ => B.hPref o q_sub hSub _)
        hAW := fun o x_out => ambPrimWords_mono (by clear * - hQP; omega) (flatChain_awAcc_step hwExStep)
          (hybStep1_chainWords_restrictAnsAt AP.hLiftWords (S_b o) hbI hbS hbF hqMax (B.hAW o) x_out)
        hQGame := fun p hp x_out => (hSim p hp x_out).2
        hEq := fun p hp x_out => by rw [← SI.hToInEq p hp x_out]; exact (hSim p hp x_out).1 }
/-- Shared-fuel 2-stage tight-relocation `FlatSessChainNode → FlatSessChainNode` combinator. -/
theorem flatChainStep2
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)] [∀ t, Inhabited (G_out t)]
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    (hLawOut : LawfulBitCodec G_out.Domain) (hNEOut : ShortAnsNonemptyAt G_out ansG_out)
    {In : Type} [BitCodec In] (dIn : In) (j : Fin 8)
    {c_acc nIOCoeff quadCoeff extraBits c_reloc qF qOut c_map : ℕ} {R : TwoStageRAMTransducer}
    (SI : FlatStageIn E j Unit In (j.val + 1) (upGQSlot w E.slotW (j.val + 1)) 0)
    {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : FlatSessChainNode E G_in ansG_in n_in qPredIn Unit 0 j.val qF c_acc nIOCoeff quadCoeff
      extraBits A_sem)
    (hReloc : relocTransducer2BitsTight R ≤ c_reloc)
    (hnInBuf : n_in ≤ bufLim) (hnInSplit : n_in ≤ 4 * nIO + 2 ^ 28 * (q + 3))
    (hAnsInLe : ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → ansG_in gq ≤ nAns_in)
    (hnAnsInSplit : nAns_in ≤ 2 ^ 28 * (q + 3))
    (hAnsOutLe : ∀ gq : G_out.Domain, qPredOut gq → (BitCodec.encode gq).length ≤ n_out →
      ansG_out gq ≤ nAns_out)
    (hTotOutBuf : n_out + nAns_out ≤ bufLim)
    (hnOutSplit : n_out ≤ 4 * nIO + 2 ^ 28 * (q + 3))
    (hnAnsOutSplit : nAns_out ≤ 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2) (hcMapLe : c_map ≤ cSum)
    (hSpec : SessAdv2Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In w nIO
      qF qOut c_map (sessPhaseTimeMulti ℓ q qF c_map nIO) E.P_args.impl R
      qPredIn qPredOut (sessPrimAllCapBudget ℓ)) :
    Nonempty (FlatSessChainNode E G_out ansG_out n_out qPredOut Unit 0 (j.val + 1) qOut
      (c_acc + c_map) (nIOCoeff + 2444) (quadCoeff + 5) (extraBits + c_reloc + 230000)
      (fun y () =>
        runAdv2 E.P_args G_out (gameOf G_in) dIn () w qF qOut c_map R (A_sem y)
          (SI.toInY y.1 ()))) := by
  obtain ⟨G_geom, hTH_bank, hwTH, hBuf, hSlotIn, hFitIn, hQFFit, hQFSm⟩ :=
    flatChain_stage_setup E hnInBuf hqFLe
  obtain ⟨hSlotAnsIn, _, _, _, _⟩ := flatChain_bufProps E hBuf (flatChain_ansIn_buf hnAnsInSplit)
  obtain ⟨hSlotOut, _, _, _, _⟩ := flatChain_bufProps E hBuf (le_trans (Nat.le_add_right _ _) hTotOutBuf)
  obtain ⟨_, _, hFitTotOut, hBufOut, _⟩ := flatChain_bufProps E hBuf hTotOutBuf
  obtain ⟨hTBank, hwTime⟩ :=
    stage_timeBank_and_wTime_gen (tBudget := sessPhaseTimeMulti ℓ q qF c_map nIO) E.hℓ E.hqInst
      le_rfl hTH_bank hwTH hqFLe hcMapLe
      (by unfold sessPhaseTimeMulti
          exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (by decide : 2 ≤ 8))) _) _)
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 1100 ≤ 2048))))
            (by decide : 1024 ≤ 2048))
  obtain ⟨tInit, tPre, tRes, tPost, tCD, tFin,
      Q_init, Q_pre, Q_res, Q_post, Q_cd, Q_fin, InvPre, InvPost, InvFin,
      hr', hMakeS, htI, htPr, htR, htPo, htC, htF, hTBnd, hQP,
      hQGI, hQGPr, hQGR, hQGPo, hQGC, hQGF, hbI, hbPr, hbR, hbPo, hbC, hbF, hwEx⟩ :=
    sessAdv2Spec_to_step2Spec_ctx E.hLawPt hLawOut dIn j G_geom 0 SI.toIn SI.inMode
      hSlotIn hFitIn hAnsInLe hSlotAnsIn hSlotOut hAnsOutLe hFitTotOut hBufOut
      SI.hFits SI.hSmall SI.hSpec SI.hLen4096 E.hInitP0_pres hQFFit
      hQFSm hTBank hwTime hSpec
  let R' := tighten2 R tInit tPre tRes tPost tCD tFin
  let ws := advWire2 ℓ Pt G_out (gameOf G_in) dIn ()
  have hProgB' : ramProgramBits R'.initP + ramProgramBits R'.handlePreP + ramProgramBits R'.resumeP +
      ramProgramBits R'.handlePostP + ramProgramBits R'.chDoneP +
      ramProgramBits R'.finishP ≤ sessProgBitsCap := hSpec.hProgBits
  have hUSum := stageUnitLen2_sum6 (r_A := E.r_base) j hr'
    R'.initP R'.handlePreP R'.resumeP R'.handlePostP R'.chDoneP R'.finishP
  have hSC := stage_codeLen_le hProgB'
  have hReloc' : relocTransducer2BitsTight R' ≤ c_reloc := hReloc
  obtain ⟨hqMax, hwExStep⟩ := flatChain_phase_wEx_bounds E.hqInst hcMapLe hqFLe hwEx
  have hInCodeLe := SI.hCodeLe
  refine flatChain_mkBoth E N fun AP B => by
    have hCall : ∀ o : E.Ctx, (B.sub o).numCallers + 6 < immCapC := fun o => by
      have := (B.hMatch o).1; have := B.hCallers; have := j.isLt; unfold immCapC; omega
    have S_b := fun o : E.Ctx => hMakeS _ AP.hLiftSupp o (B.sub o) (B.hAIn o)
    let next := fun o : E.Ctx =>
      step2AdvSubSharedTight j G_geom (B.sub o) (hCall o) R' hr' ws 0 (SI.toIn o) SI.inMode
        .unitAIn qF Q_init Q_pre Q_res Q_post Q_cd Q_fin (S_b o)
    have hSim := fun p (hp : p ∈ support E.J) =>
      step2Shared_sim_eqOnAnsAt_runAdv2 (P := E.P_args) AP.hSem hNEOut (hCall p.2) (S_b p.2)
        htI htPr htR htPo htC htF hQP hSpec.hQOutSem (B.hQGame p hp ()) (B.hEq p hp ()) ()
        (SI.hLen4096 p.2 ())
    exact
      { hd_le := j.isLt, skel := skelOfAdvSub (next E.dfltCtx)
        hCallers := by
          change (B.sub E.dfltCtx).numCallers + 6 ≤ 1 + 6 * (j.val + 1)
          rw [(B.hMatch E.dfltCtx).1]; clear hwTime; have := B.hCallers; omega
        hCodeLen := by
          dsimp only [skelOfAdvSub, next, step2AdvSubSharedTight, advSubWhere_withTightBits,
            step2AdvSubShared, step2AdvSubCore, step2CodeLen, step2RawBridgeOff, passAInCodeLen]
          rw [(B.hMatch E.dfltCtx).2.2.1, Nat.add_mul, Nat.one_mul]
          have hCL := B.hCodeLen; clear * - hCL hUSum hSC hInCodeLe; omega
        hInstrBits := by
          dsimp only [skelOfAdvSub, next, step2AdvSubSharedTight, advSubWhere_withTightBits, passAInCodeLen]
          have hD := B.hInstr_dflt; have hI := B.hInstrBits; clear * - hD hI hReloc' hInCodeLe; omega
        sub := next
        hMatch := fun o => subMatchesSkel_withTightBits_both (subMatchesSkel_step2Shared_congr
          (B.hMatch E.dfltCtx) (B.hMatch o) (hCall E.dfltCtx) (hCall o) (S_b E.dfltCtx) (S_b o))
        hInstr_dflt := le_rfl, hAIn := fun _ => rfl
        hTime := fun o => by
          have hT1 := chainStep2_timeStep_le (j := j) (subC := (B.sub o).numCallers)
            (subT := (B.sub o).timeBudget) G_geom.hw_hi le_rfl
            (by rw [(B.hMatch o).1]; exact B.hCallers) hqFLe SI.hStepLe hbI hbPr hbR hbPo
            hbC hbF hQGI hQGPr hQGR hQGPo hQGC hQGF hQP hwEx hTBnd hnInSplit hnAnsInSplit
            hnOutSplit hnAnsOutSplit
          dsimp only [next, step2AdvSubSharedTight, advSubWhere_withTightBits,
            step2AdvSubShared, step2AdvSubCore, R', tighten2]
          simp only [↓reduceIte]; exact le_trans hT1 (chainExtra_add_step (B.hTime o))
        hPref := fun o q_sub hSub () => by
          dsimp only [next, step2AdvSubSharedTight, advSubWhere_withTightBits, step2AdvSubShared,
            step2AdvSubCore, ambEval2Shared]; simp only [↓reduceIte]
          exact prefixQB_stage2 (resumeP := R'.resumeP) (chDoneP := R'.chDoneP) (finishP := R'.finishP)
            (tRes := R'.tRes) (tCD := R'.tCD) (tFin := R'.tFin) (in2Bits := ws.cIn₂.encode ())
            (cOut := ws.cOut) (InvPre := fun f s => f ≤ qF ∧ InvPre f s)
            (InvPost := fun f s => ∃ fi, f ≤ fi ∧ InvPost fi s)
            (fun oa' fuel snap => ambStage1LoopShared _ w RAMMacros.none R'.handlePreP
              (stepFuel w R'.tPre R'.tPreK ws.game) R'.chDoneP R'.tCD ws.game ws.cCh ws.cAOut
              oa' fuel snap >>= fun fr => ambStage2Cont _ R' w RAMMacros.none ws fr.1 fr.2)
            (prefixQB_loop_adv_ops AP.hLiftSupp AP.hLiftZero ansG_out R'.handlePostP
              (stepFuel w R'.tPost R'.tPostK ws.game) ws.game ws.cAOut) id
            (fun _ _ _ => by simp only [ambStage1LoopShared, OracleComp.construct_pure,
              bind_assoc, pure_bind, ambStage2Cont, ambPostCont])
            (fun _ _ _ _ => by simp only [ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc])
            (fun hq _ _ _ => by rcases hq with _ | _ <;>
              simp only [ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc, prefOut_adv])
            (fun _ _ _ => by simp only [ambStage1LoopShared, OracleComp.construct_pure, OracleComp.construct_query_bind])
            (fun gq mx fuel' snap => by
              simp only [ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc]
              congr 1; funext p; rcases p with ⟨_ | ⟨_ | _, _⟩, _⟩ <;>
                simp only [pure_bind, ambStage2Cont, ambPostCont, prefixQB_loop_adv_ops, id,
                  List.tail_nil, List.tail_cons]; rfl)
            (fun p₀ hp₀ => ⟨le_rfl, (suppHalt ((S_b o).hInit ()).1 p₀ hp₀).2⟩)
            (fun fuel' snap ⟨hFLe, hI⟩ gq hqP hgq p hp => by
              have hP := suppHalt ((S_b o).hPre fuel' snap hI gq hqP hgq).1 p hp
              match hOut : p.1 with
              | true :: _ =>
                  simp only [hOut] at hP ⊢; intro p₂ hp₂
                  obtain ⟨h1, h2, h3⟩ := suppHalt hP.1 p₂ hp₂
                  exact ⟨⟨h1, h2⟩, qF, Nat.le_of_succ_le hFLe, h3⟩
              | [] | false :: _ =>
                  simp only [hOut, List.tail_nil, List.tail_cons] at hP ⊢
                  exact ⟨⟨hP.1, by simpa using hP.2.1⟩, Nat.le_of_succ_le hFLe, hP.2.2⟩)
            (fun f' s ⟨fi, hLe, hI'⟩ gq' hqP' hgq' p₃ hp₃ => by
              cases fi with
              | zero => omega
              | succ fi' =>
                  obtain ⟨h1, h2, h3⟩ := suppHalt ((S_b o).hPost fi' s hI' gq' hqP' hgq').1 p₃ hp₃
                  exact ⟨⟨h1, h2⟩, fi', Nat.le_of_succ_le_succ hLe, h3⟩)
            (fun _ => (B.sub o).hShort _) (fun _ => B.hPref o q_sub hSub _)
        hAW := fun o () => ambPrimWords_mono (by clear * - hQP; omega) (flatChain_awAcc_step hwExStep)
          (hybStep2Shared_chainWords_restrictAnsAt AP.hLiftWords (S_b o) hbI hbPr hbR hbPo hbC hbF hqMax (B.hAW o) ())
        hQGame := fun p hp () => (hSim p hp).2
        hEq := fun p hp () => by rw [← SI.hToInEq p hp ()]; exact (hSim p hp).1 }

/-! ## §5. Leaf Closers (`flatChainCloseAdv`, `flatChainCloseCoin1`, `flatChainCloseCoin2`) -/

omit [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem isQueryBoundP_capInrChal_chal_only_flat {ιW : Type} {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bChal : W_leaf.Domain → ℕ}
    (q_chal : ℕ) (X : OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) Bool) :
    IsQueryBoundP (simHybSum w ℓ Pt W_leaf bChal (capInrChal q_chal X))
      (fun q => liftPred (clsPredTwoSum 1) q = true) q_chal := by
  induction X using OracleComp.inductionOn generalizing q_chal with
  | pure _ => simp [simHybSum, capInrChal]
  | query_bind q mx ih =>
      rcases q with u | (pq | wq)
      · change IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
            (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
            ((liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + W_leaf)) (.inl u)) :
              OracleComp _ _) >>= fun r => capInrChal q_chal (mx r))) _ _
        rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
        exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (by simp [liftPred]), fun r => by
          simpa only [show liftPred (clsPredTwoSum 1) (.inl u) = false from rfl,
            Bool.false_eq_true, ↓reduceIte] using ih r q_chal⟩
      · change IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
            (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
            ((liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + W_leaf)) (.inr (.inl pq))) :
              OracleComp _ _) >>= fun a => capInrChal q_chal (mx a))) _ _
        rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
        rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind]
        exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (by simp [liftPred, clsPredTwoSum]),
          fun a => by
            simpa only [show liftPred (clsPredTwoSum 1) (.inr (.inl pq)) = false from rfl,
              Bool.false_eq_true, ↓reduceIte] using ih a.1 q_chal⟩
      · cases q_chal with
        | zero => simp [simHybSum, capInrChal]
        | succ q' =>
            change IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
                (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
                ((liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + W_leaf)) (.inr (.inr wq))) :
                  OracleComp _ _) >>= fun a => capInrChal q' (mx a))) _ _
            rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
            rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind]
            exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inr (Nat.succ_pos q'), fun a => by
              simpa only [show liftPred (clsPredTwoSum 1) (.inr (.inr wq)) = true from rfl,
                ↓reduceIte, Nat.add_sub_cancel] using ih a.1 q'⟩
/-- Top-level guarded tight-relocation oracle-leaf closer (`D_linked ≤ D_base + extraBits + 1407300`). -/
theorem flatChainCloseAdv {D_H : ℕ} {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ)
    {n_W nAns_W d q_chal q_chal_max c_acc nIOCoeff quadCoeff extraBits : ℕ}
    {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + W_leaf) Bool}
    (N : FlatSessChainNode E W_leaf bChal n_W (fun _ => True) Unit 0 d q_chal c_acc nIOCoeff
      quadCoeff extraBits A_sem)
    (hLawW : LawfulBitCodec W_leaf.Domain) (hNEW : ShortAnsNonemptyAt W_leaf bChal)
    (hSigmaW : ∀ (wq : W_leaf.Domain) (a : W_leaf.Range wq),
      ∃ ansBits : List Bool,
        BitCodec.encode (⟨wq, a⟩ : Σ q', W_leaf.Range q') = BitCodec.encode wq ++ ansBits)
    (hAnsWLe : ∀ wq : W_leaf.Domain, (BitCodec.encode wq).length ≤ n_W → bChal wq ≤ nAns_W)
    (hTotWBuf : n_W + nAns_W ≤ bufLim)
    (hWCase :
      (q_chal ≤ q + 3 ∧ n_W ≤ 4 * nIO + 2 ^ 28 * (q + 3) ∧
        nAns_W ≤ 4 * nIO + 2 ^ 28 * (q + 3)) ∨
      (q_chal ≤ 2 * (q + 3) ∧ n_W ≤ 4096 ∧ nAns_W ≤ 2 ^ 17))
    (hqChalMax : q_chal ≤ q_chal_max) (hcAccLe : c_acc ≤ 3 * cSum)
    (hnIOLe : nIOCoeff ≤ 16050) (hqdLe : quadCoeff ≤ 72)
    (hDTarget : D_base + extraBits + 1407300 ≤ D_H) :
    ∃ B_ram : OracleComp (unifSpec + W_leaf) Bool,
      IsQueryBoundP B_ram (fun q' => q' matches .inr _) q_chal_max ∧
      SessMPrimOracleAdvRAMWithin ℓ Pt W_leaf bChal MP w
        (sessionTimeH ℓ qep qInst T_ki n) D_H q_chal_max
        (c_pref + sessionPrimCap ℓ qep qInst) B_ram ∧
      deqOnAnsAt (spec := W_leaf) bChal (prefixAdvAvg oa_ram fun y => A_sem y ()) B_ram := by
  let B := N.adv W_leaf bChal
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  obtain ⟨hSlotQA1, _, hFitQA, _, hBufQA⟩ := flatChain_bufProps E hBuf hTotWBuf
  have hSlotQA : wordsFor w (n_W + nAns_W) ≤ 2 * E.slotW :=
    le_trans hSlotQA1 (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨hSlotAns, _, _, _, _⟩ := flatChain_bufProps E hBuf (le_trans (Nat.le_add_left _ _) hTotWBuf)
  have hCallerLe58 : B.skel.numCallers ≤ 58 := by clear hPow64; have := B.hCallers; have := B.hd_le; omega
  let cEx := chainExtra q nIO ℓ c_acc nIOCoeff quadCoeff d
  let prol := E.prol_adv W_leaf bChal d B.hd_le B.skel.numCallers hCallerLe58 cEx
  obtain ⟨hProlNC, hProlBase, hProlCL, hProlIB, hProlSubT, hProlTotB⟩ :=
    E.hProl_adv_props W_leaf bChal d B.hd_le B.skel.numCallers hCallerLe58 cEx
  obtain ⟨hFitQPrim, hQ_le⟩ := hFits_qPrim E hcAccLe
  have hq2 : q_chal ≤ 2 * (q + 3) := hWCase.elim (fun h => by omega) (fun h => h.1)
  have hFitQChal : Fits w q_chal := lt_of_lt_of_le (q_lt_pow64_and_immCapC E.hq32 hq2).1 hPow64
  have hCallersFit : B.skel.numCallers + prol.numCallers + 1 < 2 ^ 64 := by rw [hProlNC]; clear hPow64; omega
  have hProgLenSmall : 1120 + 2 * (B.skel.numCallers + prol.numCallers) + prol.codeLen + B.skel.codeLen < immCapC := by
    simpa only [Nat.add_zero] using flatChain_progLen_lt_immCapC (uSum := 0) (extra := 1120)
      B.hd_le hCallerLe58 hProlNC hProlCL B.hCodeLen E.hCodeLenTotal (Nat.zero_le _) (by decide)
  have hNoChal := E.hProl_adv_noChal W_leaf bChal d B.hd_le B.skel.numCallers hCallerLe58 cEx
  have hAWBind : ∀ (K : E.Ctx → OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) Bool),
      (∀ o, AmbPrimWords (hybChainOfSum w ℓ Pt W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal) w
        qWords (simHybSum w ℓ Pt W_leaf bChal (K o)) c_acc (64 * c_acc + 4 * d * ((q + 3) * (nIO + 1)))) →
      AmbPrimWords (hybChainOfSum w ℓ Pt W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal) w qWords
        (simHybSum w ℓ Pt W_leaf bChal (prol.comp () >>= K)) c_acc
        (64 * c_acc + 4 * d * ((q + 3) * (nIO + 1))) := fun K hK => by
    have hAW0 := hybChainWords_zero_of_noChain (qWordsMax := qWords) (isQueryBoundP_mono_pred
      (E.hProl_adv_noChain W_leaf bChal d B.hd_le B.skel.numCallers hCallerLe58 cEx)
      (by rintro (_ | ((_ | _) | _)) h <;> simp [noChainPredSum, liftPred] at h ⊢) le_rfl)
    dsimp only [simHybSum]; rw [simulateQ_bind]
    exact ambPrimWords_mono (Nat.zero_add _).le (Nat.zero_add _).le (ambPrimWords_bind_add hAW0 fun o _ => hK o)
  have hQBPrim := isQueryBoundP_cls0_of_pref_and_chain_gen
    (hybChainOfSum w ℓ Pt W_leaf) (clsPredTwoSum 0) (flatHybPrefPredSum w ℓ Pt W_leaf)
    (fun q => by rcases q with _ | ((_ | _) | _) <;> simp [liftPred, clsPredTwoSum, flatHybPrefPredSum, hybChainOfSum])
    (E.hProl_adv_pref W_leaf bChal d B.hd_le B.skel.numCallers hCallerLe58 cEx
      (fun o => (B.sub o).comp ()) (fun o q_sub hSub => B.hPref o q_sub hSub ()))
    (hAWBind _ fun o => B.hAW o ())
  have hPrefCap := E.hProl_adv_pref W_leaf bChal d B.hd_le B.skel.numCallers hCallerLe58 cEx
    (fun o => capInrChal q_chal ((B.sub o).comp ()))
    (fun o q_sub hSub => isQueryBoundP_mono_pred (isQueryBoundP_capInrChal_hyb q_chal _
      (isQueryBoundP_mono_pred (B.hPref o q_sub hSub ()) (by rintro (_ | ((_ | _) | _)) h <;> exact h) le_rfl)).1
      (by rintro (_ | ((_ | _) | _)) h <;> exact h) le_rfl)
  obtain ⟨_, hEllFit, hAbortFit, hSlackLe⟩ := chainGuard_fits_and_slack_le E.hWin E.hℓ E.hqInst E.hW
    (show 31 * cSum ≤ 6800 * cSum + 25 * ((qInst + 3) * (nIO + 1)) by omega)
  have hGuardB : HybCompGuardBudget (hybTargetMap_adv W_leaf bChal w ℓ G_geom.hw_lo)
      (isScannedL3Adv ℓ) (guardQLenMax w ℓ qep qInst n)
      (simHybSum w ℓ Pt W_leaf bChal (prol.comp () >>= fun o => capInrChal q_chal ((B.sub o).comp ())))
      (18 * E.Q_P_tot + guardChainB0 ℓ qep qInst n (31 * cSum)) := by
    have h0 := hybCompGuardBudget_of_chain_pref_chal_adv W_leaf bChal (isScannedL3Adv ℓ) G_geom.hw_lo
      (hAWBind _ fun o => hybChainWords_capInrChal q_chal _ (B.hAW o ()))
      (isQueryBoundP_mono_pred hPrefCap (by rintro (_ | ((_ | _) | _)) h <;> exact h) le_rfl)
      (by dsimp only [simHybSum]; rw [simulateQ_bind]
          exact isQueryBoundP_bind_zero_left_c hNoChal fun o _ => isQueryBoundP_capInrChal_chal_only_flat q_chal _)
    rw [show w * (qWords + 1) = guardQLenMax w ℓ qep qInst n by unfold guardQLenMax; rw [flatHybQWordsMax_add_one]] at h0
    exact hybCompGuardBudget_mono (flatChain_guardB_le E E.hqInst B.hd_le hcAccLe hq2) h0
  obtain ⟨g', hQChal, hQPrim, hTgt, hEqG⟩ :=
    hybGuardCloseAdvSub W_leaf bChal .l3Adv (guardClass0Spec_l3Adv ℓ Pt W_leaf bChal) E.hPtEq
      E.hkPt G_geom B.hd_le hLawW
      (shortAnsNonemptyAt_sum (shortAnsNonemptyAt_hybS0Cap E.hPtLe) hNEW)
      (shortAnsNonemptyAt_mprim_leaf E.hPtLe MP E.hP E.hSpqr hNEW)
      hSigmaW hAnsWLe hSlotQA hSlotAns hBufQA hFitQA prol B.skel B.sub hProlBase B.hMatch B.hAIn
      (fun o => (B.hTime o).trans (hProlSubT o))
      (E.Q_P_tot + c_acc) q_chal hFitQPrim hFitQChal hCallersFit E.hr_base hEllFit hProgLenSmall
      hAbortFit hNoChal hQBPrim hGuardB
  exact flat_mprimOracleLeaf_close (G_ctx := fun o => capInrChal q_chal ((B.sub o).comp ()))
    E.hPtLe MP E.hP E.hSpqr E.J E.hJ1 E.hJ2
    (E.hProlSim_adv W_leaf bChal d B.hd_le B.skel.numCallers hCallerLe58 cEx)
    (fun p hp => (eqOnAnsAt_simPrimAdv_capInrChal_of_isQueryBoundP (hybImpl (w := w) MP)
      (B.hQGame p hp ())).trans (B.hEq p hp ()))
    (isQueryBoundP_mono_pred hQChal (by rintro (_ | (_ | _)) h <;> exact h) le_rfl)
    (isQueryBoundP_mono_pred hQPrim (by rintro (_ | (_ | _)) h <;> exact h) le_rfl)
    hTgt hEqG hqChalMax
    (flatChain_closeTime_add hSlackLe (chainCloseAdv_time_le G_geom.hw_lo E.hℓ E.hqInst B.hd_le
      B.hCallers hProlNC.le hcAccLe hnIOLe hqdLe hWCase (by simpa [prol, cEx, chainExtra, Nat.add_assoc] using hProlTotB)))
    hQ_le (by have hIB := B.hInstrBits; have hDescB := E.hDescBase; rw [hProlNC]
              clear * - hIB hProlIB hDescB hCallerLe58 hDTarget; linarith)
private theorem flatChain_coinClose_prol
    {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {qF c_acc nIOCoeff quadCoeff extraBits c_map nEx extra uSum : ℕ}
    {SemEq : OracleComp (unifSpec + G_in) Bool → OracleComp (unifSpec + G_in) Bool → Prop}
    {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + G_in) Bool}
    (G_geom : BankGeom w E.slotW) (j : Fin 8)
    (B : FlatSessBranch E (hybCoinTopEnv w ℓ Pt).AE G_in ansG_in n_in qPredIn Unit 0 j.val qF
      c_acc nIOCoeff quadCoeff extraBits SemEq A_sem)
    (hcAccLe : c_acc + c_map ≤ 3 * cSum) (hnEx : nEx ≤ 6) (hExLe : extra + 2 * nEx ≤ 2000)
    (huSum : uSum ≤ 5 * sessProgBitsCap + 40000)
    (body : E.Ctx → (BitVec 256 × BitVec 256) → OracleComp (unifSpec + HybS0 w ℓ Pt) Bool)
    (hBodyPref : ∀ (o : E.Ctx) (q_sub : ℕ), E.stage2PrefBound o q_sub → ∀ rc,
      IsQueryBoundP (simHybCoin w ℓ Pt (body o rc)) (flatHybPrefPredCoin w ℓ Pt) q_sub)
    (hBodyAW : ∀ (o : E.Ctx) (rc : BitVec 256 × BitVec 256),
      AmbPrimWords (hybChainOfId w ℓ Pt) (hybS0CapBudget w ℓ) w qWords (simHybCoin w ℓ Pt (body o rc))
        (c_acc + c_map) (64 * (c_acc + c_map) + 4 * (j.val + 1) * ((q + 3) * (nIO + 1)))) :
    let hCallerLe58 : B.skel.numCallers ≤ 58 := by have := B.hCallers; have := j.isLt; omega
    let cEx := chainExtra q nIO ℓ c_acc nIOCoeff quadCoeff j.val
    let prol := E.prol_coin (j.val + 1) j.isLt B.skel.numCallers hCallerLe58 cEx
    let B₀ := 18 * E.Q_P_tot + guardChainB0 ℓ qep qInst n (31 * cSum)
    prol.callerBase = B.skel.numCallers ∧ prol.instrBitsBound ≤ E.prolInstrBits ∧
    (∀ o, (B.sub o).timeBudget ≤ prol.subTime o) ∧
    (prol.totalBudget + 18 * E.Q_P_tot + 16 ≤
      T_ki + q * (84 * (nIO + 1) + 1600) + cEx + 1000) ∧
    Fits w (E.Q_P_tot + (c_acc + c_map)) ∧
    E.Q_P_tot + (c_acc + c_map) ≤ c_pref + sessionPrimCap ℓ qep qInst ∧
    B.skel.numCallers + prol.numCallers + nEx < 2 ^ 64 ∧ B.skel.numCallers + prol.numCallers ≤ 50 ∧
    extra + 2 * (B.skel.numCallers + prol.numCallers + nEx) + prol.codeLen + B.skel.codeLen +
      uSum < immCapC ∧ (26 * ℓ + 20000 < 2 ^ w) ∧
    (∀ o < 15 * bankSz w,
      Fits w (3 * guardQLenMax w ℓ qep qInst n + 9 * ℓ + 2 ^ 23 + 8) ∧
      Fits w (o + wordsFor w (3 * guardQLenMax w ℓ qep qInst n + 9 * ℓ + 2 ^ 23 + 8))) ∧
    (guardChainB0 ℓ qep qInst n (31 * cSum) + abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n) ≤
      16384 * cSum + 150 * ((qInst + 3) * (nIO + 1)) + 2 ^ 21) ∧
    (∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP (simHybCoin w ℓ Pt (prol.comp rc >>= fun o => body o rc))
        (fun q' => liftPred (clsPredOne 0) q' = true) (E.Q_P_tot + (c_acc + c_map))) ∧
    (∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
      HybCompGuardBudget (hybTargetMap_coin w ℓ G_geom.hw_lo) (isScannedL3Coin ℓ)
        (guardQLenMax w ℓ qep qInst n) (simHybCoin w ℓ Pt (prol.comp rc >>= fun o => body o rc)) B₀) := by
  intro hCallerLe58 cEx prol B₀
  obtain ⟨hProlNC, hProlBase, hProlCL, hProlIB, hProlSubT, hProlTotB⟩ :=
    E.hProl_coin_props (j.val + 1) j.isLt B.skel.numCallers hCallerLe58 cEx
  obtain ⟨hFitQPrim, hQ_le⟩ := hFits_qPrim E hcAccLe
  have hProgLenSmall : extra + 2 * (B.skel.numCallers + prol.numCallers + nEx) +
      prol.codeLen + B.skel.codeLen + uSum < immCapC := by
    have hL := flatChain_progLen_lt_immCapC (uSum := uSum) (extra := extra + 2 * nEx)
      (Nat.le_of_lt j.isLt) hCallerLe58 hProlNC hProlCL B.hCodeLen E.hCodeLenTotal huSum hExLe
    dsimp only [prol]; clear * - hL; omega
  have hPref := fun rc => E.hProl_coin_pref (j.val + 1) j.isLt B.skel.numCallers hCallerLe58 cEx
    (fun o => body o rc) (fun o q_sub hSub => hBodyPref o q_sub hSub rc) rc
  have hAWCoin : ∀ rc, AmbPrimWords (hybChainOfId w ℓ Pt) (hybS0CapBudget w ℓ) w qWords
      (simHybCoin w ℓ Pt (prol.comp rc >>= fun o => body o rc))
      (c_acc + c_map) (64 * (c_acc + c_map) + 4 * (j.val + 1) * ((q + 3) * (nIO + 1))) := fun rc => by
    dsimp only [simHybCoin]; rw [simulateQ_bind]
    have hAW0 := hybChainWords_zero_coin_of_noChain (qWordsMax := qWords) (isQueryBoundP_mono_pred
      (E.hProl_coin_noChain (j.val + 1) j.isLt B.skel.numCallers hCallerLe58 cEx rc)
      (by rintro (_ | (_ | _)) h <;> simp [liftPred] at h ⊢) le_rfl)
    exact ambPrimWords_mono (Nat.zero_add _).le (Nat.zero_add _).le (ambPrimWords_bind_add hAW0 fun o _ => hBodyAW o rc)
  obtain ⟨_, hEllFit, hAbortFit, hSlackLe⟩ := chainGuard_fits_and_slack_le E.hWin E.hℓ E.hqInst E.hW
    (show 31 * cSum ≤ 6800 * cSum + 25 * ((qInst + 3) * (nIO + 1)) by omega)
  refine ⟨hProlBase, hProlIB, fun o => (B.hTime o).trans (hProlSubT o), hProlTotB, hFitQPrim, hQ_le,
    by rw [hProlNC]; clear * - hCallerLe58 hnEx; omega,
    by rw [hProlNC]; have := B.hCallers; have := j.isLt; omega, hProgLenSmall,
    hEllFit, hAbortFit, hSlackLe,
    fun rc => isQueryBoundP_cls0_of_pref_and_chain_gen (hybChainOfId w ℓ Pt) (clsPredOne 0)
      (flatHybPrefPredCoin w ℓ Pt)
      (fun q => by rcases q with _ | (_ | _) <;> simp [liftPred, clsPredOne, flatHybPrefPredCoin, hybChainOfId])
      (hPref rc) (hAWCoin rc), fun rc _ => ?_⟩
  have h0 := hybCompGuardBudget_of_chain_pref_coin (isScannedL3Coin ℓ) G_geom.hw_lo
    (hAWCoin rc) (isQueryBoundP_mono_pred (hPref rc) (by rintro (_ | (_ | _)) h <;> exact h) le_rfl)
  rw [show w * (qWords + 1) = guardQLenMax w ℓ qep qInst n by unfold guardQLenMax; rw [flatHybQWordsMax_add_one]] at h0
  exact hybCompGuardBudget_mono
    (le_trans (by clear * -; simp only [Nat.succ_eq_add_one]; omega)
      (flatChain_guardB_le (q_ex := 0) E E.hqInst j.isLt hcAccLe (Nat.zero_le _))) h0
/-- Top-level guarded tight-relocation 1-stage PRG distinguisher closer. -/
theorem flatChainCloseCoin1 {D_H : ℕ} {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {In : Type} [BitCodec In] (dIn : (BitVec 256 × BitVec 256) → In) (j : Fin 8)
    {c_acc nIOCoeff quadCoeff extraBits c_reloc qF c_map : ℕ} {R : OracleRAMTransducer}
    (SI : FlatStageIn E j (BitVec 256 × BitVec 256) In j.val (topSlot28 w E.slotW) 512)
    {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : FlatSessChainNodeHonest E G_in ansG_in n_in qPredIn Unit 0 ansPredIn j.val qF c_acc
      nIOCoeff quadCoeff extraBits A_sem)
    (hReloc : relocTransducer1BitsCoinTight R ≤ c_reloc)
    (hnInBuf : n_in ≤ bufLim) (hnInSplit : n_in ≤ 4 * nIO + 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2) (hcMapLe : c_map ≤ cSum) (hcAccLe : c_acc + c_map ≤ 3 * cSum)
    (hnIOLe : nIOCoeff ≤ 9000) (hqdLe : quadCoeff ≤ 36)
    (hSpec : SessCoin1Spec ℓ Pt G_in ansG_in n_in In w nIO qF c_map
      (sessPhaseTimeStd ℓ q qF c_map nIO) R qPredIn ansPredIn (sessPrimAllCapBudget ℓ))
    (hDTarget : D_base + extraBits + c_reloc + 1434000 ≤ D_H) :
    ∃ B_ram : PRGAdversary (BitVec 256 × BitVec 256),
      SessMPrimPrgAdvRAMWithin ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
        D_H (c_pref + sessionPrimCap ℓ qep qInst) B_ram ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        prefixPrgAvg oa_ram (fun y rc' =>
          runCoin E.P_args (gameOf G_in) (dIn rc') () w qF c_map R (A_sem y) (SI.toInY y.1 rc'))
          rc =ᵈ B_ram rc := by
  let B := N.coin
  obtain ⟨G_geom, hTH_bank, hwTH, _, hSlotIn, hFitIn, hQFFit, hQFSm⟩ := flatChain_stage_setup E hnInBuf hqFLe
  obtain ⟨hTBank1, hwTime1⟩ := stage_timeBank_and_wTime_gen (tBudget := sessPhaseTimeStd ℓ q qF c_map nIO)
    E.hℓ E.hqInst le_rfl hTH_bank hwTH hqFLe hcMapLe (by
      unfold sessPhaseTimeStd
      exact Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (by decide : 1024 ≤ 2048)))) (by decide : 1024 ≤ 2048))
  let dIn₀ := dIn (0, 0)
  obtain ⟨tInit, tStep, tFin, Q_init, Q_step, Q_fin, Inv, hr', S_c1, hStepPred,
      htI, htS, htF, hTBnd, hQP, hbI, hbS, hbF, hwEx⟩ :=
    sessCoin1Spec_to_coin1Spec (r_A := E.r_base) (initP0 := E.initP0)
      (hybCoinTopEnv w ℓ Pt) E.hLawPt dIn₀ j G_geom SI.toIn SI.inMode hSlotIn hFitIn SI.hFits
      SI.hSmall SI.hSpec SI.hLen4096 E.hInitP0_pres hQFFit hQFSm hTBank1 hwTime1 hSpec
  let R' := tighten1 R tInit tStep tFin; let ws := coinWire ℓ Pt (gameOf G_in) dIn₀ ()
  obtain ⟨hqMax, hwExStep⟩ := flatChain_phase_wEx_bounds E.hqInst hcMapLe hqFLe hwEx
  have hProgB' : ramProgramBits R'.initP + ramProgramBits R'.handleP + ramProgramBits R'.finishP ≤ sessProgBitsCap := hSpec.hProgBits
  have hCallerLe58 : B.skel.numCallers ≤ 58 := by have := B.hCallers; have := j.isLt; omega
  let cEx := chainExtra q nIO ℓ c_acc nIOCoeff quadCoeff j.val
  let prol := E.prol_coin (j.val + 1) j.isLt B.skel.numCallers hCallerLe58 cEx
  obtain ⟨hProlBase, hProlIB, hSubTime, hProlTotB, hFitQPrim, hQ_le, hCallersFit, hCBLe,
      hProgLenSmall, hEllFit, hAbortFit, hSlackLe, hQBPrim, hGuardB⟩ :=
    flatChain_coinClose_prol (nEx := 3) (extra := 1120)
      (uSum := stageInCodeLen w SI.inMode + stageUnitLen E.r_base j hr' R'.initP +
        stageUnitLen E.r_base j hr' R'.handleP + stageUnitLen E.r_base j hr' R'.finishP)
      E G_geom j B hcAccLe (by decide) (by decide)
      (by have hU := stageUnitLen_sum3 (r_A := E.r_base) j hr' R'.initP R'.handleP R'.finishP
          have := SI.hCodeLe; clear * - hU hProgB' this; omega)
      (fun o rc => ambCoinEval1 (hybCoinTopEnv w ℓ Pt).liftCoin R' w RAMMacros.none ws (B.sub o).comp (SI.toIn o rc) qF)
      (fun o q_sub hSub rc =>
        prefixQB_stage1 (prefixQB_loop_coin_ops (Pt := Pt) (w := w) (ℓ := ℓ) R'.handleP
            (stepFuel w R'.tStep R'.tStepK ws.game) ws.game ws.cAOut)
          (fun p₀ hp₀ => suppHalt (S_c1.hInit o rc).1 p₀ hp₀)
          (fun f' s hI gq hqP hgq p hp => let h := suppHalt (S_c1.hStep o f' s hI gq hgq hqP).1 p hp; ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
          (fun _ => (B.sub o).hShort _) (fun _ => B.hPref o q_sub hSub _))
      (fun o rc => ambPrimWords_mono (by clear * - hQP; omega) (flatChain_awAcc_step hwExStep)
        (hybCoin1_chainWords_restrictAnsAt S_c1 hbI hbS hbF hqMax o (B.hAW o ()) rc))
  obtain ⟨g', hQPrim, hTgt, hEqG⟩ :=
    hybGuardCloseCoin1Tight .l3Coin (guardClass0Spec_l3Coin ℓ Pt) E.hPtEq E.hkPt j G_geom
      (shortAnsNonemptyAt_hybS0Cap E.hPtLe) (shortAnsNonemptyAt_mprim E.hPtLe MP E.hP E.hSpqr)
      prol B.skel B.sub hProlBase B.hMatch B.hAIn hSubTime R' hr' ws SI.toIn SI.inMode qF
      Q_init Q_step Q_fin S_c1 (E.Q_P_tot + (c_acc + c_map)) hFitQPrim hCallersFit E.hr_base hEllFit
      (by dsimp only [prol, cEx]; clear * - hProgLenSmall; omega) hAbortFit hQBPrim hGuardB
  exact flat_mprimCoinLeaf_close E.hPtLe MP E.hP E.hSpqr E.J E.hJ1 E.hJ2
    (E.hProlSim_coin (j.val + 1) j.isLt B.skel.numCallers hCallerLe58 cEx)
    (fun p hp rc => by
      rw [← SI.hToInEq p hp rc]
      exact (coin1_sim_eq_runCoin (P := E.P_args) (flatHybCoin_sem E.hPtLe MP E.hP E.hSpqr)
        S_c1 hStepPred htI htS htF hQP p.2 (B.hEq p hp ()) rc).trans rfl)
    hQPrim hTgt hEqG
    (flatChain_closeTime_add hSlackLe (chainCloseCoin1_time_le (j := j) G_geom.hw_hi E.hℓ E.hqInst
      le_rfl hCBLe hqFLe SI.hStepLe hbI hbS hbF hQP hwEx hTBnd hnInSplit hcAccLe hnIOLe hqdLe
      (by simpa [prol, cEx, chainExtra, Nat.add_assoc] using hProlTotB)))
    hQ_le (by have hIB := B.hInstrBits; have hDescB := E.hDescBase
              have hReloc' : relocTransducer1BitsCoinTight R' ≤ c_reloc := hReloc
              have hInCodeLe := SI.hCodeLe; dsimp only [prol, cEx]
              clear * - hIB hProlIB hDescB hReloc' hInCodeLe hCBLe hDTarget; omega)
set_option maxRecDepth 4096 in
/-- Top-level guarded tight-relocation 2-stage PRG distinguisher closer. -/
theorem flatChainCloseCoin2 {D_H : ℕ} {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {In : Type} [BitCodec In] (dIn : (BitVec 256 × BitVec 256) → In) (j : Fin 8)
    {c_acc nIOCoeff quadCoeff extraBits c_reloc qF c_map : ℕ} {R : TwoStageRAMTransducer}
    (SI : FlatStageIn E j (BitVec 256 × BitVec 256) In j.val (topSlot28 w E.slotW) 512)
    {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : FlatSessChainNode E G_in ansG_in n_in qPredIn Unit 0 j.val qF c_acc nIOCoeff quadCoeff
      extraBits A_sem)
    (hReloc : relocTransducer2BitsCoinTight R ≤ c_reloc)
    (hnInBuf : n_in ≤ bufLim) (hnInSplit : n_in ≤ 4 * nIO + 2 ^ 28 * (q + 3))
    (hAnsInLe : ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → ansG_in gq ≤ nAns_in)
    (hnAnsInSplit : nAns_in ≤ 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2) (hcMapLe : c_map ≤ cSum) (hcAccLe : c_acc + c_map ≤ 3 * cSum)
    (hnIOLe : nIOCoeff ≤ 9000) (hqdLe : quadCoeff ≤ 60)
    (hSpec : SessCoin2Spec ℓ Pt G_in ansG_in n_in In w nIO qF c_map
      (sessPhaseTimePrg2 ℓ q qF c_map nIO) R qPredIn (sessPrimAllCapBudget ℓ))
    (hDTarget : D_base + extraBits + c_reloc + 1478500 ≤ D_H) :
    ∃ B_ram : PRGAdversary (BitVec 256 × BitVec 256),
      SessMPrimPrgAdvRAMWithin ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
        D_H (c_pref + sessionPrimCap ℓ qep qInst) B_ram ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        prefixPrgAvg oa_ram (fun y rc' =>
          runCoin2 E.P_args (gameOf G_in) (dIn rc') () w qF c_map R (A_sem y) (SI.toInY y.1 rc'))
          rc =ᵈ B_ram rc := by
  let B := N.coin
  obtain ⟨G_geom, hTH_bank, hwTH, hBuf, hSlotIn, hFitIn, hQFFit, hQFSm⟩ := flatChain_stage_setup E hnInBuf hqFLe
  obtain ⟨hSlotAnsIn, _, hFitAnsIn1, _, _⟩ := flatChain_bufProps E hBuf (flatChain_ansIn_buf hnAnsInSplit)
  obtain ⟨hTBank, hwTime⟩ := stage_timeBank_and_wTime_gen (tBudget := sessPhaseTimePrg2 ℓ q qF c_map nIO)
    E.hℓ E.hqInst le_rfl hTH_bank hwTH hqFLe hcMapLe (by
      unfold sessPhaseTimePrg2
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 8))) _) _) _) le_rfl)
  let dIn₀ := dIn (0, 0)
  obtain ⟨tInit, tPre, tRes, tPost, tCD, tFin, Q_init, Q_pre, Q_res, Q_post, Q_cd, Q_fin,
      InvPre, InvPost, InvFin, hr', S_c2, htI, htPr, htR, htPo, htC, htF, hTBnd, hQP,
      hbI, hbPr, hbR, hbPo, hbC, hbF, hwEx⟩ :=
    sessCoin2Spec_to_coin2Spec (r_A := E.r_base) (initP0 := E.initP0)
      (hybCoinTopEnv w ℓ Pt) E.hLawPt dIn₀ j G_geom SI.toIn SI.inMode hSlotIn hFitIn hAnsInLe
      hSlotAnsIn hFitAnsIn1 SI.hFits SI.hSmall SI.hSpec SI.hLen4096 E.hInitP0_pres hQFFit hQFSm hTBank hwTime hSpec
  let R' := tighten2 R tInit tPre tRes tPost tCD tFin; let ws := coinWire2 ℓ Pt (gameOf G_in) dIn₀ ()
  obtain ⟨hqMax, hwExStep⟩ := flatChain_phase_wEx_bounds E.hqInst hcMapLe hqFLe hwEx
  have hProgB' : ramProgramBits R'.initP + ramProgramBits R'.handlePreP + ramProgramBits R'.resumeP +
      ramProgramBits R'.handlePostP + ramProgramBits R'.chDoneP + ramProgramBits R'.finishP ≤ sessProgBitsCap := hSpec.hProgBits
  have hCallerLe58 : B.skel.numCallers ≤ 58 := by have := B.hCallers; have := j.isLt; omega
  let cEx := chainExtra q nIO ℓ c_acc nIOCoeff quadCoeff j.val
  let prol := E.prol_coin (j.val + 1) j.isLt B.skel.numCallers hCallerLe58 cEx
  obtain ⟨hProlBase, hProlIB, hSubTime, hProlTotB, hFitQPrim, hQ_le, hCallersFit, hCBLe,
      hProgLenSmall, hEllFit, hAbortFit, hSlackLe, hQBPrim, hGuardB⟩ :=
    flatChain_coinClose_prol (nEx := 6) (extra := 1220)
      (uSum := stageInCodeLen w SI.inMode + stageUnitLen E.r_base j hr' R'.initP +
        stageUnitLen E.r_base j hr' R'.handlePreP + stageUnitLen E.r_base j hr' R'.resumeP +
        stageUnitLen E.r_base j hr' R'.handlePostP + stageUnitLen E.r_base j hr' R'.chDoneP +
        stageUnitLen E.r_base j hr' R'.finishP)
      E G_geom j B hcAccLe le_rfl (by decide)
      (by have hU1 := stageUnitLen_sum3 (r_A := E.r_base) j hr' R'.initP R'.handlePreP R'.resumeP
          have hU2 := stageUnitLen_sum3 (r_A := E.r_base) j hr' R'.handlePostP R'.chDoneP R'.finishP
          have := SI.hCodeLe; clear * - hU1 hU2 hProgB' this; omega)
      (fun o rc => ambCoinEval2 (hybCoinTopEnv w ℓ Pt).liftCoin R' w RAMMacros.none ws (B.sub o).comp (SI.toIn o rc) qF qF)
      (fun o q_sub hSub rc => by
        dsimp only [ambCoinEval2]
        exact prefixQB_stage2 (resumeP := R'.resumeP) (chDoneP := R'.chDoneP) (finishP := R'.finishP)
          (tRes := R'.tRes) (tCD := R'.tCD) (tFin := R'.tFin) (in2Bits := ws.cIn₂.encode ())
          (cOut := ws.cOut) (InvPre := InvPre o) (InvPost := InvPost o)
          (fun oa' fuel snap => ambCoinStage1Loop (hybCoinTopEnv w ℓ Pt).liftCoin w RAMMacros.none R'.handlePreP
            (stepFuel w R'.tPre R'.tPreK ws.game) R'.chDoneP R'.tCD ws.game ws.cCh ws.cAOut oa' fuel snap >>=
            ambCoinEval2Cont R' (hybCoinTopEnv w ℓ Pt).liftCoin w RAMMacros.none ws qF)
          (prefixQB_loop_coin_ops (Pt := Pt) (w := w) (ℓ := ℓ) R'.handlePostP
            (stepFuel w R'.tPost R'.tPostK ws.game) ws.game ws.cAOut) (fun _ => qF)
          (fun _ _ _ => by simp only [ambCoinStage1Loop, OracleComp.construct_pure, bind_assoc, pure_bind, ambCoinEval2Cont])
          (fun _ _ _ _ => by simp only [ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc])
          (fun hq _ _ _ => by rcases hq with _ | _ <;>
            simp only [ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc, prefOut_coin, id])
          (fun _ _ _ => by simp only [ambCoinStage1Loop, OracleComp.construct_pure, OracleComp.construct_query_bind])
          (fun gq mx fuel' snap => by
            simp only [ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc]
            congr 1; funext p; rcases p with ⟨_ | ⟨_ | _, _⟩, _⟩ <;>
              simp only [pure_bind, ambCoinEval2Cont, prefixQB_loop_coin_ops, List.tail_nil, List.tail_cons])
          (fun p₀ hp₀ => suppHalt (S_c2.hInit o rc).1 p₀ hp₀)
          (fun fuel' snap hI gq hqP hgq p hp => by
            have hP := suppHalt (S_c2.hPre o fuel' snap hI gq hgq hqP).1 p hp
            match hOut : p.1 with
            | true :: _ =>
                simp only [hOut] at hP ⊢; intro p₂ hp₂
                have h := suppHalt hP.1 p₂ hp₂; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
            | [] | false :: _ =>
                simp only [hOut, List.tail_nil, List.tail_cons] at hP ⊢
                exact ⟨⟨hP.1, by simpa using hP.2.1⟩, hP.2.2⟩)
          (fun f' s hI' gq' hqP' hgq' p₃ hp₃ =>
            let h := suppHalt (S_c2.hPost o f' s hI' gq' hgq' hqP').1 p₃ hp₃; ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
          (fun _ => (B.sub o).hShort _) (fun _ => B.hPref o q_sub hSub _))
      (fun o rc => ambPrimWords_mono (by clear * - hQP; omega) (flatChain_awAcc_step hwExStep)
        (hybCoin2_chainWords_restrictAnsAt S_c2 hbI hbPr hbR hbPo hbC hbF hqMax o (B.hAW o ()) rc))
  obtain ⟨g', hQPrim, hTgt, hEqG⟩ :=
    hybGuardCloseCoin2Tight .l3Coin (guardClass0Spec_l3Coin ℓ Pt) E.hPtEq E.hkPt j G_geom
      (shortAnsNonemptyAt_hybS0Cap E.hPtLe) (shortAnsNonemptyAt_mprim E.hPtLe MP E.hP E.hSpqr)
      prol B.skel B.sub hProlBase B.hMatch B.hAIn hSubTime R' hr' ws SI.toIn SI.inMode qF qF
      Q_init Q_pre Q_res Q_post Q_cd Q_fin S_c2 (E.Q_P_tot + (c_acc + c_map)) hFitQPrim hCallersFit
      E.hr_base hEllFit (by dsimp only [prol, cEx]; clear * - hProgLenSmall; omega) hAbortFit hQBPrim hGuardB
  exact flat_mprimCoinLeaf_close E.hPtLe MP E.hP E.hSpqr E.J E.hJ1 E.hJ2
    (E.hProlSim_coin (j.val + 1) j.isLt B.skel.numCallers hCallerLe58 cEx)
    (fun p hp rc => by
      rw [← SI.hToInEq p hp rc]
      exact (coin2_sim_eq_runCoin2 (P := E.P_args) (flatHybCoin_sem E.hPtLe MP E.hP E.hSpqr)
        S_c2 htI htPr htR htPo htC htF hQP p.2 (B.hEq p hp ()) rc).trans rfl)
    hQPrim hTgt hEqG
    (flatChain_closeTime_add hSlackLe (chainCloseCoin2_time_le (j := j) G_geom.hw_hi E.hℓ E.hqInst
      le_rfl hCBLe hqFLe SI.hStepLe hbI hbPr hbR hbPo hbC hbF hQP hwEx hTBnd hnInSplit hnAnsInSplit
      hcAccLe hnIOLe hqdLe (by simpa [prol, cEx, chainExtra, Nat.add_assoc] using hProlTotB)))
    hQ_le (by have hIB := B.hInstrBits; have hDescB := E.hDescBase
              have hReloc' : relocTransducer2BitsCoinTight R' ≤ c_reloc := hReloc
              have hInCodeLe := SI.hCodeLe; dsimp only [prol, cEx]
              clear * - hIB hProlIB hDescB hReloc' hInCodeLe hCBLe hDTarget; omega)
end WithE

end WithBaseEnv

end FlatChainEngine

/-- Compatibility alias preserving `FlatSessionPrologueChain3.FlatSessBaseEnv` for external callers. -/
abbrev _root_.Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain3.FlatSessBaseEnv
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (MP : ModelPrimBundle ℓ Pt) {w n qep q qInst T_ki D_base c_pref : ℕ} {St : Type}
    (oa_ram : ProbComp (PrefixCtx × St)) (A_sm_ram : PrefixCtx × St → SessAdv ℓ) : Type 1 :=
  FlatSessionPrologueAssembly.FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q)
    (qInst := qInst) (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram
open CryptoGames.FSAEAD.Thm5 (isLookaheadHop slotToHybridHopIndex)
open CryptoGames.LibsignalSession (IdentityKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (prependIdsSlot)
open _root_.CryptoGames.SM (admissibleLastLeakGuesses)
open _root_.CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.LibsignalSession (FsAdv)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_unit_length)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_ckaG_domain
  lawful_fig8DFG_domain lawful_fig8G_domain lawful_fsG_domain lawful_fsPubG_domain
  lawful_prngG_domain lawful_ptPrfG_domain lawful_saltPrfG_domain lawful_slotG_domain)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse
  (FsPrivMixInPreds FsSlotAuthMixInPreds)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSessionMapsAt)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq)
open Computational.Proofs.WordRAM.Session.PrependIdsSlotCompile (allGameQueriesShortOn_of_sub_eq
  lawful_multiSlotWireGA_domain multiSlotWireAnsBudget_le_maxWire prependIdsSlotParams_boundsOK
  prependIdsSlotTransducer prependIdsSlotTransducerOf_bits_lt prependIdsSlotTransducer_len_eq
  prependIdsSlot_sessAdv1Spec runAdv_prependIdsSlot_eqOnAnsAt shortAnsNonemptyAt_multiSlotWireGA
  sigmaAppend_multiSlotWireGA)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (red1Bits red1Len)

/-! ## §1. Parametric Tight Relocation Caps for All `34` Session Reductions -/

section SessionRelocCaps
/-- Fixed root-to-leaf stage + closer + `refuseCorrB0` + `prependIdsSlotTransducer` glue ceiling. -/
@[expose] def flatSessChainGlue : ℕ := 5690000
/-- Parametric tight site-aware relocation bit caps for all `34` Session reductions. -/
structure FlatSessRelocCaps (R : SessionRAMReds) (qep q : ℕ) where
  (c_spkLeakRed c_spkLeakRedU c_hop2PrgRedK c_hop2PrfRedK : ℕ)
  (c_simFig8 c_simDeliverForge c_epoch0Red c_uniformStartRed c_challSimDF : ℕ)
  (c_B_cka c_B_prng c_B_fs c_B_cka_u c_B_prng_u c_B_fs_u : ℕ)
  (c_challSim c_privRedB c_redCKAAuth c_redPRNGAuth c_redFSAuth : ℕ)
  (c_redCKAPriv c_redCKAPrivU c_redPRNGPriv c_redFSPriv c_redFSPrivCoin : ℕ)
  (c_pubRed c_prgRedZero c_multiRed c_slotSaltRed c_lSaltRed : ℕ)
  (c_slotWireRed c_lWireRed c_prgRedAuth c_multiRedAuth : ℕ)
  h_spkLeakRed : relocTransducer1BitsTight R.spk.spkLeakRed ≤ c_spkLeakRed
  h_spkLeakRedU : relocTransducer1BitsTight R.spk.spkLeakRedU ≤ c_spkLeakRedU
  h_hop2PrgRedK : ∀ j < spkSwapHybridCount,
    relocTransducer1BitsCoinTight (R.spk.hop2PrgRedK j) ≤ c_hop2PrgRedK
  h_hop2PrfRedK : ∀ j < spkSwapHybridCount,
    relocTransducer1BitsTight (R.spk.hop2PrfRedK j) ≤ c_hop2PrfRedK
  h_simFig8 : relocTransducer1BitsTight R.simFig8 ≤ c_simFig8
  h_simDeliverForge : relocTransducer1BitsTight R.simDeliverForge ≤ c_simDeliverForge
  h_epoch0Red : relocTransducer1BitsCoinTight R.epoch0Red ≤ c_epoch0Red
  h_uniformStartRed : relocTransducer1BitsCoinTight R.uniformStartRed ≤ c_uniformStartRed
  h_challSimDF : relocTransducer1BitsTight R.challSimDF ≤ c_challSimDF
  h_B_cka : ∀ (tL : Option ℕ) (t : ℕ), t < qep + 3 →
    ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    relocTransducer1BitsTight (R.B_cka tL t) ≤ c_B_cka
  h_B_prng : ∀ (tL : Option ℕ) (t : ℕ), t < qep + 3 →
    ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    relocTransducer1BitsTight (R.B_prng tL t) ≤ c_B_prng
  h_B_fs : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ), j < q → t < qep + 3 →
    ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    relocTransducer1BitsTight (R.B_fs stage la j tL t) ≤ c_B_fs
  h_B_cka_u : ∀ (tL : Option ℕ) (par : Bool), tL ∈ admissibleLastLeakGuesses 4 (qep + 2) →
    relocTransducer1BitsTight (R.B_cka_u tL par) ≤ c_B_cka_u
  h_B_prng_u : ∀ (tL : Option ℕ) (par : Bool) (t : ℕ), tL ∈ admissibleLastLeakGuesses 4 (qep + 2) →
    t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    relocTransducer1BitsTight (R.B_prng_u tL par t) ≤ c_B_prng_u
  h_B_fs_u : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ),
    tL ∈ admissibleLastLeakGuesses 4 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    j < q → relocTransducer1BitsTight (R.B_fs_u stage la j tL par t) ≤ c_B_fs_u
  h_challSim : relocTransducer1BitsTight R.fig8.challSim ≤ c_challSim
  h_privRedB : ∀ i < qep + 2, relocTransducer1BitsTight (R.fig8.privRedB i) ≤ c_privRedB
  h_redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses 3 (qep + 2),
    relocTransducer1BitsTight (R.fig8.redCKAAuth tL) ≤ c_redCKAAuth
  h_redPRNGAuth : ∀ (tL : Option ℕ) (t : ℕ), tL ∈ admissibleLastLeakGuesses 3 (qep + 2) →
    t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    relocTransducer1BitsTight (R.fig8.redPRNGAuth tL t) ≤ c_redPRNGAuth
  h_redFSAuth : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ),
    tL ∈ admissibleLastLeakGuesses 3 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    j ≤ q → relocTransducer1BitsTight (R.fig8.redFSAuth stage la j tL t) ≤ c_redFSAuth
  h_redCKAPriv : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    relocTransducer1BitsTight (R.fig8.redCKAPriv tL i) ≤ c_redCKAPriv
  h_redCKAPrivU : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    relocTransducer1BitsTight (R.fig8.redCKAPrivU tL i) ≤ c_redCKAPrivU
  h_redPRNGPriv : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    relocTransducer1BitsTight (R.fig8.redPRNGPriv tL i) ≤ c_redPRNGPriv
  h_redFSPriv : ∀ i < qep + 2, relocTransducer1BitsTight (R.fig8.redFSPriv i) ≤ c_redFSPriv
  h_redFSPrivCoin : ∀ i < qep + 2,
    relocTransducer1BitsTight (R.fig8.redFSPrivCoin i) ≤ c_redFSPrivCoin
  h_pubRed : relocTransducer1BitsTight R.fs.pubRed ≤ c_pubRed
  h_prgRedZero : ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
    relocTransducer2BitsCoinTight (R.fs.prgRedZero m) ≤ c_prgRedZero
  h_multiRed : ∀ la : Bool, relocTransducer2BitsTight (R.fs.multiRed la) ≤ c_multiRed
  h_slotSaltRed : ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
    relocTransducer1BitsTight (R.fs.slotSaltRed m) ≤ c_slotSaltRed
  h_lSaltRed : relocTransducer1BitsTight R.fs.lSaltRed ≤ c_lSaltRed
  h_slotWireRed : ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
    relocTransducer1BitsTight (R.fs.slotWireRed m) ≤ c_slotWireRed
  h_lWireRed : relocTransducer1BitsTight R.fs.lWireRed ≤ c_lWireRed
  h_prgRedAuth : ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
    relocTransducer2BitsCoinTight (R.fs.prgRedAuth m) ≤ c_prgRedAuth
  h_multiRedAuth : ∀ la : Bool, relocTransducer2BitsTight (R.fs.multiRedAuth la) ≤ c_multiRedAuth
/-- Max relocated bit cost across the FS-AEAD authenticated tail. -/
@[expose] def FlatSessRelocCaps.fsAuthTail {R : SessionRAMReds} {qep q : ℕ}
    (C : FlatSessRelocCaps R qep q) : ℕ :=
  max (C.c_pubRed + C.c_prgRedAuth)
    (C.c_pubRed + C.c_multiRedAuth +
      max (C.c_slotSaltRed + C.c_lSaltRed) (C.c_slotWireRed + C.c_lWireRed))
/-- Max relocated bit cost across the FS-AEAD privacy tail. -/
@[expose] def FlatSessRelocCaps.fsPrivTail {R : SessionRAMReds} {qep q : ℕ}
    (C : FlatSessRelocCaps R qep q) : ℕ :=
  max (C.c_pubRed + C.c_prgRedZero)
    (C.c_pubRed + C.c_multiRed +
      max (C.c_slotSaltRed + C.c_lSaltRed) (C.c_slotWireRed + C.c_lWireRed))
/-- Exact maximum root-to-leaf relocated Session-reduction bit sum across all `35` leaves. -/
@[expose] def FlatSessRelocCaps.maxPathReloc {R : SessionRAMReds} {qep q : ℕ}
    (C : FlatSessRelocCaps R qep q) : ℕ :=
  let fig8Auth := C.c_simFig8 + C.c_challSim +
    max C.c_redCKAAuth (max C.c_redPRNGAuth (C.c_redFSAuth + C.fsAuthTail))
  let fig8Priv := C.c_simFig8 + C.c_privRedB +
    max C.c_redCKAPriv (max C.c_redCKAPrivU (max C.c_redPRNGPriv
      (max C.c_redFSPriv C.c_redFSPrivCoin + C.fsPrivTail)))
  let delForge := C.c_simDeliverForge + C.c_challSimDF +
    max C.c_B_cka (max C.c_B_prng (max (C.c_B_fs + C.fsAuthTail)
      (max C.c_B_cka_u (max C.c_B_prng_u (C.c_B_fs_u + C.fsAuthTail)))))
  let epochCoins := max C.c_epoch0Red C.c_uniformStartRed
  let spk := max (C.c_spkLeakRed + C.c_spkLeakRedU) (max C.c_hop2PrgRedK C.c_hop2PrfRedK)
  max fig8Auth (max fig8Priv (max delForge (max epochCoins spk)))
end SessionRelocCaps

/-! ## §2. Shared Helpers & Full `35`-Leaf Assembly -/

section Full35LeafFlatAssembly
private theorem deqOnAnsAt_prefixAdvAvg_congr_eqOnAnsAt_f {ιW : Type} {W : OracleSpec.{0, 0} ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {bW : W.Domain → ℕ}
    {Y : Type} {oa : ProbComp Y} {D₁ D₂ : Y → OracleComp (unifSpec + W) Bool}
    (h : ∀ y ∈ support oa, eqOnAnsAt (spec := W) bW (D₁ y) (D₂ y)) :
    deqOnAnsAt (spec := W) bW (prefixAdvAvg oa D₂) (prefixAdvAvg oa D₁) := by
  let J : ProbComp (Y × Y) := (fun y => (y, y)) <$> oa
  exact deqOnAnsAt_prefixAdvAvg_of_joint J (by dsimp [J]; rw [Functor.map_map]; simp)
    (by dsimp [J]; rw [Functor.map_map]; simp) D₂ D₁ fun p hp => by
      dsimp only [J] at hp; rw [support_map, Set.mem_image] at hp
      obtain ⟨y, hy, rfl⟩ := hp; exact deqOnAnsAt.of_eqOnAnsAt (h y hy).symm
private theorem advQH_len_le_f {r₀ : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r₀)),
      (advQuerySitesAux pc xs).length + (advHaltSitesAux pc xs).length ≤ xs.length
  | _, [] => le_rfl
  | pc, x :: rest => by
      have ih := advQH_len_le_f (pc + 1) rest
      cases x <;> simp only [advQuerySitesAux, advHaltSitesAux, List.length_cons] <;> omega
private theorem relocTransducer1BitsTight_le_red1_f (R : OracleRAMTransducer) :
    relocTransducer1BitsTight R ≤ red1Bits R + 5372 * red1Len R + 1518 := by
  have := advQH_len_le_f 0 R.initP; have := advQH_len_le_f 0 R.handleP
  have := advQH_len_le_f 0 R.finishP
  unfold relocTransducer1BitsTight relocPhaseBitsTight red1Bits red1Len; omega

section AssemblyHelpers

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_base c_pref : ℕ}
  {St : Type} {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
  (E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
    (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram)

local notation "nIO" => sessionIOBound ℓ qep n
local notation "RatC" => ratchetCostBudgetN q (qep + 1)
local notation "AdpC" => ratchetFsAdapterBudgetN (fsQ q) (qep + 1)
local notation "FsC" => fsRatchetCostBudgetN (fsQ q) (qep + 1)
local notation "Ids" => IdentityKey × IdentityKey

private theorem flatCtx512_unpack (o : E.Ctx) {m : ℕ → ℕ} {r : _} (hInit : E.initP0 o m r) :
    _root_.MainSecurity.unpackWords w m (ctxSlotAddr w E.slotW) 512 =
      BitCodec.encode ((E.ctxOf o).1, (E.ctxOf o).2.1) := by
  have h768 := E.hInitP0_ctx o m r hInit
  rw [← encode_prefixCtx_length (E.ctxOf o)] at h768
  exact unpackWords_ctx512_of_ctx768 (pos_of_ramWordWindow E.hWin) h768

private abbrev flatCaps := sessionGameCaps_gen (n := n) (qep := qep) (q := q) E.hℓ le_rfl

private theorem flatStageIn_sm :
    (∀ d ≤ 8, StageInFits w E.slotW d (.constBits []) ∧ StageInSmall w E.slotW (.constBits [])) ∧
    (∀ d ≤ 8, StageInFits w E.slotW d (.ctxPlusConst 512 []) ∧
      StageInSmall w E.slotW (.ctxPlusConst 512 [])) ∧
    (∀ d ≤ 8, StageInFits w E.slotW d (.ctxPlusConst 768 []) ∧
      StageInSmall w E.slotW (.ctxPlusConst 768 [])) ∧
    (∀ j : Fin 8, StageInFits w E.slotW j.val (.ctxPlusSlot 512 (upGQSlot w E.slotW (j.val + 1)) 256) ∧
      StageInSmall w E.slotW (.ctxPlusSlot 512 (upGQSlot w E.slotW (j.val + 1)) 256)) ∧
    (∀ d ≤ 8, StageInFits w E.slotW d (.ctxPlusSlot 512 (topSlot28 w E.slotW) 512) ∧
      StageInSmall w E.slotW (.ctxPlusSlot 512 (topSlot28 w E.slotW) 512)) ∧
    (∀ d ≤ 8, StageInFits w E.slotW d (.ctxPlusSlot 768 (topSlot28 w E.slotW) 512) ∧
      StageInSmall w E.slotW (.ctxPlusSlot 768 (topSlot28 w E.slotW) 512)) := by
  have hG := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  exact sessionStageIn_fits_and_small hG.1 (hG.2.2.2 768 (le_bufBound_of_le_768 le_rfl)).1

private abbrev mkFlatStageIn {Arg In : Type} [BitCodec Arg] [BitCodec In]
    {j : Fin 8} {initDepth slotAddr slotBits : ℕ}
    (toInY : PrefixCtx → Arg → In) (inMode : StageInMode)
    (hFS : StageInFits w E.slotW j.val inMode ∧ StageInSmall w E.slotW inMode)
    (hCode : stageInCodeLen w inMode ≤ 60) (hStep : stageInStepBound w inMode ≤ 30000)
    (hSpec : ∀ (o : E.Ctx) (x : Arg) (c : RAMCfg (linkRegs rChain E.r_base)),
      InitBelow w (E.initP0 o) initDepth c →
      unpackWords w c.data.mem slotAddr slotBits = BitCodec.encode x →
      stageInBits w E.slotW c.data.mem inMode = BitCodec.encode (toInY (E.ctxOf o) x))
    (hLen : ∀ (o : E.Ctx) (x : Arg), (BitCodec.encode (toInY (E.ctxOf o) x)).length ≤ 4096) :
    FlatStageIn E j Arg In initDepth slotAddr slotBits :=
  ⟨fun o x => toInY (E.ctxOf o) x, toInY, fun p hp x => by rw [E.hJ_ctx p hp],
   inMode, hFS.1, hFS.2, hCode, hStep, hSpec, hLen⟩

private abbrev siIdsUnit (j : Fin 8) :
    FlatStageIn E j Unit (Ids × Unit) (j.val + 1) (upGQSlot w E.slotW (j.val + 1)) 0 :=
  mkFlatStageIn E (fun ctx () => ((ctx.1, ctx.2.1), ())) (.ctxPlusConst 512 [])
    ((flatStageIn_sm E).2.1 j.val (le_of_lt j.isLt))
    (by rw [stageInCodeLen, packBits_nil]; decide) (by rw [stageInStepBound, packBits_nil]; decide)
    (fun o () _ hInit _ => by dsimp only [stageInBits]; rw [flatCtx512_unpack E o hInit.1]; rfl)
    (fun o () => sessionDynIn_len_unit ((E.ctxOf o).1, (E.ctxOf o).2.1))

private abbrev siIdsSeed (j : Fin 8) :
    FlatStageIn E j Unit (Ids × BitVec 256) (j.val + 1) (upGQSlot w E.slotW (j.val + 1)) 0 :=
  mkFlatStageIn E (fun ctx () => ((ctx.1, ctx.2.1), ctx.2.2)) (.ctxPlusConst 768 [])
    ((flatStageIn_sm E).2.2.1 j.val (le_of_lt j.isLt))
    (by rw [stageInCodeLen, packBits_nil]; decide) (by rw [stageInStepBound, packBits_nil]; decide)
    (fun o () _ hInit _ => by
      dsimp only [stageInBits]; rw [E.hInitP0_ctx o _ _ hInit.1, List.append_nil, encode_prefixCtx_eq]; rfl)
    (fun o () => sessionDynIn_len_bv256 ((E.ctxOf o).1, (E.ctxOf o).2.1) (E.ctxOf o).2.2)

private abbrev siIdsRc (j : Fin 8) :
    FlatStageIn E j (BitVec 256 × BitVec 256) (Ids × (BitVec 256 × BitVec 256))
      j.val (topSlot28 w E.slotW) 512 :=
  mkFlatStageIn E (fun ctx rc => ((ctx.1, ctx.2.1), rc))
    (.ctxPlusSlot 512 (topSlot28 w E.slotW) 512)
    ((flatStageIn_sm E).2.2.2.2.1 j.val (le_of_lt j.isLt))
    (by dsimp [stageInCodeLen]; decide) (by dsimp [stageInStepBound]; decide)
    (fun o rc _ hInit hTop => by dsimp only [stageInBits]; rw [flatCtx512_unpack E o hInit.1, hTop]; rfl)
    (fun o rc => sessionDynIn_len_rc ((E.ctxOf o).1, (E.ctxOf o).2.1) rc)

private abbrev siIdsSeedRc (j : Fin 8) :
    FlatStageIn E j (BitVec 256 × BitVec 256) (Ids × (BitVec 256 × (BitVec 256 × BitVec 256)))
      j.val (topSlot28 w E.slotW) 512 :=
  mkFlatStageIn E (fun ctx rc => ((ctx.1, ctx.2.1), (ctx.2.2, rc)))
    (.ctxPlusSlot 768 (topSlot28 w E.slotW) 512)
    ((flatStageIn_sm E).2.2.2.2.2 j.val (le_of_lt j.isLt))
    (by dsimp [stageInCodeLen]; decide) (by dsimp [stageInStepBound]; decide)
    (fun o rc _ hInit hTop => by
      dsimp only [stageInBits]
      rw [E.hInitP0_ctx o _ _ hInit.1, hTop, encode_prefixCtx_eq, List.append_assoc]; rfl)
    (fun o rc => sessionDynIn_len_s_rc ((E.ctxOf o).1, (E.ctxOf o).2.1) (E.ctxOf o).2.2 rc)

private theorem flatCloseSmallNode {D_H : ℕ} {ιW : Type} (W : OracleSpec.{0, 0} ιW)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansW : W.Domain → ℕ) (n_W q_chal_max : ℕ)
    {d q_chal c_acc nIOCoeff quadCoeff extraBits : ℕ}
    {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + W) Bool}
    (N : FlatSessChainNode E W ansW n_W (fun _ => True) Unit 0 d q_chal
      c_acc nIOCoeff quadCoeff extraBits A_sem)
    (hLawW : LawfulBitCodec W.Domain) (hNEW : ShortAnsNonemptyAt W ansW)
    (hSigW : ∀ (wq : W.Domain) (a : W.Range wq), ∃ ansBits : List Bool,
      BitCodec.encode (⟨wq, a⟩ : Σ q', W.Range q') = BitCodec.encode wq ++ ansBits)
    (hAnsLe : ∀ gq : W.Domain, (BitCodec.encode gq).length ≤ n_W → ansW gq ≤ 2 ^ 17)
    (hnW4096 : n_W ≤ 4096) (hq2 : q_chal ≤ 2 * (q + 3)) (hqChal : q_chal ≤ q_chal_max)
    (hcAcc : c_acc ≤ 3 * sessionCostSum ℓ qep qInst) (hnIO : nIOCoeff ≤ 16050)
    (hqd : quadCoeff ≤ 72) (hDTarget : D_base + extraBits + 1407300 ≤ D_H) :
    ∃ B_ram : OracleComp (unifSpec + W) Bool,
      IsQueryBoundP B_ram (fun q' => q' matches .inr _) q_chal_max ∧
      SessMPrimOracleAdvRAMWithin ℓ Pt W ansW MP w (sessionTimeH ℓ qep qInst T_ki n)
        D_H q_chal_max (c_pref + sessionPrimCap ℓ qep qInst) B_ram ∧
      deqOnAnsAt (spec := W) ansW (prefixAdvAvg oa_ram fun y => A_sem y ()) B_ram :=
  flatChainCloseAdv E W ansW (nAns_W := 2 ^ 17) (q_chal_max := q_chal_max) N
    hLawW hNEW hSigW hAnsLe
    (le_trans (Nat.add_le_add_right hnW4096 _) (flatCaps E).2.2.2.2.2.2.2.2.2)
    (Or.inr ⟨hq2, hnW4096, le_rfl⟩) hqChal hcAcc hnIO hqd hDTarget

section WithReds

variable {R : SessionRAMReds} (C : FlatSessRelocCaps R qep q)
  (hSpecs : SessionRedsPhaseSpecs ℓ Pt w (sessionIOBound ℓ qep n) qep q E.P_args.impl R
    (sessionGameAnsBound ℓ qep n) (sessPrimAllCapBudget ℓ))

private abbrev idsDflt : Ids × Unit := ((defaultIdKey, defaultIdKey), ())

private abbrev fsPubRun (R : SessionRAMReds) (A : FsAdv Pt ℓ) (y : PrefixCtx × St) :=
  runAdv E.P_args (FsPubG Pt ℓ) (gameOf (FsG Pt ℓ)) idsDflt () w (fsQ q) (fsQ q)
    AdpC R.fs.pubRed (fun () => A) ((y.1.1, y.1.2.1), ())

private abbrev fsMultiRun (R : SessionRAMReds) (R_multi : TwoStageRAMTransducer)
    (A : FsAdv Pt ℓ) (y : PrefixCtx × St) :=
  runAdv2 E.P_args (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) idsDflt () w (fsQ q) (fsQ q)
    FsC R_multi (fun () => fsPubRun E R A y) ((y.1.1, y.1.2.1), ())

private abbrev mDyn (R : SessionRAMReds) (y : PrefixCtx × St) :=
  dynSessionMapsAt E.P_args w q qep y.1.1 y.1.2.1 R

local notation:max "POut" => sessMPrimLeafPredsEqOn ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
  (D_base + C.maxPathReloc + flatSessChainGlue) q (c_pref + sessionPrimCap ℓ qep qInst)
local notation "FsNode" => fun ex A =>
  FlatSessChainNode E (FsG Pt ℓ) (sessFsAnsCap ℓ q nIO) (sessQueryMaxFs ℓ nIO)
    (sessFsQPred ℓ nIO) Unit 0 4 (fsQ q) (3 * RatC) 6840 52 ex A
local notation "PubNode" => fun ex A =>
  FlatSessChainNode E (FsPubG Pt ℓ) (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ nIO)
    (sessPubQPred ℓ nIO) Unit 0 5 (fsQ q) (3 * RatC + AdpC) 8710 57 ex A
local notation "SlotNode" => fun ex A =>
  FlatSessChainNode E (SlotG Pt ℓ) (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ nIO)
    (sessSlotQPred ℓ nIO) Unit 0 6 (fsQ q) (3 * RatC + AdpC + FsC) 11154 62 ex A
local notation "FsMultiSpec" => fun R_multi =>
  SessAdv2Spec ℓ Pt (FsPubG Pt ℓ) (SlotG Pt ℓ) (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ nIO)
    (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ nIO) (Ids × Unit) w nIO (fsQ q) (fsQ q) FsC
    (sessPhaseTimeMulti ℓ q (fsQ q) FsC nIO) E.P_args.impl R_multi (sessPubQPred ℓ nIO)
    (sessSlotQPred ℓ nIO) (sessPrimAllCapBudget ℓ)
local notation "FsPrgSpec" => fun R_prg =>
  SessCoin2Spec ℓ Pt (FsPubG Pt ℓ) (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ nIO)
    (Ids × (BitVec 256 × BitVec 256)) w nIO (fsQ q) FsC
    (sessPhaseTimePrg2 ℓ q (fsQ q) FsC nIO) R_prg (sessPubQPred ℓ nIO) (sessPrimAllCapBudget ℓ)

include hSpecs in
private theorem flatChainFs_to_slot {extraBits c_multi : ℕ} {R_multi : TwoStageRAMTransducer}
    (hRelMulti : relocTransducer2BitsTight R_multi ≤ c_multi) (hSpecMulti : FsMultiSpec R_multi)
    {A_fs : PrefixCtx × St → FsAdv Pt ℓ} (N4 : FsNode extraBits (fun y () => A_fs y)) :
    Nonempty (PubNode (extraBits + C.c_pubRed + 167000) (fun y () => fsPubRun E R (A_fs y) y) ×
      SlotNode (extraBits + C.c_pubRed + 167000 + c_multi + 230000)
        (fun y () => fsMultiRun E R R_multi (A_fs y) y)) := by
  obtain ⟨_, hcAdp, hcFs, _, _, _, _, _⟩ := sessionLayerBudgets_le (ℓ := ℓ) (qep := qep) E.hqInst
  have hCaps := flatCaps E
  obtain ⟨hnFsB, hnFsH, _, _⟩ := hCaps.2.2.1
  obtain ⟨hnPubB, hnPubH, hnAnsPub0, hTotPub⟩ := hCaps.2.2.2.1
  obtain ⟨_, hnSlotH, hnAnsSlot0, hTotSlot⟩ := hCaps.2.2.2.2.1
  have hFsQ_le : fsQ q ≤ q + 2 := by unfold fsQ; omega
  obtain ⟨N5⟩ := flatChainStep1 E (lawful_fsPubG_domain Pt ℓ E.hLawPt)
    (shortAnsNonemptyAt_of_falseAnsGame (FsPubG Pt ℓ) (sessPubAnsCap_pos ℓ q))
    (nAns_out := sessPubAnsMax ℓ q) idsDflt () ⟨4, by decide⟩ 830 2 2 4 0
    (siIdsUnit E ⟨4, by decide⟩) .unitAIn (N4.toHonest _) C.h_pubRed hnFsB hnFsH
    (fun gq _ _ => sessPubAnsCap_le_max ℓ q gq) hTotPub hnPubH hnAnsPub0 hFsQ_le
    (by decide) (by decide) hcAdp (by unfold sessPhaseTimePub; exact le_rfl) (by decide) hSpecs.pubRed
  obtain ⟨N6⟩ := flatChainStep2 E (lawful_slotG_domain Pt ℓ E.hLawPt)
    (shortAnsNonemptyAt_of_falseAnsGame (SlotG Pt ℓ) (sessSlotAnsCap_pos ℓ))
    (nAns_in := sessPubAnsMax ℓ q) (nAns_out := sessSlotAnsMax ℓ) idsDflt ⟨5, by decide⟩
    (siIdsUnit E ⟨5, by decide⟩) N5 hRelMulti hnPubB hnPubH
    (fun gq _ => sessPubAnsCap_le_max ℓ q gq) (by simpa using hnAnsPub0)
    (fun gq _ _ => sessSlotAnsCap_le_max ℓ gq) hTotSlot hnSlotH (by simpa using hnAnsSlot0)
    hFsQ_le hcFs hSpecMulti
  exact ⟨⟨N5, N6⟩⟩

include hSpecs in
private theorem flatChainFsPrgSalt_one {extraBits m c_prg c_multi : ℕ}
    (hmLt : m < 2 * (fsQ q + maxForwardJumps + 2))
    {R_prg R_multi : TwoStageRAMTransducer}
    (hRelPrg : relocTransducer2BitsCoinTight R_prg ≤ c_prg)
    (hRelMulti : relocTransducer2BitsTight R_multi ≤ c_multi)
    (hSpecPrg : FsPrgSpec R_prg) (hSpecMulti : FsMultiSpec R_multi)
    (hTailPrg : extraBits + C.c_pubRed + c_prg ≤ 1367000 + 3 * 167000 + C.maxPathReloc)
    (hTailSalt : extraBits + C.c_pubRed + c_multi + C.c_slotSaltRed + C.c_lSaltRed ≤
      1367000 + 3 * 167000 + C.maxPathReloc)
    {A_F : PrefixCtx × St → FsAdv Pt ℓ} (N4F : FsNode extraBits (fun y () => A_F y)) :
    (POut).chainPrg (prefixPrgAvg oa_ram fun y rc =>
      runCoin2 E.P_args (gameOf (FsPubG Pt ℓ)) ((defaultIdKey, defaultIdKey), rc) () w (fsQ q)
        FsC R_prg (fun () => fsPubRun E R (A_F y) y) ((y.1.1, y.1.2.1), rc)) ∧
    (POut).saltPrf (prefixPrfAvg oa_ram fun y =>
      runAdv E.P_args SaltPrfG (gameOf (SlotG Pt ℓ)) idsDflt () w (fsQ q) (fsQA q) AdpC
        R.fs.lSaltRed (fun () => runAdv E.P_args (SlotG Pt ℓ) (gameOf (SlotG Pt ℓ)) idsDflt () w
          (fsQ q) (fsQ q) AdpC (R.fs.slotSaltRed m) (fun () => fsMultiRun E R R_multi (A_F y) y)
          ((y.1.1, y.1.2.1), ())) ((y.1.1, y.1.2.1), ())) := by
  obtain ⟨⟨N5F, N6F⟩⟩ := flatChainFs_to_slot E C hSpecs hRelMulti hSpecMulti N4F
  obtain ⟨_, hcAdp, hcFs, _, _, _, hc311, hc331⟩ := sessionLayerBudgets_le (ℓ := ℓ) (qep := qep) E.hqInst
  have hCaps := flatCaps E
  obtain ⟨hnPubB, hnPubH, hnAnsPub0, _⟩ := hCaps.2.2.2.1
  obtain ⟨hnSlotB, hnSlotH, hnAnsSlot0, hTotSlot⟩ := hCaps.2.2.2.2.1
  constructor
  · exact flatChainCloseCoin2 E
      (D_H := D_base + C.maxPathReloc + flatSessChainGlue) (nAns_in := sessPubAnsMax ℓ q)
      (fun rc => ((defaultIdKey, defaultIdKey), rc)) ⟨5, by decide⟩ (siIdsRc E ⟨5, by decide⟩)
      N5F hRelPrg hnPubB hnPubH (fun gq _ => sessPubAnsCap_le_max ℓ q gq)
      (by simpa using hnAnsPub0) (by unfold fsQ; omega) hcFs hc311 (by decide) (by decide) hSpecPrg
      (by unfold flatSessChainGlue; clear * - hTailPrg; omega)
  · have hc331' : 3 * RatC + AdpC + FsC + AdpC + AdpC ≤ 3 * sessionCostSum ℓ qep qInst :=
      le_trans (by ring_nf; exact le_rfl) hc331
    have hFsQ_le : fsQ q ≤ q + 2 := by unfold fsQ; omega
    obtain ⟨N7Salt⟩ := flatChainStep1 E (lawful_slotG_domain Pt ℓ E.hLawPt)
      (shortAnsNonemptyAt_of_falseAnsGame (SlotG Pt ℓ) (sessSlotAnsCap_pos ℓ))
      (nAns_out := sessSlotAnsMax ℓ) idsDflt () ⟨6, by decide⟩ 1030 2 4 4 0
      (siIdsUnit E ⟨6, by decide⟩) .unitAIn (N6F.toHonest _) (C.h_slotSaltRed m hmLt) hnSlotB hnSlotH
      (fun gq _ _ => sessSlotAnsCap_le_max ℓ gq) hTotSlot hnSlotH hnAnsSlot0 hFsQ_le
      (by decide) (by decide) hcAdp (by unfold sessPhaseTimeSlot; exact le_rfl) (by decide)
      (hSpecs.slotSaltRed m hmLt)
    obtain ⟨N8Salt⟩ := flatChainStep1 E lawful_saltPrfG_domain shortAnsNonemptyAt_saltPrfG
      (nAns_out := 2 ^ 17) idsDflt () ⟨7, by decide⟩ 1030 2 4 0 0
      (siIdsUnit E ⟨7, by decide⟩) .unitAIn (N7Salt.toHonest _) C.h_lSaltRed hnSlotB hnSlotH
      (fun _ _ _ => le_rfl) (le_trans (by unfold sessQueryMaxSaltPrf; decide) hCaps.2.2.2.2.2.2.2.2.2)
      (le_trans (by unfold sessQueryMaxSaltPrf; decide) hCaps.2.2.2.2.2.2.2.1)
      hCaps.2.2.2.2.2.2.2.2.1 hFsQ_le (by decide) (by decide) hcAdp
      (by unfold sessPhaseTimeSlot; exact le_rfl) (by decide) hSpecs.lSaltRed
    let ⟨B_ram, _, hW, hD⟩ := flatCloseSmallNode E SaltPrfG saltPrfAnsBudget sessQueryMaxSaltPrf
      (fsQA q) (D_H := D_base + C.maxPathReloc + flatSessChainGlue) N8Salt lawful_saltPrfG_domain
      shortAnsNonemptyAt_saltPrfG sigmaAppend_saltPrfG (fun _ _ => le_rfl)
      (by unfold sessQueryMaxSaltPrf; decide) (by omega) le_rfl hc331' (by decide) (by decide)
      (by unfold flatSessChainGlue; clear * - hTailSalt; omega)
    exact ⟨_, B_ram, AdvEq.refl _, hW, hD⟩

include hSpecs in
private theorem flatChainFsMultiWire_one {extraBits c_multi : ℕ} {R_multi : TwoStageRAMTransducer}
    (hRelMulti : relocTransducer2BitsTight R_multi ≤ c_multi) (hSpecMulti : FsMultiSpec R_multi)
    (hTailMulti : extraBits + C.c_pubRed + c_multi ≤ 1367000 + 3 * 167000 + C.maxPathReloc)
    {A_T : PrefixCtx × St → FsAdv Pt ℓ} (N4T : FsNode extraBits (fun y () => A_T y)) :
    (POut).multiWireOtcca (prefixAdvAvg oa_ram fun y =>
      prependIdsSlot (y.1.1, y.1.2.1) (fsMultiRun E R R_multi (A_T y) y)) := by
  obtain ⟨_, _, _, _, _, _, hc311, _⟩ := sessionLayerBudgets_le (ℓ := ℓ) (qep := qep) E.hqInst
  have hCaps := flatCaps E
  obtain ⟨hnSlotB, hnSlotH, _, _⟩ := hCaps.2.2.2.2.1
  obtain ⟨hnWireH, hnAnsWireH, hTotWire⟩ := hCaps.2.2.2.2.2.1
  have hFsQ_le : fsQ q ≤ q + 2 := by unfold fsQ; omega
  obtain ⟨⟨_, N6T⟩⟩ := flatChainFs_to_slot E C hSpecs hRelMulti hSpecMulti N4T
  have hPrepReloc : relocTransducer1BitsTight (prependIdsSlotTransducer ℓ w nIO) ≤ 1680000 := by
    have h1 := relocTransducer1BitsTight_le_red1_f (prependIdsSlotTransducer ℓ w nIO)
    have h2 := prependIdsSlotTransducerOf_bits_lt
      (prependIdsSlotParams_boundsOK E.hWin E.hℓ E.hqInst E.hW le_rfl)
    rw [prependIdsSlotTransducer_len_eq] at h1
    change red1Bits (prependIdsSlotTransducer ℓ w nIO) < _ at h2; omega
  obtain ⟨N7MW⟩ := flatChainStep1 E (lawful_multiSlotWireGA_domain Pt ℓ E.hLawPt)
    (shortAnsNonemptyAt_multiSlotWireGA Pt ℓ) (nAns_out := sessQueryMaxWire ℓ nIO + 9 * ℓ + 2 ^ 18)
    idsDflt () ⟨6, by decide⟩ 1030 2 4 4 4 (siIdsUnit E ⟨6, by decide⟩) .unitAIn (N6T.toHonest _)
    hPrepReloc hnSlotB hnSlotH (fun gq _ hwq => multiSlotWireAnsBudget_le_maxWire gq hwq)
    hTotWire hnWireH hnAnsWireH hFsQ_le (by decide) (by decide) (Nat.zero_le _)
    (by unfold sessPhaseTimeSlot; exact le_rfl) (by decide)
    (prependIdsSlot_sessAdv1Spec (Pt := Pt) (c_map := 0) E.hLawPt E.hWin E.hℓ E.hqInst E.hW
      (le_rfl : nIO ≤ nIO) hFsQ_le E.P_args.impl
      (shortAnsNonemptyAt_sessPrimAllCapBudget (ℓ := ℓ) E.hPtLe))
  obtain ⟨B_ram, _, hWithin, hDeq⟩ := flatChainCloseAdv E (MultiSlotWireGA Pt ℓ)
    (multiSlotWireAnsBudget ℓ) (D_H := D_base + C.maxPathReloc + flatSessChainGlue)
    (nAns_W := sessQueryMaxWire ℓ nIO + 9 * ℓ + 2 ^ 18) (q_chal_max := fsQA q) N7MW
    (lawful_multiSlotWireGA_domain Pt ℓ E.hLawPt) (shortAnsNonemptyAt_multiSlotWireGA Pt ℓ)
    (sigmaAppend_multiSlotWireGA Pt ℓ) (fun wq hwq => multiSlotWireAnsBudget_le_maxWire wq hwq)
    hTotWire (Or.inl ⟨by unfold fsQ; omega, hnWireH, hnAnsWireH⟩) le_rfl (by omega)
    (by decide) (by decide) (by unfold flatSessChainGlue; clear * - hTailMulti; omega)
  refine ⟨_, B_ram, fun _ => by rfl, hWithin,
    (deqOnAnsAt_prefixAdvAvg_congr_eqOnAnsAt_f fun y hy => ?_).trans hDeq⟩
  have hMem : y ∈ support (Prod.fst <$> E.J) := by rwa [OracleComp.support_eq_of_evalDistEq E.hJ1]
  rw [support_map, Set.mem_image] at hMem; obtain ⟨p, hp, rfl⟩ := hMem
  have hEqSlot := N6T.coin.hEq p hp ()
  exact runAdv_prependIdsSlot_eqOnAnsAt E.hLawPt E.hWin E.hℓ E.hqInst E.hW (le_rfl : nIO ≤ nIO)
    E.P_args (defaultIdKey, defaultIdKey) p.1.1.1 p.1.1.2.1 (fsMultiRun E R R_multi (A_T p.1) p.1)
    (by rw [← hEqSlot]; exact N6T.coin.hQGame p hp ())
    (allGameQueriesShortOn_of_sub_eq (flatHybCoin_sem E.hPtLe MP E.hP E.hSpqr).ambSem.ambShort
      ((N6T.coin.sub p.2).hShort ()) hEqSlot)

include hSpecs in
private theorem flatChainFsSlotAuth {extraBits : ℕ} {A_fs_ext : Bool → Bool → PrefixCtx × St → FsAdv Pt ℓ}
    (hNFs : ∀ stage la : Bool, Nonempty (FsNode extraBits (fun y () => A_fs_ext stage la y)))
    (hbPref : extraBits + C.fsAuthTail ≤ 1367000 + 3 * 167000 + C.maxPathReloc) :
    FsSlotAuthMixInPreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) (min (2 * q) (q + 2))
      POut (fun y => (mDyn E R y).fs) A_fs_ext := by
  unfold FlatSessRelocCaps.fsAuthTail at hbPref
  refine ⟨fun k hk => ?_, fun la => ?_⟩
  · let m := slotToHybridHopIndex (min (2 * q) (q + 2)) k
    have hmLt := slotToHybridHopIndex_lt_fsHopBound (Finset.mem_range.mp hk)
    obtain ⟨N4F⟩ := hNFs false (isLookaheadHop m)
    exact flatChainFsPrgSalt_one E C hSpecs hmLt (C.h_prgRedAuth m hmLt)
      (C.h_multiRedAuth (isLookaheadHop m)) (hSpecs.prgRedAuth m hmLt)
      (hSpecs.multiRedAuth (isLookaheadHop m)) (by omega) (by omega) N4F
  · obtain ⟨N4T⟩ := hNFs true la
    exact flatChainFsMultiWire_one E C hSpecs (C.h_multiRedAuth la) (hSpecs.multiRedAuth la) (by omega) N4T

include hSpecs in
private theorem flatChainFsPriv {extraBits : ℕ} {A_fs_ext : PrefixCtx × St → FsAdv Pt ℓ}
    (N4 : FsNode extraBits (fun y () => A_fs_ext y))
    (hbPref : extraBits + C.fsPrivTail ≤ 1367000 + 3 * 167000 + C.maxPathReloc) :
    FsPrivMixInPreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) (min (2 * q) (q + 2))
      POut (fun y => (mDyn E R y).fs) A_fs_ext := by
  unfold FlatSessRelocCaps.fsPrivTail at hbPref
  refine ⟨fun k hk => ?_, fun la => ?_⟩
  · let m := slotToHybridHopIndex (min (2 * q) (q + 2)) k
    have hmLt := slotToHybridHopIndex_lt_fsHopBound (Finset.mem_range.mp hk)
    exact flatChainFsPrgSalt_one E C hSpecs hmLt (C.h_prgRedZero m hmLt)
      (C.h_multiRed (isLookaheadHop m)) (hSpecs.prgRedZero m hmLt)
      (hSpecs.multiRed (isLookaheadHop m)) (by omega) (by omega) N4
  · exact flatChainFsMultiWire_one E C hSpecs (C.h_multiRed la) (hSpecs.multiRed la) (by omega) N4

section WithF8Node

variable {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
  [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
  {ansG_in : G_in.Domain → ℕ} {qPredIn : G_in.Domain → Prop}
  {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
  {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + G_in) Bool}

private theorem flatStepCloseSmall {ιW : Type} (W : OracleSpec.{0, 0} ιW)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [∀ t, Inhabited (W t)]
    (ansW : W.Domain → ℕ) (n_W q_chal_max : ℕ) {qOut c_reloc extraBits : ℕ}
    {R_op : OracleRAMTransducer}
    (hLawW : LawfulBitCodec W.Domain) (hNEW : ShortAnsNonemptyAt W ansW)
    (hSigW : ∀ (wq : W.Domain) (a : W.Range wq), ∃ ansBits : List Bool,
      BitCodec.encode (⟨wq, a⟩ : Σ q', W.Range q') = BitCodec.encode wq ++ ansBits)
    (hAnsW : ∀ wq, ansW wq ≤ 2 ^ 17) (hnW : n_W ≤ 4096)
    (N_in : FlatSessChainNodeHonest E G_in ansG_in (sessQueryMaxF8 ℓ nIO) qPredIn Unit 0
      ansPredIn 3 q (0 + RatC + RatC) 4438 35 extraBits A_sem)
    (hRel : relocTransducer1BitsTight R_op ≤ c_reloc)
    (hq2 : qOut ≤ 2 * (q + 3)) (hqOut : qOut ≤ q_chal_max)
    (hPath : extraBits + c_reloc ≤ 1367000 + 2 * 167000 + C.maxPathReloc)
    (hSpec : SessAdv1Spec ℓ Pt G_in W ansG_in (sessQueryMaxF8 ℓ nIO) ansW n_W (Ids × Unit)
      Unit () .unitAIn w nIO q qOut RatC (sessPhaseTimeStd ℓ q q RatC nIO)
      E.P_args.impl R_op qPredIn (fun _ => True) ansPredIn (sessPrimAllCapBudget ℓ)) :
    let D := fun y : PrefixCtx × St => runAdv E.P_args W (gameOf G_in) idsDflt () w q qOut
      RatC R_op (A_sem y) ((y.1.1, y.1.2.1), ())
    ∃ A' B_ram : OracleComp (unifSpec + W) Bool,
      AdvEq (prefixAdvAvg oa_ram D) A' ∧
      IsQueryBoundP B_ram (fun q' => q' matches .inr _) q_chal_max ∧
      SessMPrimOracleAdvRAMWithin ℓ Pt W ansW MP w (sessionTimeH ℓ qep qInst T_ki n)
        (D_base + C.maxPathReloc + flatSessChainGlue) q_chal_max
        (c_pref + sessionPrimCap ℓ qep qInst) B_ram ∧
      deqOnAnsAt (spec := W) ansW A' B_ram := by
  have hcRat := (sessionLayerBudgets_le (ℓ := ℓ) (qep := qep) E.hqInst).1
  have hCaps := flatCaps E
  obtain ⟨hnF8B, hnF8H, _, _⟩ := hCaps.2.1
  obtain ⟨N_w⟩ := flatChainStep1 E hLawW hNEW (nAns_out := 2 ^ 17) idsDflt () ⟨3, by decide⟩
    1024 8 2 0 0 (siIdsUnit E ⟨3, by decide⟩) .unitAIn N_in hRel hnF8B hnF8H
    (fun wq _ _ => hAnsW wq) (le_trans (Nat.add_le_add_right hnW _) hCaps.2.2.2.2.2.2.2.2.2)
    (le_trans hnW hCaps.2.2.2.2.2.2.2.1) hCaps.2.2.2.2.2.2.2.2.1 (by omega)
    (by decide) le_rfl hcRat (by unfold sessPhaseTimeStd; exact le_rfl) (by decide) hSpec
  obtain ⟨B_ram, hQB, hW, hD⟩ := flatCloseSmallNode E W ansW n_W q_chal_max
    (D_H := D_base + C.maxPathReloc + flatSessChainGlue) N_w hLawW hNEW hSigW
    (fun wq _ => hAnsW wq) hnW hq2 hqOut
    (le_trans (by omega : 0 + RatC + RatC + RatC ≤ 3 * RatC) (Nat.mul_le_mul_left 3 hcRat))
    (by decide) (by decide) (by unfold flatSessChainGlue; clear * - hPath; omega)
  exact ⟨_, B_ram, AdvEq.refl _, hQB, hW, hD⟩

private theorem flatCloseCka {qOut c_reloc extraBits : ℕ} {R_op : OracleRAMTransducer}
    (N_in : FlatSessChainNodeHonest E G_in ansG_in (sessQueryMaxF8 ℓ nIO) qPredIn Unit 0
      ansPredIn 3 q (0 + RatC + RatC) 4438 35 extraBits A_sem)
    (hRel : relocTransducer1BitsTight R_op ≤ c_reloc) (hqOut : qOut ≤ 2 + 2 * q)
    (hPath : extraBits + c_reloc ≤ 1367000 + 2 * 167000 + C.maxPathReloc)
    (hSpec : SessAdv1Spec ℓ Pt G_in (CkaG Pt) ansG_in (sessQueryMaxF8 ℓ nIO) ckaAnsBudget
      sessQueryMaxCka (Ids × Unit) Unit () .unitAIn w nIO q qOut RatC
      (sessPhaseTimeStd ℓ q q RatC nIO) E.P_args.impl R_op qPredIn (fun _ => True)
      ansPredIn (sessPrimAllCapBudget ℓ)) :
    (POut).cka (prefixAdvAvg oa_ram fun y => runAdv E.P_args (CkaG Pt) (gameOf G_in) idsDflt () w
      q qOut RatC R_op (A_sem y) ((y.1.1, y.1.2.1), ())) := by
  obtain ⟨A', B_ram, hA, hQB, hW, hD⟩ := flatStepCloseSmall E C (CkaG Pt) ckaAnsBudget
    sessQueryMaxCka (2 + 2 * q) (lawful_ckaG_domain Pt E.hLawPt) (shortAnsNonemptyAt_ckaG E.hPtLe)
    sigmaAppend_ckaG (fun _ => le_rfl) (by unfold sessQueryMaxCka; decide) N_in hRel (by omega)
    hqOut hPath hSpec
  exact ⟨A', B_ram, hA, isQueryBoundP_mono_pred hQB (by rintro (_ | _) h <;> simp at h ⊢) le_rfl, hW, hD⟩

private theorem flatClosePrng {qOut c_reloc extraBits : ℕ} {R_op : OracleRAMTransducer}
    (N_in : FlatSessChainNodeHonest E G_in ansG_in (sessQueryMaxF8 ℓ nIO) qPredIn Unit 0
      ansPredIn 3 q (0 + RatC + RatC) 4438 35 extraBits A_sem)
    (hRel : relocTransducer1BitsTight R_op ≤ c_reloc) (hqOut : qOut ≤ min (2 + 2 * q) (q + 3))
    (hPath : extraBits + c_reloc ≤ 1367000 + 2 * 167000 + C.maxPathReloc)
    (hSpec : SessAdv1Spec ℓ Pt G_in (PrngG Pt) ansG_in (sessQueryMaxF8 ℓ nIO) prngAnsBudget
      sessQueryMaxPrng (Ids × Unit) Unit () .unitAIn w nIO q qOut RatC
      (sessPhaseTimeStd ℓ q q RatC nIO) E.P_args.impl R_op qPredIn (fun _ => True)
      ansPredIn (sessPrimAllCapBudget ℓ)) :
    (POut).prng (prefixAdvAvg oa_ram fun y => runAdv E.P_args (PrngG Pt) (gameOf G_in) idsDflt () w
      q qOut RatC R_op (A_sem y) ((y.1.1, y.1.2.1), ())) := by
  obtain ⟨A', B_ram, hA, hQB, hW, hD⟩ := flatStepCloseSmall E C (PrngG Pt) prngAnsBudget
    sessQueryMaxPrng (min (2 + 2 * q) (q + 3)) (lawful_prngG_domain Pt E.hLawPt)
    shortAnsNonemptyAt_prngG sigmaAppend_prngG (fun _ => le_rfl) (by unfold sessQueryMaxPrng; decide)
    N_in hRel (by omega) hqOut hPath hSpec
  exact ⟨A', B_ram, hA, isQueryBoundP_mono_pred hQB (by rintro (_ | _) h <;> simp at h ⊢) le_rfl, hW, hD⟩

private theorem flatStepFsNode (k_io : ℕ) {c_reloc extraBits tB : ℕ} {R_op : OracleRAMTransducer}
    (N_in : FlatSessChainNodeHonest E G_in ansG_in (sessQueryMaxF8 ℓ nIO) qPredIn Unit 0
      ansPredIn 3 q (0 + RatC + RatC) 4438 35 extraBits A_sem)
    (hRel : relocTransducer1BitsTight R_op ≤ c_reloc) (hkIO : k_io ≤ 1024)
    (htB : tB ≤ 65536 * RatC + 8 * 2 ^ 40 * (q + 3) ^ 2 +
      2 ^ 24 * (q + 2) * (ℓ + 1) + k_io * (q + 1) * (nIO + 1) + 1024)
    (hSpec : SessAdv1Spec ℓ Pt G_in (FsG Pt ℓ) ansG_in (sessQueryMaxF8 ℓ nIO)
      (sessFsAnsCap ℓ q nIO) (sessQueryMaxFs ℓ nIO) (Ids × Unit) Unit () .unitAIn w nIO
      q (fsQ q) RatC tB E.P_args.impl R_op qPredIn (sessFsQPred ℓ nIO)
      ansPredIn (sessPrimAllCapBudget ℓ)) :
    Nonempty (FsNode (extraBits + c_reloc + 167000)
      (fun y () => runAdv E.P_args (FsG Pt ℓ) (gameOf G_in) idsDflt () w q (fsQ q) RatC
        R_op (A_sem y) ((y.1.1, y.1.2.1), ()))) := by
  have hcRat := (sessionLayerBudgets_le (ℓ := ℓ) (qep := qep) E.hqInst).1
  have hCaps := flatCaps E
  obtain ⟨hnF8B, hnF8H, _, _⟩ := hCaps.2.1
  obtain ⟨_, hnFsH, hnAnsFsH, hTotFs⟩ := hCaps.2.2.1
  obtain ⟨N_fs⟩ := flatChainStep1 E (lawful_fsG_domain Pt ℓ E.hLawPt)
    (shortAnsNonemptyAt_of_falseAnsGame (FsG Pt ℓ) (sessFsAnsCap_pos ℓ q nIO))
    (nAns_out := sessFsAnsMax ℓ q nIO) idsDflt () ⟨3, by decide⟩ k_io 8 2 2 2
    (siIdsUnit E ⟨3, by decide⟩) .unitAIn N_in hRel hnF8B hnF8H
    (fun gq _ _ => sessFsAnsCap_le_max ℓ q nIO gq) hTotFs hnFsH hnAnsFsH (by omega)
    (by clear * - hkIO; omega) le_rfl hcRat htB (by decide) hSpec
  have h0Rat3 : 0 + RatC + RatC + RatC = 3 * RatC := by ring
  rw [h0Rat3] at N_fs
  exact ⟨N_fs.mono le_rfl (by clear * - hkIO; omega) le_rfl le_rfl⟩

end WithF8Node

private theorem flatClosePtPrf {d q_chal c_acc nIOC quadC extraBits : ℕ}
    {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + PtPrfG Pt) Bool}
    (N : FlatSessChainNode E (PtPrfG Pt) ptPrfAnsBudget sessQueryMaxPtPrf (fun _ => True)
      Unit 0 d q_chal c_acc nIOC quadC extraBits A_sem)
    (hqC : q_chal ≤ q + 1) (hcA : c_acc ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnI : nIOC ≤ 16050) (hqd : quadC ≤ 72) (hDT : extraBits ≤ C.maxPathReloc + 4282700) :
    (POut).extractPrf (prefixPrfAvg oa_ram fun y => A_sem y ()) := by
  obtain ⟨B_ram, _, hWithin, hDeq⟩ := flatCloseSmallNode E (PtPrfG Pt) ptPrfAnsBudget
    sessQueryMaxPtPrf (q + 1) (D_H := D_base + C.maxPathReloc + flatSessChainGlue) N
    (lawful_ptPrfG_domain Pt E.hLawPt) shortAnsNonemptyAt_ptPrfG sigmaAppend_ptPrfG
    (fun _ _ => le_rfl) (by unfold sessQueryMaxPtPrf; decide) (by omega) hqC hcA hnI hqd
    (by unfold flatSessChainGlue; clear * - hDT; omega)
  exact ⟨_, B_ram, AdvEq.refl _, hWithin, hDeq⟩

include hSpecs in
private theorem flatCloseFig8Priv_branch
    (N_simF8 : FlatSessChainNode E (Fig8G Pt ℓ) (sessFig8AnsCap ℓ q nIO) (sessQueryMaxF8 ℓ nIO)
      (sessFig8QPred ℓ nIO) Unit 0 2 q (0 + RatC) (283 + 2401) (1 + 17)
      (1367000 + C.c_simFig8 + 167000)
      (fun y () => runAdv E.P_args (Fig8G Pt ℓ) (gameOf (SessG ℓ)) idsDflt () w q q RatC
        R.simFig8 (fun () => refuseCorrB0 (A_sm_ram y)) ((y.1.1, y.1.2.1), ())))
    (hMaxFig8Priv : C.c_simFig8 + C.c_privRedB +
      max C.c_redCKAPriv (max C.c_redCKAPrivU (max C.c_redPRNGPriv
        (max C.c_redFSPriv C.c_redFSPrivCoin + C.fsPrivTail))) ≤ C.maxPathReloc)
    (i : ℕ) (hi : i ∈ Finset.range (qep + 2)) :
    let A_priv := fun y : PrefixCtx × St =>
      (mDyn E R y).fig8.privRedB i ((mDyn E R y).simFig8 (refuseCorrB0 (A_sm_ram y)))
    (∀ tL ∈ admissibleLastLeakGuesses 3 i,
      (POut).cka (prefixAdvAvg oa_ram fun y => (mDyn E R y).fig8.redCKAPriv tL i (A_priv y)) ∧
      (POut).cka (prefixAdvAvg oa_ram fun y => (mDyn E R y).fig8.redCKAPrivU tL i (A_priv y)) ∧
      (POut).prng (prefixAdvAvg oa_ram fun y => (mDyn E R y).fig8.redPRNGPriv tL i (A_priv y))) ∧
    FsPrivMixInPreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) (min (2 * q) (q + 2))
      POut (fun y => (mDyn E R y).fs) (fun y => (mDyn E R y).fig8.redFSPriv i (A_priv y)) ∧
    FsPrivMixInPreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) (min (2 * q) (q + 2))
      POut (fun y => (mDyn E R y).fs) (fun y => (mDyn E R y).fig8.redFSPrivCoin i (A_priv y)) := by
  intro A_priv
  have hiLt : i < qep + 2 := by have := Finset.mem_range.mp hi; omega
  have hcRat := (sessionLayerBudgets_le (ℓ := ℓ) (qep := qep) E.hqInst).1
  obtain ⟨hnF8B, hnF8H, hnAnsF8H, hTotF8⟩ := (flatCaps E).2.1
  obtain ⟨N_priv⟩ := flatChainStep1 E (lawful_fig8G_domain Pt ℓ E.hLawPt)
    (shortAnsNonemptyAt_of_falseAnsGame (Fig8G Pt ℓ) (sessFig8AnsCap_pos ℓ q nIO))
    (nAns_out := sessFig8AnsMax ℓ q nIO) idsDflt () ⟨2, by decide⟩ 700 8 2 2 2
    (siIdsUnit E ⟨2, by decide⟩) .unitAIn (N_simF8.toHonest _) (C.h_privRedB i hiLt) hnF8B hnF8H
    (fun gq _ _ => sessFig8AnsCap_le_max ℓ q nIO gq) hTotF8 hnF8H hnAnsF8H (by omega)
    (by decide) le_rfl hcRat (by unfold sessPhaseTimeK; exact le_rfl) (by decide)
    (hSpecs.privRedB i hiLt)
  let closePriv := fun {c_r} {R_p} hRel hPath hSpec =>
    let ⟨N_fs⟩ := flatStepFsNode E 930 (N_priv.toHonest (fun _ _ => True)) (c_reloc := c_r) (R_op := R_p)
      (tB := sessPhaseTimeK 930 ℓ q q RatC nIO) hRel (by decide) (by unfold sessPhaseTimeK; exact le_rfl) hSpec
    flatChainFsPriv E C hSpecs N_fs hPath
  exact ⟨fun tL htL =>
    ⟨flatCloseCka E C (N_priv.toHonest _) (C.h_redCKAPriv tL i hiLt htL) (by omega)
        (by clear * - hMaxFig8Priv; omega) (hSpecs.redCKAPriv tL i hiLt htL),
     flatCloseCka E C (N_priv.toHonest _) (C.h_redCKAPrivU tL i hiLt htL) (by omega)
        (by clear * - hMaxFig8Priv; omega) (hSpecs.redCKAPrivU tL i hiLt htL),
     flatClosePrng E C (N_priv.toHonest _) (C.h_redPRNGPriv tL i hiLt htL) (by omega)
        (by clear * - hMaxFig8Priv; omega) (hSpecs.redPRNGPriv tL i hiLt htL)⟩,
    closePriv (C.h_redFSPriv i hiLt) (by clear * - hMaxFig8Priv; omega) (hSpecs.redFSPriv i hiLt),
    closePriv (C.h_redFSPrivCoin i hiLt) (by clear * - hMaxFig8Priv; omega) (hSpecs.redFSPrivCoin i hiLt)⟩

include hSpecs in
private theorem flatCloseSpk_branches
    (hMaxSpk : max (C.c_spkLeakRed + C.c_spkLeakRedU) (max C.c_hop2PrgRedK C.c_hop2PrfRedK) ≤
      C.maxPathReloc) :
    (POut).extractPrf (prefixPrfAvg oa_ram fun y => (mDyn E R y).spk.spkLeakRed y.1.2.2 (A_sm_ram y)) ∧
    (POut).extractPrf (prefixPrfAvg oa_ram fun y =>
      (mDyn E R y).spk.spkLeakRedU ((mDyn E R y).spk.spkLeakRed · (A_sm_ram y))) ∧
    (∀ j ∈ Finset.range spkSwapHybridCount,
      (POut).expandPrg (prefixPrgAvg oa_ram fun y => (mDyn E R y).spk.hop2PrgRedK j y.1.2.2 (A_sm_ram y))) ∧
    (∀ j ∈ Finset.range spkSwapHybridCount,
      (POut).extractPrf (prefixPrfAvg oa_ram fun y => (mDyn E R y).spk.hop2PrfRedK j y.1.2.2 (A_sm_ram y))) := by
  obtain ⟨_, _, _, hcSpk, hcSpU, hcSpkSum, _, _⟩ :=
    sessionLayerBudgets_le (ℓ := ℓ) (qep := qep) E.hqInst
  have hCaps := flatCaps E
  obtain ⟨hnRedB, hnRed1⟩ := hCaps.1
  have hnRed4 : nIO ≤ 4 * nIO + 2 ^ 28 * (q + 3) :=
    le_trans hnRed1 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide)) _)
  have hAns217 := hCaps.2.2.2.2.2.2.2.2.1; have hCap5 := hCaps.2.2.2.2.2.2.2.2.2
  have hPtPrf0 : sessQueryMaxPtPrf ≤ 0 * nIO + 2 ^ 28 * (q + 3) :=
    le_trans (by unfold sessQueryMaxPtPrf; decide) hCaps.2.2.2.2.2.2.2.1
  have hPtPrfC := le_trans (by unfold sessQueryMaxPtPrf; decide : sessQueryMaxPtPrf + 2 ^ 17 ≤ _) hCap5
  have hqLe : q ≤ q + 2 := by omega
  let N₀ := flatChainBase E
  let stepPtPrf := fun {qOut c_r} {R_op} hRel (hqO : qOut ≤ q + 1) (hPath : c_r ≤ C.maxPathReloc) hSpec =>
    let ⟨N⟩ := flatChainStep1 E (lawful_ptPrfG_domain Pt E.hLawPt) shortAnsNonemptyAt_ptPrfG
      (nAns_out := 2 ^ 17) ((defaultIdKey, defaultIdKey), (0 : BitVec 256)) () ⟨0, by decide⟩
      1024 8 1 0 0 (siIdsSeed E ⟨0, by decide⟩) .unitAIn (N₀.toHonest (fun _ _ => True)) (c_reloc := c_r)
      (qOut := qOut) (c_map := spkHopBudgetN q qep ℓ)
      (tBudget := sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) nIO) (R := R_op) hRel
      hnRedB hnRed1 (fun _ _ _ => le_rfl) hPtPrfC hPtPrf0 hAns217
      hqLe (by decide) le_rfl hcSpk (by unfold sessPhaseTimeStd; exact le_rfl) (by decide) hSpec
    flatClosePtPrf E C N hqO (by omega) (by decide) (by decide) (by clear * - hPath; omega)
  refine ⟨stepPtPrf C.h_spkLeakRed le_rfl (by clear * - hMaxSpk; omega) hSpecs.spkLeakRed, ?_,
    fun j hj => ?_, fun j hj => stepPtPrf (C.h_hop2PrfRedK j (Finset.mem_range.mp hj)) (by omega)
      (by clear * - hMaxSpk; omega) (hSpecs.hop2PrfRedK j (Finset.mem_range.mp hj))⟩
  · have hSM := flatStageIn_sm E
    obtain ⟨N_spk1⟩ := flatChainStep1 E (lawful_ptPrfG_domain Pt E.hLawPt)
      shortAnsNonemptyAt_ptPrfG (nAns_out := 2 ^ 17) (outIn := BitVec 256) (outInLen := 256)
      ((defaultIdKey, defaultIdKey), (0 : BitVec 256)) () ⟨0, by decide⟩ 1024 8 1 0 0
      (mkFlatStageIn E (fun ctx x => ((ctx.1, ctx.2.1), x))
        (.ctxPlusSlot 512 (upGQSlot w E.slotW 1) 256) (hSM.2.2.2.1 ⟨0, by decide⟩)
        (by dsimp [stageInCodeLen]; decide) (by dsimp [stageInStepBound]; decide)
        (fun o x _ hInit hx => by dsimp only [stageInBits]; rw [flatCtx512_unpack E o hInit.1, hx]; rfl)
        (fun o x => sessionDynIn_len_bv256 ((E.ctxOf o).1, (E.ctxOf o).2.1) x))
      .unitAIn (N₀.toHonest _) C.h_spkLeakRed hnRedB hnRed1 (fun _ _ _ => le_rfl) hPtPrfC hPtPrf0
      hAns217 hqLe (by decide) le_rfl hcSpk (by unfold sessPhaseTimeStd; exact le_rfl) (by decide)
      hSpecs.spkLeakRed
    obtain ⟨N_spk2⟩ := flatChainStep1 E (lawful_ptPrfG_domain Pt E.hLawPt)
      shortAnsNonemptyAt_ptPrfG (nAns_out := 2 ^ 17) (outIn := Unit) (outInLen := 0)
      () (0 : BitVec 256) ⟨1, by decide⟩ 1024 8 0 0 0
      (mkFlatStageIn E (fun _ () => ()) (.constBits []) (hSM.1 1 (by decide))
        (by rw [stageInCodeLen, packBits_nil]; decide) (by rw [stageInStepBound, packBits_nil]; decide)
        (fun _ () _ _ _ => rfl) (fun _ () => by rw [encode_unit_length]; decide))
      (.slotAIn 256) (N_spk1.toHonest _) C.h_spkLeakRedU
      (le_trans (by unfold sessQueryMaxPtPrf; decide) hCaps.2.2.2.2.2.2.1) hPtPrf0
      (fun _ _ _ => le_rfl) hPtPrfC hPtPrf0 hAns217 (by omega) (by decide) le_rfl hcSpU
      (by unfold sessPhaseTimeStd; exact le_rfl) (by decide) hSpecs.spkLeakRedU
    exact flatClosePtPrf E C N_spk2 le_rfl (by omega) (by decide) (by decide)
      (by clear * - hMaxSpk; omega)
  · have hjLt : j < spkSwapHybridCount := Finset.mem_range.mp hj
    exact flatChainCloseCoin1 E (D_H := D_base + C.maxPathReloc + flatSessChainGlue)
      (fun rc => ((defaultIdKey, defaultIdKey), ((0 : BitVec 256), rc)))
      ⟨0, by decide⟩ (siIdsSeedRc E ⟨0, by decide⟩) (N₀.toHonest _) (C.h_hop2PrgRedK j hjLt)
      hnRedB hnRed4 hqLe hcSpk (by omega) (by decide) (by decide) (hSpecs.hop2PrgRedK j hjLt)
      (by unfold flatSessChainGlue; clear * - hMaxSpk; omega)

end WithReds

end AssemblyHelpers

/-- **Full `35`-Leaf Tight-Relocation Session Chain Assembly** for any Bank-`0..3`
`FlatSessBaseEnv`: closes all `11` fields of `SessMixMapsPurePreds` directly into
`sessMPrimLeafPredsEqOn` at description-bit bound `D_base + C.maxPathReloc + flatSessChainGlue`. -/
theorem flatSessMixMapsPurePreds
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_base c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram)
    {R : SessionRAMReds} (C : FlatSessRelocCaps R qep q)
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w (sessionIOBound ℓ qep n) qep q E.P_args.impl R
      (sessionGameAnsBound ℓ qep n) (sessPrimAllCapBudget ℓ)) :
    SessMixMapsPurePreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) qep q (fun o => o.1.2.2)
      (sessMPrimLeafPredsEqOn ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
        (D_base + C.maxPathReloc + flatSessChainGlue) q (c_pref + sessionPrimCap ℓ qep qInst))
      (fun y => dynSessionMapsAt E.P_args w q qep y.1.1 y.1.2.1 R) A_sm_ram := by
  let nIO := sessionIOBound ℓ qep n
  let D_H := D_base + C.maxPathReloc + flatSessChainGlue
  have hcRat := (sessionLayerBudgets_le (ℓ := ℓ) (qep := qep) E.hqInst).1
  have hCaps := flatCaps E
  obtain ⟨hnRedB, hnRed1⟩ := hCaps.1
  have hnRed4 : nIO ≤ 4 * nIO + 2 ^ 28 * (q + 3) :=
    le_trans hnRed1 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide)) _)
  obtain ⟨hnF8B, hnF8H, hnAnsF8H, hTotF8⟩ := hCaps.2.1
  have hNEF8 := shortAnsNonemptyAt_of_falseAnsGame (Fig8G Pt ℓ) (sessFig8AnsCap_pos ℓ q nIO)
  have hNEDF := shortAnsNonemptyAt_of_falseAnsGame (Fig8DFG Pt ℓ) (sessFig8DFAnsCap_pos ℓ q nIO)
  have hqLe : q ≤ q + 2 := by omega
  obtain ⟨N_ref⟩ := flatChainRefuse E (flatChainBase E)
  obtain ⟨N_simF8⟩ := flatChainStep1 E (lawful_fig8G_domain Pt ℓ E.hLawPt) hNEF8
    (nAns_out := sessFig8AnsMax ℓ q nIO) idsDflt () ⟨1, by decide⟩ 1024 8 1 2 2
    (siIdsUnit E ⟨1, by decide⟩) .unitAIn N_ref C.h_simFig8 hnRedB hnRed1
    (fun gq _ _ => sessFig8AnsCap_le_max ℓ q nIO gq) hTotF8 hnF8H hnAnsF8H hqLe
    (by decide) le_rfl hcRat (by unfold sessPhaseTimeStd; exact le_rfl) (by decide) hSpecs.simFig8
  obtain ⟨N_challF8⟩ := flatChainStep1 E (lawful_fig8G_domain Pt ℓ E.hLawPt) hNEF8
    (nAns_out := sessFig8AnsMax ℓ q nIO) idsDflt () ⟨2, by decide⟩ 700 8 2 2 2
    (siIdsUnit E ⟨2, by decide⟩) .unitAIn (N_simF8.toHonest _) C.h_challSim hnF8B hnF8H
    (fun gq _ _ => sessFig8AnsCap_le_max ℓ q nIO gq) hTotF8 hnF8H hnAnsF8H hqLe
    (by decide) le_rfl hcRat (by unfold sessPhaseTimeK; exact le_rfl) (by decide) hSpecs.challSim
  obtain ⟨N_simDF⟩ := flatChainStep1 E (lawful_fig8DFG_domain Pt ℓ E.hLawPt) hNEDF
    (nAns_out := sessFig8AnsMax ℓ q nIO) idsDflt () ⟨1, by decide⟩ 1024 8 1 2 2
    (siIdsUnit E ⟨1, by decide⟩) .unitAIn N_ref C.h_simDeliverForge hnRedB hnRed1
    (fun gq _ _ => sessFig8DFAnsCap_le_max ℓ q nIO gq) hTotF8 hnF8H hnAnsF8H hqLe
    (by decide) le_rfl hcRat (by unfold sessPhaseTimeStd; exact le_rfl) (by decide)
    hSpecs.simDeliverForge
  obtain ⟨N_challDF⟩ := flatChainStep1 E (lawful_fig8DFG_domain Pt ℓ E.hLawPt) hNEDF
    (nAns_out := sessFig8AnsMax ℓ q nIO) idsDflt () ⟨2, by decide⟩ 700 8 2 2 2
    (siIdsUnit E ⟨2, by decide⟩) .unitAIn (N_simDF.toHonest _) C.h_challSimDF hnF8B hnF8H
    (fun gq _ _ => sessFig8DFAnsCap_le_max ℓ q nIO gq) hTotF8 hnF8H hnAnsF8H hqLe
    (by decide) le_rfl hcRat (by unfold sessPhaseTimeK; exact le_rfl) (by decide) hSpecs.challSimDF
  have hMaxFig8Auth : C.c_simFig8 + C.c_challSim + max C.c_redCKAAuth (max C.c_redPRNGAuth
      (C.c_redFSAuth + C.fsAuthTail)) ≤ C.maxPathReloc := le_max_left _ _
  have hMaxFig8Priv : C.c_simFig8 + C.c_privRedB + max C.c_redCKAPriv (max C.c_redCKAPrivU
      (max C.c_redPRNGPriv (max C.c_redFSPriv C.c_redFSPrivCoin + C.fsPrivTail))) ≤
      C.maxPathReloc := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMaxDelForge : C.c_simDeliverForge + C.c_challSimDF + max C.c_B_cka (max C.c_B_prng
      (max (C.c_B_fs + C.fsAuthTail) (max C.c_B_cka_u (max C.c_B_prng_u
        (C.c_B_fs_u + C.fsAuthTail))))) ≤ C.maxPathReloc :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hMaxEpoch : max C.c_epoch0Red C.c_uniformStartRed ≤ C.maxPathReloc :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hMaxSpk : max (C.c_spkLeakRed + C.c_spkLeakRedU) (max C.c_hop2PrgRedK C.c_hop2PrfRedK) ≤
      C.maxPathReloc :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  obtain ⟨hSpkL, hSpkU, hH2Prg, hH2Prf⟩ := flatCloseSpk_branches E C hSpecs hMaxSpk
  let closeHiddenSalt := fun t tL htLt hAdm =>
    And.intro (flatCloseCka E C (N_challDF.toHonest _) (C.h_B_cka tL t htLt hAdm) le_rfl
        (by clear * - hMaxDelForge; omega) (hSpecs.B_cka tL t htLt hAdm))
      (And.intro (flatClosePrng E C (N_challDF.toHonest _) (C.h_B_prng tL t htLt hAdm) le_rfl
          (by clear * - hMaxDelForge; omega) (hSpecs.B_prng tL t htLt hAdm))
        (fun j hj => flatChainFsSlotAuth E C hSpecs
          (fun stage la => flatStepFsNode E 1024 (N_challDF.toHonest _)
            (C.h_B_fs stage la j tL t (Finset.mem_range.mp hj) htLt hAdm) le_rfl
            (by unfold sessPhaseTimeStd; exact le_rfl)
            (hSpecs.B_fs stage la j tL t (Finset.mem_range.mp hj) htLt hAdm))
          (by clear * - hMaxDelForge; omega)))
  let closeEpochCoin := fun {c_r} {R_ep} hRel (hPath : c_r ≤ C.maxPathReloc) hSpec =>
    flatChainCloseCoin1 E (D_H := D_H) (c_reloc := c_r) (R := R_ep)
      (fun rc => ((defaultIdKey, defaultIdKey), rc)) ⟨1, by decide⟩ (siIdsRc E ⟨1, by decide⟩)
      N_ref hRel hnRedB hnRed4 hqLe hcRat (by omega) (by decide) (by decide) hSpec
      (by dsimp only [D_H]; unfold flatSessChainGlue; clear * - hPath; omega)
  exact
    { fig8Auth := fun tL htL =>
        ⟨flatCloseCka E C (N_challF8.toHonest _) (C.h_redCKAAuth tL htL) (by omega)
            (by clear * - hMaxFig8Auth; omega) (hSpecs.redCKAAuth tL htL),
         fun t ht => ⟨flatClosePrng E C (N_challF8.toHonest _) (C.h_redPRNGAuth tL t htL ht) le_rfl
            (by clear * - hMaxFig8Auth; omega) (hSpecs.redPRNGAuth tL t htL ht),
          fun j hj => flatChainFsSlotAuth E C hSpecs
            (fun stage la => flatStepFsNode E 930 (N_challF8.toHonest _)
              (C.h_redFSAuth stage la j tL t htL ht (by have := Finset.mem_range.mp hj; omega))
              (by decide) (by unfold sessPhaseTimeK; exact le_rfl)
              (hSpecs.redFSAuth stage la j tL t htL ht (by have := Finset.mem_range.mp hj; omega)))
            (by clear * - hMaxFig8Auth; omega)⟩⟩
      fig8Priv := flatCloseFig8Priv_branch E C hSpecs N_simF8 hMaxFig8Priv
      hiddenSalt2 := fun t ht => closeHiddenSalt t (some (t - 2))
        (by have := Finset.mem_Ico.mp ht; omega) (Or.inl ⟨(Finset.mem_Ico.mp ht).1, rfl⟩)
      hiddenSalt3 := fun t ht => closeHiddenSalt t (some (t - 3))
        (by have := Finset.mem_Ico.mp ht; omega) (Or.inr ⟨(Finset.mem_Ico.mp ht).1, rfl⟩)
      hiddenSaltU := fun tL htL par _ =>
        ⟨flatCloseCka E C (N_challDF.toHonest _) (C.h_B_cka_u tL par htL) le_rfl
            (by clear * - hMaxDelForge; omega) (hSpecs.B_cka_u tL par htL),
         fun t ht => ⟨flatClosePrng E C (N_challDF.toHonest _) (C.h_B_prng_u tL par t htL ht) le_rfl
            (by clear * - hMaxDelForge; omega) (hSpecs.B_prng_u tL par t htL ht),
          fun j hj => flatChainFsSlotAuth E C hSpecs
            (fun stage la => flatStepFsNode E 1024 (N_challDF.toHonest _)
              (C.h_B_fs_u stage la j tL par t htL ht (Finset.mem_range.mp hj)) le_rfl
              (by unfold sessPhaseTimeStd; exact le_rfl)
              (hSpecs.B_fs_u stage la j tL par t htL ht (Finset.mem_range.mp hj)))
            (by clear * - hMaxDelForge; omega)⟩⟩
      epoch0 := closeEpochCoin C.h_epoch0Red (by clear * - hMaxEpoch; omega) hSpecs.epoch0Red
      uniformStart := closeEpochCoin C.h_uniformStartRed (by clear * - hMaxEpoch; omega)
        hSpecs.uniformStartRed
      spkLeak := hSpkL, spkLeakU := hSpkU, hop2Prg := hH2Prg, hop2Prf := hH2Prf }

end Full35LeafFlatAssembly

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueAssembly
