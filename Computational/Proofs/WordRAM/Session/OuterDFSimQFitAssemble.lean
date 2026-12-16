/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted -- proof-setup: allow-public-import simFig8HaltedRawStepC, simHaltedStepDispatchC, recvHookOfBranchesC, recvNewOfFwdC, kemOnDeliverPostAtomicE appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge -- proof-setup: allow-public-import Q_sess, smRTFitsTS, outerSessTS appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK -- proof-setup: allow-public-import CryptoQuerySuite appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase -- proof-setup: allow-public-import spqrSiteD1600, outerSessXS, RawSnapsWF appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit -- proof-setup: allow-public-import kemTrackReachShp, smRTFitsTS_of_arms_lt1M appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift -- proof-setup: allow-public-import liftSessReC, liftSessReE appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase -- proof-setup: allow-public-import F8QuerySuite, F8Reach appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame -- proof-setup: allow-public-import knownSeedBudget, semFwdHookAtomicC_sessOK, recvSameBranchAtomicC_sessOK appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe -- proof-setup: allow-public-import HonestSerLeF8, HonestSerLeDF appear in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ -- proof-setup: allow-public-import sessChalQDom appears in exported signatures
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM -- proof-setup: allow-public-import sessionWireMin appears in exported signatures
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Session.BankedSessionSpecs
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecv
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecvBase
import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvNew
import Computational.Proofs.WordRAM.Session.OuterDFSimQFitDFSendHalted
import Computational.Proofs.WordRAM.Session.SimFig8QPredSend51
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Assembled #51 / #52 per-step `compQFit` into `sessChalQDom … (sessQueryMaxF8 ℓ n)`

Reuses `SimFig8QPredSend51`'s generic `sessChalQPred` lifting combinators and `#51` send/corrupt
dischargers, plus `OuterDFSimQFitDFSendHalted` for `#52` send, consolidating the `#51`/`#52`
receive-arm length walks into one module.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (pGet)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G SessG sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (B BV256 Comp Env Expr GhostStT Iface Ops PK PtT SMTag SMTagDF Sig Ty U64 Var
  atomicSessionOps atomicSig bits e2eSessionCodec fig8CtT fig8HdrT fig8SmIface fig8SmIfaceDF
  lctT smQT smQenc smRT wireSaltCtT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renComp spqrRecvAtomicC
  wk1Comp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (findRevHonestIdxE
  kemOnDeliverPostAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (classifySmQEH dfClassTH
  dfHaltedT dfRecvArgTH dfStepHaltedC smRRecvPackEH wkTop1CompH)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd (dfRecvHookC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (dfFwdEvictInT
  dfFwdInT dfRecvInT dfRecvNewInT dfRecvOutT dfRecvSameInT dfStepT fwdAnswerC fwdEvictC
  fwdHonestCE fwdHookC fwdProbeC fwdRecvDispatchC fwdRecvNewC fwdRecvSameC fwdResyncC fwdScAmbE
  singletonWk)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
  (simDeliverForgeSendCorrSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (candFinishIterC chainSeedIterC
  kDecOutT knownSeedBAtomicFastC knownSeedDecryptAtomicFastC parseOutT parseRecvAtomicC
  parseRecvRawAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (extractHaltedRecvOptE
  isHaltedSendOrChallE simFig8HaltedRawStepC simHaltedStepDispatchC simHaltedT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept (sameWireFig8AtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT simBaseT
  simFullT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (bits_le_of_lt_pow eLet eMapOpt
  eraseFirstNatC findChainIdxE ghostAcceptC mEpoch modifyChainAcceptC sOpPure scBase ssChains
  ssHonest ssMir ssPq)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew (simFig8RecvNewSpec_of_fwd)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost (callSub1C fwdHookInpT
  honestLookupE recvHookInpT recvHookOfBranchesC recvNewEvictedE recvNewInpT recvNewOfFwdC
  recvOutT recvSameInpT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame (simFig8FwdHookSpec
  simFig8RecvSameSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost (evalCKSAtomicC
  fwdAnsInpT fwhToAnsInp honestFindE onAcceptPureAtomicC onAnswerPureAtomicC poLct poPk poPq'
  poT? recvSameBranchAtomicC resyncInpT rsmCi rsmHonest rsmIsDel rsmParsed rsmQ rsmSC rsmW
  semFwdAnswerAtomicC semFwdHookAtomicC semResyncAtomicC)
open Computational.Proofs.ReductionDsl.Fig8Atomic (opPure)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (queriesIn_renameM)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (renComp_eq_renameM)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt sLayPt_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (fig8SmChalPrefix fig8SmChalSer
  fig8SmChalSer_bits_inr fig8SmDFChalPrefix fig8SmDFChalSer fig8SmDFChalSer_bits_inr
  fig8SmDFDom_tyFlat fig8SmDom_tyFlat prefixedFlatSer_bits regQ_ge13 tyFlat_noTbl)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (exprFitsW_of_noGrowE
  liftSessReE_and_sessOK liftSessReE_findB_sessOK)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (sessChalQDom)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bv8List_encode_length valFitsW_bytes_of_le)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8DFToQ fig8SmDFWireBij fig8SmWireBij
  fig8ToQ)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8DFAnsCap sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (Q_sess valFitsW_smQenc)
open Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK (CryptoQuerySuite
  dfCryptoQuerySuite_opCap f8CryptoQuerySuite_opCap fits_wire_of_ramWidthOK
  parseRecvAtomicC_pw_sessOK pq_len_le_3600000_of_sat_pqShp)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest L_inj RawSnapsWF
  honestFig8CtShp layEnc_len_le_tyDomBits listCap natCap outerPrimCap outerSessXS
  simFullShp spqrSiteD1600 tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (DFQuerySuite DFReach dfReach_valFitsW
  liftSessReE_fst_sessOK liftSessReE_ite_sessOK liftSessReE_letE_sessOK
  liftSessReE_pair_sessOK liftSessReE_snd_sessOK pureOp_siteD1600_le)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_bind
  liftSessReC_caseOpt_qFree liftSessReC_caseSum_qFree liftSessReC_ite_qFree liftSessReC_query_qFree
  liftSessReC_renameM liftSessReE liftSessReE_of_qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecv (fwdScAmbE_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecvBase (dfStepShp
  findRevHonestIdxE_df_sessOK fwdHonestCE_df_sessOK fwdMkCE_pred_sessOK optPtEqAtomicE_df_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase (F8Reach f8Reach_valFitsW)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvNew (findRevHonestIdxE_sessOK
  recvNewEvictedE_sessOK recvNewSCAmbE_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame (bytesEq_honest_ioFits
  bytesEq_honest_work_le exprWork_of_noOpE findChainIdxE_sessOK fits_of_le_outerSessXS
  getChainDE_sessOK ghostChainShp honestFindE_sessOK len_le_of_sat_bytes32 mkCE_pred_sessOK
  natCap_mono noGrowE noGrow_sessOK noOpE noOpE_of_noGrowE qFree_of_noOpE sat_bv256
  sat_bytes32_of_len_le sat_optPt sat_u64 wireBytesShp wireFig8CtShp)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe (HonestSerLeBase HonestSerLeDF
  HonestSerLeF8 honestSerLe_mem)
open Computational.Proofs.WordRAM.Session.OuterDFSimQFitDFSendHalted (dfQuerySuite_opCap
  dfStepHaltedC_send_qfit fig8DFToQ_encode_len_le)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap dfSessQueryCodeAll_opCap
  f8SessQueryCodeAll_opCap fig8ChalAnsA_opCap sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.SimFig8QPredSend51 (callSub1C_qFree_qpred callSub1C_qpred
  compQFit_congr compQFit_mono compQFit_renameM liftSessReC_bind_sessOK_qpred
  liftSessReC_bind_uncond_qpred liftSessReC_caseOpt_qFree_qpred liftSessReC_caseOpt_qpred
  liftSessReC_ite_qpred_uncond liftSessReC_qpred_of_queriesIn liftSessReC_qpred_of_queriesIn_false
  liftSessReC_query_qFree_qpred liftSessReC_ret_bind_qFree_qpred liftSessReE_qpred
  queriesIn_liftCompEmpty_loc sessChalQPred sessOK_qFree_with_eq simFig8HaltedStepSendC_qpred
  simFig8StepCorrC_qpred)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimQFitAssemble

local notation:25 h:25 " <~ " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)

/-! ## §1. Polymorphic `compQFit` Walk Functors & Wire-Length Bounds -/

section SharedHelpers

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)

private theorem fits64 {n : ℕ} (hw64 : 64 ≤ w) (hn : n < 2 ^ 64) : Fits w n :=
  lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hw64)

private theorem qfit_of_qpred {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface sSig (unifSpec + W)} (hI : WireBij W I) {hw0 : 0 < w} {N : ℕ}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty sSig)} {t : Ty sSig}
    {cm : Comp aSessOps (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ t} {ρ : Env Γ}
    (h : compQFit A (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI (fun q => (BitCodec.encode q).length ≤ N)) cm ρ) :
    compQFit A (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI N) cm ρ :=
  compQFit_mono (by rintro (_ | _ | _) _ hq <;> exact hq) cm ρ h

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem pGet_eval {S : Sig} {O : Ops S} {Γ : List (Ty S)} {a : Ty S}
    (m : Expr O Γ (.prod a a)) (b : Expr O Γ .bool) (ρ : Env Γ) :
    (pGet m b).eval ρ = if b.eval ρ then (m.eval ρ).2 else (m.eval ρ).1 := rfl

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem noGrowE_pair {S : Sig} {O : Ops S} {Γ : List (Ty S)} {a b : Ty S}
    {e1 : Expr O Γ a} {e2 : Expr O Γ b} (h1 : noGrowE e1 = true) (h2 : noGrowE e2 = true) :
    noGrowE (.pair e1 e2) = true := by
  dsimp only [noGrowE]; rw [h1, h2]; rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem wireFig8CtShp_replace_ser {L W_cap nc : ℕ}
    {c0 : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (h : SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp L nc) c0)
    (hlen : c0.2.2.1.1.length ≤ W_cap) :
    SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap nc) c0 := by
  rcases c0 with ⟨hdr, ep, ⟨bs, u64⟩, bv⟩; obtain ⟨hhdr, hep, ⟨_, hu64⟩, hbv⟩ := h
  exact ⟨hhdr, hep, ⟨sat_bytes32_of_len_le (ℓ := ℓ) (Pt := Pt) hlen, hu64⟩, hbv⟩

omit [BitCodec Pt] [SampleableType Pt] in
private theorem queriesIn_false_parseRecvAtomicC {ι : Type} {T : OracleSpec ι}
    (I' : Iface sSig T) (idA idB : IdentityKey) (Bc : ℕ) {Γ : List (Ty sSig)}
    (qBE : Expr aSessOps Γ .bool) (pqE wE : Expr aSessOps Γ (B 32)) :
    QueriesIn (fun _ => False) (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) I' idA idB Bc qBE pqE wE) := by
  dsimp only [parseRecvAtomicC, parseRecvRawAtomicC, spqrRecvAtomicC, wk1Comp, QueriesIn]
  refine ⟨trivial, trivial, trivial, trivial, ⟨trivial, ?_⟩, trivial⟩
  rw [renComp_eq_renameM]; exact (queriesIn_renameM _ _).mpr (queriesIn_liftCompEmpty_loc _ _)

omit [BitCodec Pt] [SampleableType Pt] in
private theorem queriesIn_false_knownSeedDecryptAtomicFastC {L Kc B_cap : ℕ}
    (idA idB : IdentityKey) {ι : Type} {T : OracleSpec ι} (I' : Iface sSig T) {Γ : List (Ty sSig)}
    (snapsE : Expr aSessOps Γ _) (qBE : Expr aSessOps Γ .bool) (tE : Expr aSessOps Γ .nat)
    (wE : Expr aSessOps Γ (B 32)) (c'E : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    QueriesIn (fun _ => False) (knownSeedDecryptAtomicFastC (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      idA idB L Kc B_cap I' snapsE qBE tE wE c'E) := by
  dsimp only [knownSeedDecryptAtomicFastC, knownSeedBAtomicFastC, candFinishIterC,
    chainSeedIterC, QueriesIn]
  exact ⟨trivial, ⟨trivial, trivial, ⟨trivial, trivial⟩, trivial⟩, trivial⟩

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem queriesIn_false_ghostAcceptC {O' : Ops sSig} {ι : Type} {T : OracleSpec ι}
    (I' : Iface sSig T) {Γ : List (Ty sSig)}
    (gE : Expr O' Γ (ghostChainT ℓ Pt)) (iE : Expr O' Γ .nat) :
    QueriesIn (fun _ => False) (ghostAcceptC I' gE iE) := by
  dsimp only [ghostAcceptC, eraseFirstNatC, QueriesIn]
  exact ⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, trivial⟩

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem queriesIn_false_modifyChainAcceptC {O' : Ops sSig} {ι : Type} {T : OracleSpec ι}
    (I' : Iface sSig T) {Γ : List (Ty sSig)}
    (csE : Expr O' Γ (.list (ghostChainT ℓ Pt))) (ciE iE : Expr O' Γ .nat) :
    QueriesIn (fun _ => False) (modifyChainAcceptC I' csE ciE iE) := by
  dsimp only [modifyChainAcceptC, QueriesIn]
  exact ⟨trivial, queriesIn_false_ghostAcceptC I' _ _, trivial⟩

private theorem liftSessReC_query_qFree_qpred' {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface sSig (unifSpec + W)} (hI : WireBij W I) {qPredOut : W.Domain → Prop} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty sSig)} {g₀ : I.Tag} {e : Expr aSessOps Γ (I.dom g₀)}
    (hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) e = true) {ρ : Env Γ}
    (hQ : qPredOut (hI.toQ g₀ (e.eval ρ))) :
    compQFit A (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI qPredOut)
      (liftSessReC C K Dh encPt encT decT lam I hw0 (.query (I := withAtomicSmp I) g₀ e)) ρ := by
  rw [liftSessReC_query_qFree C K Dh encPt encT decT lam I hw0 g₀ e hqf]; exact hQ

omit [BitCodec Pt] [SampleableType Pt] in
private theorem foldr_findIdx_lt {α : Type} (p : α → Bool) : ∀ (ys : List α) (k : ℕ),
    (ys.foldr (fun x (acc : Option ℕ × ℕ) =>
      (if p x then some 0 else acc.1.map (· + 1), acc.2 + 1)) (none, 0)).1 = some k →
    k < ys.length
  | [], _, h => nomatch h
  | x :: ys, k, h => by
      dsimp only [List.foldr] at h
      by_cases hp : p x = true
      · simp only [hp, ↓reduceIte, Option.some.injEq] at h; subst h; exact Nat.succ_pos _
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨k0, hk0, rfl⟩ := h; exact Nat.succ_lt_succ (foldr_findIdx_lt p ys k0 hk0)

omit [BitCodec Pt] [SampleableType Pt] in
private theorem qFree_findChainIdxE {ιW : Type} {W : OracleSpec ιW} {Γ : List (Ty sSig)}
    {csE : Expr aSessOps Γ (.list (ghostChainT ℓ Pt))} {rkE : Expr aSessOps Γ _}
    (hcs : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) csE = true)
    (hrk : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) rkE = true) :
    qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (findChainIdxE (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) csE rkE) = true := by
  dsimp only [findChainIdxE, eLet, qFree]; rw [hcs, hrk]; rfl

omit [BitCodec Pt] [SampleableType Pt] in
private theorem findChainIdxE_eval_lt_five {Γ : List (Ty sSig)}
    {csE : Expr aSessOps Γ (.list (ghostChainT ℓ Pt))} {rkE : Expr aSessOps Γ _} {ρ : Env Γ}
    {ci : ℕ} (hci : (findChainIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) csE rkE).eval ρ = some ci) : ci < 5 := by
  let cs := csE.eval ρ; let rk := rkE.eval ρ
  let p : (ghostChainT ℓ Pt).denote → Bool := fun g =>
    match g.1 with
    | none => false
    | some pk => (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) .pkEq (.pair (.var .zero) (.var (.succ .zero)))).eval
        (.cons pk (.cons rk .nil))
  have heval : (findChainIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) csE rkE).eval ρ =
      ((cs.take 5).foldr (fun g (acc : Option ℕ × ℕ) =>
        (if p g then some 0 else acc.1.map (· + 1), acc.2 + 1)) (none, 0)).1 := by
    dsimp only [findChainIdxE, eLet, Expr.eval, Expr.v0]; congr 1
    refine congrArg (fun f => List.foldr f (none, 0) (cs.take 5)) (funext fun g => funext fun acc => ?_)
    rcases g with ⟨_ | pk, _⟩ <;> rcases acc with ⟨_ | _, _⟩ <;> rfl
  rw [heval] at hci
  exact lt_of_lt_of_le (foldr_findIdx_lt p (cs.take 5) ci hci) (List.length_take_le 5 cs)

private theorem wkTop1CompH_qpred {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface sSig (unifSpec + W)} (hI : WireBij W I) {qP : W.Domain → Prop} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {WD : SiteD aSessOps (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty sSig)} {a t : Ty sSig} {P : Env Γ → Prop} {Pa : a.denote → Prop} {Barg : ℕ}
    {c : Comp aSessOps (withAtomicSmp I) [a] t} {argE : Expr aSessOps Γ a}
    (harg : SOKw A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 argE) (fun _ va => Pa va) Barg)
    (hc : ∀ ρ₀ : Env [a], Pa (envHd ρ₀) → EnvFitsW w sEnc ρ₀ →
      compQFit A (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI qP)
        (liftSessReC C K Dh encPt encT decT lam I hw0 c) ρ₀)
    {ρ : Env Γ} (hp : P ρ) (hρ : EnvFitsW w sEnc ρ) :
    compQFit A (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI qP)
      (liftSessReC C K Dh encPt encT decT lam I hw0 (.bind (.ret argE) (wkTop1CompH c))) ρ := by
  dsimp only [wkTop1CompH]
  refine compQFit_congr ((liftSessReC_bind C K Dh encPt encT decT lam I hw0 (.ret argE) _).trans
    (congrArg (Comp.bind (liftSessReE C K Dh encPt encT decT lam I hw0 argE))
      (liftSessReC_renameM C K Dh encPt encT decT lam I hw0 _ c)))
    ⟨liftSessReE_qpred hI A argE ρ, fun va hva => ?_⟩
  exact (compQFit_renameM A _ _ _ (.cons va .nil) (.cons va ρ)
    (fun _ v => by cases v with | zero => rfl | succ v' => exact nomatch v')).mpr
    (hc (.cons va .nil) (harg.post ρ hp hρ va hva) ⟨harg.valFitsW hp hρ hva, trivial⟩)

/-- Polymorphic `addOne_sessOK`: `epE + 1 ≤ natCap (j + 1)` in `0` work for any target `I`. -/
private theorem addOne_poly_sessOK {ιW : Type} {W : OracleSpec ιW} {I : Iface sSig (unifSpec + W)}
    {j : ℕ} {hw0 : 0 < w} (hw64 : 64 ≤ w) (hncFit : Fits w (natCap (j + 1)))
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} (epE : Expr aSessOps Γ .nat) (hng : noGrowE epE = true)
    (hle : ∀ ρ, P ρ → epE.eval ρ ≤ natCap j) :
    SOKw A (WD16 hw0 qc) P (liftSessReE C K Dh encPt encT decT lam I hw0 (.add epE (.nat 1)))
      (fun _ ep => ep ≤ natCap (j + 1)) 0 := by
  have hncStep : natCap j + 1 ≤ natCap (j + 1) := by dsimp only [natCap]; linarith
  have hnoAdd : noOpE (.add epE (.nat 1)) = true := by
    dsimp only [noOpE]; rw [noOpE_of_noGrowE epE hng]; rfl
  rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ (qFree_of_noOpE _ _ hnoAdd)]
  exact SessOK.ret A _
    (fun ρ hp _ => ⟨exprFitsW_of_noGrowE w sEnc epE hng ρ, fits64 hw64 (by norm_num),
      fits_mono ((Nat.add_le_add_right (hle ρ hp) 1).trans hncStep) hncFit⟩)
    (fun ρ hp _ => (Nat.add_le_add_right (hle ρ hp) 1).trans hncStep)
    (fun ρ _ _ => le_of_eq (exprWork_of_noOpE _ (.add epE (.nat 1)) hnoAdd ρ))

/-- Shared `getChainDE_sessOK` on `pGet (ssChains ...) qE` for both `#51` F8 and `#52` DF. -/
private theorem getChainDE_pGet_poly_sessOK {ιW : Type} {W : OracleSpec ιW}
    {I : Iface sSig (unifSpec + W)} {j : ℕ} {hw0 : 0 < w} (hw64 : 64 ≤ w)
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (baseE : Expr aSessOps Γ (simBaseT ℓ Pt)) (qBE : Expr aSessOps Γ .bool)
    (ciE : Expr aSessOps Γ .nat) (hngB : noGrowE baseE = true) (hngQ : noGrowE qBE = true)
    (hngCi : noGrowE ciE = true)
    (hCh : ∀ ρ, P ρ →
      SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap j)) (baseE.eval ρ).2.2.2.2.2.1.1 ∧
      SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap j)) (baseE.eval ρ).2.2.2.2.2.1.2) :
    SOKw A (WD16 hw0 qc) P (liftSessReE C K Dh encPt encT decT lam I hw0
      (.fst (.snd (Computational.Proofs.Game.PromotedCostedReds.SimFig8State.getChainDE
        (pGet (ssChains baseE) qBE) ciE))))
      (fun _ t => t ≤ natCap (j + 1)) 0 := by
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  have hg := getChainDE_sessOK hw64 (natCap j)
    (noGrow_sessOK (A := A) (WD := WD16 hw0 qc) (P := P) (pGet (ssChains baseE) qBE)
      (by dsimp only [pGet, ssChains, eLet, noGrowE]; simp [hngB, hngQ]; rfl) fun ρ hp _ => by
        rw [pGet_eval]; cases qBE.eval ρ
        · exact (hCh ρ hp).1
        · exact (hCh ρ hp).2)
    (noGrow_sessOK (P := P) ciE hngCi (fun _ _ _ => trivial))
  exact (liftSessReE_fst_sessOK (Q₁ := fun _ t => t ≤ natCap (j + 1))
    (liftSessReE_snd_sessOK (Q₂ := fun _ (p : (Ty.prod .nat (.prod .nat (.list .nat))).denote) =>
      p.1 ≤ natCap j) (hg <~ (by omega : _ ≤ 0)) (fun _ _ h => h.2.1))
    (fun _ _ hp => hp.trans hncLe)) <~ le_rfl

/-- Shared `wireFig8CtShp` constructor from `(tE, T?E, lctE)` for both `#51` F8 and `#52` DF. -/
private theorem mkWireCtPair_poly_sessOK {ιW : Type} {W : OracleSpec ιW}
    {I : Iface sSig (unifSpec + W)} {W_cap j : ℕ} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {tE : Expr aSessOps Γ .nat} {T?E : Expr aSessOps Γ (.opt PtT)}
    {lctE : Expr aSessOps Γ (lctT (ℓ := ℓ) (Pt := Pt))}
    (ht : SOKw A (WD16 hw0 qc) P (liftSessReE C K Dh encPt encT decT lam I hw0 tE)
      (fun _ t => t ≤ natCap (j + 1)) 0)
    (hT : SOKw A (WD16 hw0 qc) P (liftSessReE C K Dh encPt encT decT lam I hw0 T?E)
      (fun _ op => SatE (.opt PtT) (1, 768) op) 0)
    (hlct : SOKw A (WD16 hw0 qc) P (liftSessReE C K Dh encPt encT decT lam I hw0 lctE)
      (fun _ lct => lct.1 ≤ natCap (j + 1) ∧ lct.2.1.1.length ≤ W_cap) 0) :
    SOKw A (WD16 hw0 qc) P (liftSessReE C K Dh encPt encT decT lam I hw0 (.pair (.pair tE T?E) lctE))
      (fun _ c' => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) c') 0 :=
  (liftSessReE_pair_sessOK (liftSessReE_pair_sessOK ht hT) hlct).conseq
    (fun _ h => h) (fun _ _ _ ⟨⟨ht1, hT1⟩, hl1, hl2⟩ =>
      ⟨⟨ht1, hT1⟩, hl1, ⟨sat_bytes32_of_len_le hl2, sat_u64 _⟩, sat_bv256 _⟩) (by omega)

/-- Shared polymorphic `resync` `compQFit` walk (`semResyncAtomicC` & `fwdResyncC`). -/
private theorem resyncCore_qpred {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface sSig (unifSpec + W)} (hI : WireBij W I) {hw0 : 0 < w} {N : ℕ}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    {Γ : List (Ty sSig)} {tupT a t : Ty sSig} {gDl : I.Tag}
    (tupE : Expr aSessOps Γ tupT) (optE : Expr aSessOps (tupT :: Γ) (.opt a))
    (rejE : Expr aSessOps (tupT :: Γ) t) (qArgE : Expr aSessOps (a :: tupT :: Γ) (I.dom gDl))
    (onAccC : Comp aSessOps (withAtomicSmp I) (I.cod gDl :: a :: tupT :: Γ) t)
    (hqfTup : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) tupE = true)
    (hqfOpt : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) optE = true)
    (hqfArg : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) qArgE = true)
    (hNoQ : QueriesIn (fun _ => False) onAccC) {ρ : Env Γ}
    (hQ : ∀ r, (BitCodec.encode (hI.toQ gDl (qArgE.eval (.cons r (.cons (tupE.eval ρ) ρ))))).length ≤ N) :
    compQFit A (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI (fun x => (BitCodec.encode x).length ≤ N))
      (liftSessReC C K Dh encPt encT decT lam I hw0
        (.bind (.ret tupE) (.caseOpt optE (.ret rejE)
          (.bind (.query (I := withAtomicSmp I) gDl qArgE) onAccC)))) ρ :=
  liftSessReC_ret_bind_qFree_qpred hI hqfTup
    (liftSessReC_caseOpt_qFree_qpred hI hqfOpt
      (fun _ => liftSessReE_qpred hI A _ _) fun r _ =>
      liftSessReC_bind_uncond_qpred hI
        (liftSessReC_query_qFree_qpred' hI hqfArg (hQ r))
        (fun _ => liftSessReC_qpred_of_queriesIn_false hI A _ hNoQ _))

/-- Shared polymorphic `answer` `compQFit` walk (`semFwdAnswerAtomicC` & `fwdAnswerC`). -/
private theorem answerCore_qpred {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface sSig (unifSpec + W)} (hI : WireBij W I) {hw0 : 0 < w} {N : ℕ}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    {Γ : List (Ty sSig)} {tupT codT t : Ty sSig}
    (tupE : Expr aSessOps Γ tupT) (condE : Expr aSessOps (tupT :: Γ) .bool)
    (qDlC qIjC : Comp aSessOps (withAtomicSmp I) (tupT :: Γ) codT)
    (onAnsC : Comp aSessOps (withAtomicSmp I) (codT :: tupT :: Γ) t)
    (hqfTup : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) tupE = true)
    {ρ : Env Γ}
    (hDl : compQFit A (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI (fun x => (BitCodec.encode x).length ≤ N))
      (liftSessReC C K Dh encPt encT decT lam I hw0 qDlC) (.cons (tupE.eval ρ) ρ))
    (hIj : compQFit A (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI (fun x => (BitCodec.encode x).length ≤ N))
      (liftSessReC C K Dh encPt encT decT lam I hw0 qIjC) (.cons (tupE.eval ρ) ρ))
    (hNoQ : QueriesIn (fun _ => False) onAnsC) :
    compQFit A (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI (fun x => (BitCodec.encode x).length ≤ N))
      (liftSessReC C K Dh encPt encT decT lam I hw0
        (.bind (.ret tupE) (.bind (.ite condE qDlC qIjC) onAnsC))) ρ :=
  liftSessReC_ret_bind_qFree_qpred hI hqfTup
    (liftSessReC_bind_uncond_qpred hI
      (liftSessReC_ite_qpred_uncond hI hDl hIj)
      (fun _ => liftSessReC_qpred_of_queriesIn_false hI A _ hNoQ _))

/-- Shared polymorphic `parseRecv` prologue (`recvHookOfBranchesC` & `dfRecvHookC`). -/
private theorem parseRecvGate_qpred {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface sSig (unifSpec + W)} (hI : WireBij W I) {W_cap j N : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hℓ : ℓ < 10 ^ 6) (idA idB : IdentityKey) {hw0 : 0 < w}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam I w hw0 A qc)
    (hWio : Fits w (400 * W_cap + 2 ^ 31)) {inpT outT : Ty sSig}
    (refE : Expr aSessOps [inpT] .bool) (noneOutE' : Expr aSessOps [inpT] outT)
    (parseNoneE : Expr aSessOps [.opt (parseOutT ℓ Pt), inpT] outT)
    (qBE : Expr aSessOps [inpT] .bool) (pqE wE : Expr aSessOps [inpT] (B 32))
    (hngQ : noGrowE qBE = true) (hngPq : noGrowE pqE = true) (hngW : noGrowE wE = true)
    (bodyC : Comp aSessOps (withAtomicSmp I) [parseOutT ℓ Pt, .opt (parseOutT ℓ Pt), inpT] outT)
    (inp0 : inpT.denote) (hρ₀ : EnvFitsW w sEnc (.cons inp0 .nil : Env [inpT]))
    (hPq : SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (pqE.eval (.cons inp0 .nil)))
    (hWlen : (wE.eval (.cons inp0 .nil)).length ≤ W_cap)
    (hBody : ∀ (parseOpt : Option (parseOutT ℓ Pt).denote) (parsed : (parseOutT ℓ Pt).denote),
      parseOpt = some parsed → ValFitsW w sEnc (.opt (parseOutT ℓ Pt)) parseOpt →
      ValFitsW w sEnc (parseOutT ℓ Pt) parsed → parsed.2.2.2.2.1 ≤ natCap (j + 1) →
      parsed.2.2.2.2.2.1.1.length ≤ (wE.eval (.cons inp0 .nil)).length →
      compQFit A (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI (fun x => (BitCodec.encode x).length ≤ N))
        (liftSessReC C K Dh encPt encT decT lam I hw0 bodyC)
        (.cons parsed (.cons parseOpt (.cons inp0 .nil)))) :
    compQFit A (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI (fun x => (BitCodec.encode x).length ≤ N))
      (liftSessReC C K Dh encPt encT decT lam I hw0
        (.ite refE (.ret noneOutE')
          (.bind (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
              (decT := decT) (lam := lam) (withAtomicSmp I) idA idB (2 ^ 32) qBE pqE wE)
            (.caseOpt .v0 (.ret parseNoneE) bodyC)))) (.cons inp0 .nil) := by
  let ρ₀ : Env [inpT] := .cons inp0 .nil
  have h232nc : 2 ^ 32 ≤ natCap (j + 1) := by dsimp only [natCap]; linarith
  refine liftSessReC_ite_qpred_uncond hI (liftSessReE_qpred hI A _ ρ₀) ?_
  have hparseCall := parseRecvAtomicC_pw_sessOK hw64 hw192 hPt hℓ hWio A qc hCrypto idA idB (2 ^ 32)
    (by norm_num) qBE pqE wE (noGrow_sessOK (P := fun ρ' => ρ' = ρ₀) qBE hngQ fun _ _ _ => trivial)
    (noGrow_sessOK (P := fun ρ' => ρ' = ρ₀) pqE hngPq fun ρ' hp' _ => by
      rw [hp']; exact pq_len_le_3600000_of_sat_pqShp (Pt := Pt) hℓ _ hPq)
    (noGrow_sessOK (P := fun ρ' => ρ' = ρ₀) wE hngW fun ρ' hp' _ => ⟨by rw [hp']; exact hWlen, rfl⟩)
  refine liftSessReC_bind_sessOK_qpred hI hparseCall rfl hρ₀
    (liftSessReC_qpred_of_queriesIn_false hI A _
      (queriesIn_false_parseRecvAtomicC (withAtomicSmp I) idA idB (2 ^ 32) _ _ _) ρ₀)
    fun parseOpt hparsePost hparseFit =>
      liftSessReC_caseOpt_qFree_qpred hI rfl (fun _ => liftSessReE_qpred hI A _ _) fun parsed hpOpt => ?_
  have hparsedFit : ValFitsW w sEnc (parseOutT ℓ Pt) parsed := by
    rw [show parseOpt = some parsed from hpOpt] at hparseFit; exact hparseFit
  have hpInfo := hparsePost parsed hpOpt
  rcases hpInfo.2.2.2.2.2 with ⟨w0, hwEq, hlen8, _⟩
  exact hBody parseOpt parsed hpOpt hparseFit hparsedFit (hpInfo.2.2.2.2.1.trans h232nc)
    (by rw [show wE.eval ρ₀ = w0 from hwEq]; exact le_trans (Nat.le_add_right _ 8) hlen8)

omit [DecidableEq Pt] in
private theorem qd_f8_of_sat {N : ℕ} (g₀ : SMTag) (htag : ([true] ++ fig8SmChalPrefix g₀).length ≤ 24)
    (sh : Shp ((fig8SmIface ℓ Pt).dom g₀)) (x : ((fig8SmIface ℓ Pt).dom g₀).denote)
    (hsat : SatE ((fig8SmIface ℓ Pt).dom g₀) sh x)
    (htb : 24 + tyDomBits ((fig8SmIface ℓ Pt).dom g₀) sh ≤ N) :
    (BitCodec.encode ((fig8SmWireBij ℓ Pt).toQ g₀ x)).length ≤ N := by
  have hlay := layEnc_len_le_tyDomBits ((fig8SmIface ℓ Pt).dom g₀)
    (tyFlat_noTbl _ (fig8SmDom_tyFlat g₀)) sh x hsat
  have hb := fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 g₀ x
  have hl : ((fig8SmChalSer (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [true] g₀).bits x).length ≤
      24 + (layEnc sEnc (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).dom g₀)
        (tyFlat_noTbl _ (fig8SmDom_tyFlat g₀))) x).length := by
    rw [fig8SmChalSer, prefixedFlatSer_bits, ← sLayPt_layEnc, List.length_append]
    exact Nat.add_le_add_right htag _
  have hinr : (BitCodec.encode (fig8ToQ ℓ Pt g₀ x)).length ≤
      (BitCodec.encode (.inr (fig8ToQ ℓ Pt g₀ x) : (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length := by
    change _ ≤ (true :: BitCodec.encode (fig8ToQ ℓ Pt g₀ x)).length
    simp only [List.length_cons]; omega
  rw [← hb] at hinr; exact ((hinr.trans hl).trans (Nat.add_le_add_left hlay 24)).trans htb

omit [DecidableEq Pt] in
private theorem qd_dl_ij_f8 {W_cap nc N : ℕ} (hnc : nc < 2 ^ 62) (hCap : 9 * W_cap + 1400 ≤ N)
    {g₀ : SMTag} (hg : g₀ = .dl ∨ g₀ = .ij) (x : ((fig8SmIface ℓ Pt).dom g₀).denote)
    (hx : match g₀, x with
      | .dl, (_, c) | .ij, (_, c) => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap nc) c
      | _, _ => False) :
    (BitCodec.encode ((fig8SmWireBij ℓ Pt).toQ g₀ x)).length ≤ N := by
  have hbnc : bits nc ≤ 62 := bits_le_of_lt_pow (by decide : 0 < 62) hnc
  rcases hg with rfl | rfl <;>
    exact qd_f8_of_sat _ (by decide) ((), wireFig8CtShp W_cap nc) x ⟨trivial, hx⟩
      ((by dsimp only [fig8SmIface, CryptoGames.SM.smIface, fig8CtT, fig8HdrT, lctT, wireSaltCtT,
            wireFig8CtShp, wireBytesShp, PtT, B, U64, BV256, tyDomBits]; linarith :
          _ ≤ 9 * W_cap + 1400).trans hCap)

private theorem qd_dl_ij_df {W_cap nc N : ℕ} (hnc : nc < 2 ^ 62) (hCap : 9 * W_cap + 1400 ≤ N)
    {g₀ : SMTagDF} (hg : g₀ = .dl ∨ g₀ = .ij) (x : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote)
    (hx : match g₀, x with
      | .dl, (_, c) | .ij, (_, c) => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap nc) c
      | _, _ => False) :
    (BitCodec.encode ((fig8SmDFWireBij ℓ Pt).toQ g₀ x)).length ≤ N := by
  have hbnc : bits nc ≤ 62 := bits_le_of_lt_pow (by decide : 0 < 62) hnc
  rcases hg with rfl | rfl <;>
    exact (fig8DFToQ_encode_len_le _ ((), wireFig8CtShp W_cap nc) x ⟨trivial, hx⟩).trans
      ((by dsimp only [fig8SmIfaceDF, fig8CtT, fig8HdrT, lctT, wireSaltCtT, wireFig8CtShp,
            wireBytesShp, PtT, B, U64, BV256, tyDomBits]; linarith :
          _ ≤ 9 * W_cap + 1400).trans hCap)

private theorem qd_df_probe {W_cap nc₁ nc₂ N : ℕ}
    (hnc₁ : nc₁ < 2 ^ 62) (hnc₂ : nc₂ < 2 ^ 62) (hCap : 18 * W_cap + 2800 ≤ N)
    (x : ((fig8SmIfaceDF ℓ Pt).dom .df).denote)
    (hx₁ : SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap nc₁) x.2.1)
    (hx₂ : SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap nc₂) x.2.2) :
    (BitCodec.encode ((fig8SmDFWireBij ℓ Pt).toQ .df x)).length ≤ N := by
  have hbnc₁ : bits nc₁ ≤ 62 := bits_le_of_lt_pow (by decide : 0 < 62) hnc₁
  have hbnc₂ : bits nc₂ ≤ 62 := bits_le_of_lt_pow (by decide : 0 < 62) hnc₂
  exact (fig8DFToQ_encode_len_le .df ((), (wireFig8CtShp W_cap nc₁, wireFig8CtShp W_cap nc₂)) x
    ⟨trivial, hx₁, hx₂⟩).trans
    ((by dsimp only [fig8SmIfaceDF, fig8CtT, fig8HdrT, lctT, wireSaltCtT, wireFig8CtShp,
          wireBytesShp, PtT, B, U64, BV256, tyDomBits]; linarith :
        _ ≤ 18 * W_cap + 2800).trans hCap)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem hPt_of_hPtF
    (hPtF : ∃ kPt ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kPt) :
    ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
  obtain ⟨kPt, hk512, hkPt⟩ := hPtF; exact fun p => (hkPt p).trans_le hk512

private theorem bytes_len_bounds_of_enc_le {n : ℕ} {c : Bytes}
    (hEnc : (BitCodec.encode c).length ≤ n) : c.length ≤ L_inj ℓ n ∧ 9 * c.length + 1 ≤ n := by
  have hcLen := bv8List_encode_length c; exact ⟨by dsimp only [L_inj]; omega, by omega⟩

omit [BitCodec Pt] [SampleableType Pt] in
private theorem extract_some_len {n : ℕ} (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp)
    (st : (simHaltedT ℓ Pt).denote) (x : Bool × Bytes × Bool)
    (hx : (extractHaltedRecvOptE (ℓ := ℓ) (Pt := Pt) (O' := aSessOps)).eval
      (.cons st (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil)) = some x) :
    x.2.1.length ≤ L_inj ℓ n ∧ 9 * x.2.1.length + 1 ≤ n := by
  dsimp only [Q_sess] at hQ
  rcases inp with ((((_ | _) | ⟨p, c⟩) | ⟨p, c⟩) | _)
  · cases hx
  · cases hx
  · dsimp only [extractHaltedRecvOptE, e2eSessionCodec, smQenc, Expr.v0, Expr.eval, Env.get] at hx
    injection hx with hx'; rw [← hx']
    have henc : (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ n := hQ
    simp only [List.length_cons, List.length_append] at henc
    exact bytes_len_bounds_of_enc_le (c := c) (by omega)
  · dsimp only [extractHaltedRecvOptE, e2eSessionCodec, smQenc, Expr.v0, Expr.eval, Env.get] at hx
    injection hx with hx'; rw [← hx']
    have henc : (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ n := hQ
    simp only [List.length_cons, List.length_append] at henc
    exact bytes_len_bounds_of_enc_le (c := c) (by omega)
  · cases hx

end SharedHelpers

/-! ## §2. `#51` F8 Receive-Arm Length Walk (`recvHookOfBranchesC_qpred`) -/

section F8RecvWalk

variable {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "f8BaseI" => sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
local notation "f8ReFn" => sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
local notation "lF8E" => liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
local notation "lF8C" => liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
local notation "f8QP" N => sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt)
  (fun x => List.length (BitCodec.encode x) ≤ N)
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

omit [BitCodec Pt] [SampleableType Pt] in
private theorem honestLookupE_ser_le {Lq : ℕ} {Γ : List (Ty sSig)}
    {sCE : Expr aSessOps Γ (simFullT ℓ Pt)} {qBE : Expr aSessOps Γ .bool}
    {wE : Expr aSessOps Γ (B 32)} {ρ : Env Γ} {c0 : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hc0 : (honestLookupE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) Lq sCE qBE wE).eval ρ = some c0)
    {b : (simBaseT ℓ Pt).denote} (hb : (sCE.eval ρ).1 = b)
    (hHon : HonestSerLeBase (ℓ := ℓ) (Pt := Pt) b) :
    c0.2.2.1.1.length ≤ (wE.eval ρ).length := by
  dsimp only [honestLookupE, eLet, eMapOpt, ssHonest, scBase, Expr.v0, Expr.v1, Expr.eval, Env.get] at hc0
  rcases hf : List.find? _ (List.take Lq ((Env.cons (t := .prod (simFullT ℓ Pt) (.prod .bool (B 32)))
      (sCE.eval ρ, (qBE.eval ρ, wE.eval ρ)) ρ).get Var.zero).1.1.2.2.2.2.1) with _ | wc
  · rw [hf] at hc0; exact nomatch hc0
  · rw [hf] at hc0; injection hc0 with hc0'; rw [← hc0']
    have hpred := List.find?_some hf
    exact honestSerLe_mem hHon (hb ▸ List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
      (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hpred).1)

private theorem semFwdAnswerAtomicC_qpred {W_cap j N : ℕ} {hw0 : 0 < w}
    (A : AnsPred (reSampI f8BaseI (f8ReFn hw0))) (idA idB : IdentityKey) (L qep T : ℕ)
    (hnc1 : natCap (j + 1) < 2 ^ 62) (hCap : 9 * W_cap + 1400 ≤ N) {Γ : List (Ty sSig)}
    (inpE : Expr aSessOps Γ (fwdAnsInpT ℓ Pt))
    (hqfInp : qFree (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam) inpE = true)
    (ρ : Env Γ) (hc' : SatE (fig8CtT (ℓ := ℓ) (Pt := Pt))
      (wireFig8CtShp W_cap (natCap (j + 1))) (inpE.eval ρ).2.2.2.2.2.2.2) :
    compQFit A (f8QP N) (lF8C hw0 (semFwdAnswerAtomicC idA idB L qep T inpE)) ρ := by
  dsimp only [semFwdAnswerAtomicC]
  refine answerCore_qpred (fig8SmWireBij ℓ Pt) A inpE _ _ _ _ hqfInp
    (liftSessReC_query_qFree_qpred' (fig8SmWireBij ℓ Pt) rfl
      (qd_dl_ij_f8 hnc1 hCap (Or.inl rfl) ((inpE.eval ρ).2.1, (inpE.eval ρ).2.2.2.2.2.2.2) hc'))
    (liftSessReC_query_qFree_qpred' (fig8SmWireBij ℓ Pt) rfl
      (qd_dl_ij_f8 hnc1 hCap (Or.inr rfl) ((inpE.eval ρ).2.1, (inpE.eval ρ).2.2.2.2.2.2.2) hc')) ?_
  dsimp only [onAnswerPureAtomicC, onAcceptPureAtomicC, QueriesIn]
  exact ⟨⟨trivial, trivial, trivial,
    ⟨trivial, ⟨⟨queriesIn_false_ghostAcceptC (fig8SmIface ℓ Pt) _ _, trivial⟩,
      queriesIn_false_modifyChainAcceptC (fig8SmIface ℓ Pt) _ _ _⟩, trivial⟩⟩, trivial⟩

private theorem semResyncAtomicC_qpred {W_cap j N : ℕ} {hw0 : 0 < w}
    (A : AnsPred (reSampI f8BaseI (f8ReFn hw0))) (idA idB : IdentityKey) (L qep T : ℕ)
    (hnc : natCap j < 2 ^ 62) (hCap : 9 * W_cap + 1400 ≤ N) {Γ : List (Ty sSig)}
    (inpE : Expr aSessOps Γ (resyncInpT ℓ Pt))
    (hqfInp : qFree (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam) inpE = true)
    (ρ : Env Γ) (hc0 : SatE (fig8CtT (ℓ := ℓ) (Pt := Pt))
      (wireFig8CtShp W_cap (natCap j)) (inpE.eval ρ).2.2.2.2.2.2.1) :
    compQFit A (f8QP N) (lF8C hw0 (semResyncAtomicC idA idB L qep T inpE)) ρ := by
  dsimp only [semResyncAtomicC]
  refine resyncCore_qpred (fig8SmWireBij ℓ Pt) A inpE _ _ _ _ hqfInp rfl rfl ?_
    (fun _ => qd_dl_ij_f8 hnc hCap (Or.inl rfl) ((inpE.eval ρ).2.1, (inpE.eval ρ).2.2.2.2.2.2.1) hc0)
  dsimp only [onAcceptPureAtomicC, QueriesIn]
  exact ⟨trivial, trivial,
    ⟨trivial, ⟨⟨queriesIn_false_ghostAcceptC (fig8SmIface ℓ Pt) _ _, trivial⟩,
      queriesIn_false_modifyChainAcceptC (fig8SmIface ℓ Pt) _ _ _⟩, trivial⟩, trivial⟩

private theorem semFwdHookAtomicC_qpred {W_cap j N : ℕ} {hw0 : 0 < w}
    (A : AnsPred (reSampI f8BaseI (f8ReFn hw0)))
    {WD : SiteD aSessOps (reSampI f8BaseI (f8ReFn hw0))}
    (idA idB : IdentityKey) (L qep B_cap T Kc : ℕ) (hnc1 : natCap (j + 1) < 2 ^ 62)
    (hCap : 9 * W_cap + 1400 ≤ N) {Γ : List (Ty sSig)} {P : Env Γ → Prop} {Binp : ℕ}
    (inpE : Expr aSessOps Γ (fwdHookInpT ℓ Pt))
    (hinp : SOKw A WD P (lF8E hw0 inpE)
      (fun _ x => (∀ c0, x.2.2.2.2.2.2.2.1 = some c0 →
          SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0) ∧
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) x.2.2.2.2.2.2.2.2) Binp)
    {ρ : Env Γ} (hp : P ρ) (hρ : EnvFitsW w sEnc ρ) :
    compQFit A (f8QP N) (lF8C hw0 (semFwdHookAtomicC idA idB L qep B_cap T Kc inpE)) ρ := by
  have hnc : natCap j < 2 ^ 62 := lt_of_le_of_lt (natCap_mono (Nat.le_succ j)) hnc1
  dsimp only [semFwdHookAtomicC]
  refine liftSessReC_bind_sessOK_qpred (fig8SmWireBij ℓ Pt) hinp hp hρ
    (liftSessReE_qpred (fig8SmWireBij ℓ Pt) A inpE ρ) fun x ⟨hhon, hc'⟩ _ =>
    liftSessReC_caseOpt_qFree_qpred (fig8SmWireBij ℓ Pt) rfl
      (fun _ => semFwdAnswerAtomicC_qpred A idA idB L qep T hnc1 hCap (fwhToAnsInp .v0) rfl
        (.cons x ρ) hc')
      (fun c0 hopt => liftSessReC_ite_qpred_uncond (fig8SmWireBij ℓ Pt)
        (liftSessReC_bind_uncond_qpred (fig8SmWireBij ℓ Pt)
          (liftSessReC_qpred_of_queriesIn_false (fig8SmWireBij ℓ Pt) A _
            (by dsimp only [knownSeedBAtomicFastC, QueriesIn]
                exact ⟨trivial, queriesIn_false_knownSeedDecryptAtomicFastC idA idB _ _ _ _ _ _, trivial⟩) _)
          (fun r? => liftSessReC_caseOpt_qFree_qpred (fig8SmWireBij ℓ Pt) rfl
            (fun _ => liftSessReE_qpred (fig8SmWireBij ℓ Pt) A _ _)
            (fun r0 _ => semResyncAtomicC_qpred A idA idB L qep T hnc hCap _ rfl
              (.cons r0 (.cons r? (.cons c0 (.cons x ρ)))) (hhon c0 hopt))))
        (semFwdAnswerAtomicC_qpred A idA idB L qep T hnc1 hCap (fwhToAnsInp .v1) rfl
          (.cons c0 (.cons x ρ)) hc'))

private theorem recvSameBranchAtomicC_qpred {W_cap j N : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (idA idB : IdentityKey)
    (L qep B_cap T Kc : ℕ) {hw0 : 0 < w}
    (A : AnsPred (reSampI f8BaseI (f8ReFn hw0))) (qc : QueryCode f8BaseI)
    (hnc1 : natCap (j + 1) < 2 ^ 62) (hCap : 9 * W_cap + 1400 ≤ N)
    {ρ₀ : Env [recvSameInpT ℓ Pt]}
    (hp₀ : let x := envHd ρ₀; SatE (simFullT ℓ Pt) (simFullShp ℓ q j) x.1 ∧
      x.2.2.1.length ≤ W_cap ∧ x.2.2.2.2.1.2.2.2.2.1 ≤ natCap (j + 1) ∧
      x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
      (∀ c0, x.2.2.2.2.2.1 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0))
    (hρ₀ : EnvFitsW w sEnc ρ₀) :
    compQFit A (f8QP N) (lF8C hw0 (recvSameBranchAtomicC idA idB L qep B_cap T Kc .v0)) ρ₀ := by
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  rcases ρ₀ with (_ | ⟨x0, _ | _⟩); dsimp only [envHd] at hp₀; dsimp only [recvSameBranchAtomicC]
  refine liftSessReC_ret_bind_qFree_qpred (fig8SmWireBij ℓ Pt) rfl
    (liftSessReC_ite_qpred_uncond (fig8SmWireBij ℓ Pt) (liftSessReE_qpred (fig8SmWireBij ℓ Pt) A _ _) ?_)
  let P1 : Env [recvSameInpT ℓ Pt, recvSameInpT ℓ Pt] → Prop := fun ρ' => envHd ρ' = x0
  have hgT := getChainDE_pGet_poly_sessOK (W := Fig8G Pt ℓ) (I := fig8SmIface ℓ Pt) (j := j) (A := A) (qc := qc)
    hw64 (P := P1) (scBase (rsmSC .v0)) (rsmQ .v0) (rsmCi .v0) rfl rfl rfl fun ρ' hp' => by
      rcases ρ' with (_ | ⟨x, _⟩); dsimp only [P1, envHd] at hp'; subst hp'; exact hp₀.1.1.2.2.2.2.2.1
  have hmkC := (mkCE_pred_sessOK hw64 hw192
    (fun _ c' => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) c')
    (noGrow_sessOK (P := P1) (rsmHonest .v0) rfl fun ρ' hp' _ c0 hc0 => by
      rcases ρ' with (_ | ⟨x, _⟩); dsimp only [P1, envHd] at hp'; subst hp'
      have hs0 := hp₀.2.2.2.2 c0 hc0; exact ⟨⟨hs0.1.1.trans hncLe, hs0.1.2⟩, hs0.2.1.trans hncLe, hs0.2.2⟩)
    (mkWireCtPair_poly_sessOK (W_cap := W_cap) (j := j) hgT
      (noGrow_sessOK (P := P1) (poT? (rsmParsed .v0)) rfl fun _ _ _ => sat_optPt hPt _)
      (noGrow_sessOK (P := P1) (poLct (rsmParsed .v0)) rfl fun ρ' hp' _ => by
        rcases ρ' with (_ | ⟨x, _⟩); dsimp only [P1, envHd] at hp'; subst hp'
        exact ⟨hp₀.2.2.1, hp₀.2.2.2.1.trans hp₀.2.1⟩))).conseq (B' := 16000) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hz := fun {t : Ty sSig} (e : Expr aSessOps _ t) (hng : noGrowE e = true) =>
    noGrow_sessOK (A := A) (WD := WD16 hw0 qc) (P := P1) (Q := fun ρ' v => v = e.eval ρ') e hng (fun _ _ _ => rfl)
  exact semFwdHookAtomicC_qpred A idA idB L qep B_cap T Kc hnc1 hCap _
    ((liftSessReE_pair_sessOK (hz (rsmSC .v0) rfl) (liftSessReE_pair_sessOK (hz (rsmQ .v0) rfl)
      (liftSessReE_pair_sessOK (hz (rsmW .v0) rfl) (liftSessReE_pair_sessOK (hz (rsmIsDel .v0) rfl)
        (liftSessReE_pair_sessOK (hz (.some (rsmCi .v0)) rfl) (liftSessReE_pair_sessOK (hz (poPk (rsmParsed .v0)) rfl)
          (liftSessReE_pair_sessOK (hz (poPq' (rsmParsed .v0)) rfl)
            (liftSessReE_pair_sessOK (hz (rsmHonest .v0) rfl) hmkC)))))))).conseq
      (fun _ h => h) (fun ρ' _ hp' ⟨_, _, _, _, _, _, _, hhonEq, hcWire⟩ => by
        rcases ρ' with (_ | ⟨x, _⟩); rw [show x = x0 from hp'] at hhonEq
        exact ⟨fun c0 hc0 => hp₀.2.2.2.2 c0 (hhonEq.symm.trans hc0), hcWire⟩) le_rfl) rfl ⟨hρ₀.1, hρ₀⟩

private theorem recvNewOfFwdC_qpred {W_cap j N : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (idA idB : IdentityKey)
    (L qep B_cap T Kc : ℕ) {hw0 : 0 < w}
    (A : AnsPred (reSampI f8BaseI (f8ReFn hw0))) (qc : QueryCode f8BaseI)
    (hnc1 : natCap (j + 1) < 2 ^ 62) (hncFit : Fits w (natCap (j + 1)))
    (hCap : 9 * W_cap + 1400 ≤ N) {ρ₀ : Env [recvNewInpT ℓ Pt]}
    (hp₀ : let x := envHd ρ₀; SatE (simFullT ℓ Pt) (simFullShp ℓ q j) x.1 ∧ RawSnapsWF x.1.2.2.2 ∧
      x.2.2.1.length ≤ W_cap ∧ x.2.2.2.2.1.2.2.2.2.1 ≤ natCap (j + 1) ∧
      x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
      (∀ c0, x.2.2.2.2.2 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0))
    (hρ₀ : EnvFitsW w sEnc ρ₀) :
    compQFit A (f8QP N) (lF8C hw0 (recvNewOfFwdC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      (semFwdHookAtomicC idA idB L qep B_cap T Kc .v0))) ρ₀ := by
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  rcases ρ₀ with (_ | ⟨inp0, _ | _⟩); dsimp only [envHd] at hp₀
  let ρ₀ : Env [recvNewInpT ℓ Pt] := .cons inp0 .nil; dsimp only [recvNewOfFwdC]
  refine liftSessReC_ite_qpred_uncond (fig8SmWireBij ℓ Pt) (liftSessReE_qpred (fig8SmWireBij ℓ Pt) A _ ρ₀) ?_
  have hambBind := recvNewSCAmbE_sessOK (A := A) (qc := qc) hw64 q j hncFit
    (noGrow_sessOK (P := fun ρ' => ρ' = ρ₀) (.fst .v0) rfl fun ρ' hp' _ => by rw [hp']; exact ⟨hp₀.1, hp₀.2.1⟩)
    (noGrow_sessOK (P := fun ρ' => ρ' = ρ₀) (Q := fun _ _ => True) (.fst (.snd .v0)) rfl (fun _ _ _ => trivial))
  refine liftSessReC_bind_sessOK_qpred (fig8SmWireBij ℓ Pt) hambBind rfl hρ₀
    (liftSessReE_qpred (fig8SmWireBij ℓ Pt) A _ ρ₀) fun sAmb _ hsAmbFit => ?_
  let ρ₁ : Env [simFullT ℓ Pt, recvNewInpT ℓ Pt] := .cons sAmb ρ₀
  refine liftSessReC_ite_qpred_uncond (fig8SmWireBij ℓ Pt) (liftSessReE_qpred (fig8SmWireBij ℓ Pt) A _ ρ₁) ?_
  refine liftSessReC_caseOpt_qpred (fig8SmWireBij ℓ Pt)
    (noGrow_sessOK (A := A) (WD := WD16 hw0 qc) (P := fun ρ' => ρ' = ρ₁)
      (Q := fun _ (opt : (Ty.opt (PtT (ℓ := ℓ) (Pt := Pt))).denote) => ∀ x, opt = some x → True)
      (.fst (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v1))))))))) rfl (fun _ _ _ _ _ => trivial))
    (fun ρ' _ _ => liftSessReE_qpred (fig8SmWireBij ℓ Pt) A _ ρ')
    (fun ρ₂ hp₂ hρ₂ => ?_) rfl ⟨hsAmbFit, hρ₀⟩
  refine liftSessReC_ite_qpred_uncond (fig8SmWireBij ℓ Pt) (liftSessReE_qpred (fig8SmWireBij ℓ Pt) A _ ρ₂) ?_
  let P2 : Env [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt] → Prop := fun ρ' => envTl ρ' = ρ₁
  let epE : Expr aSessOps [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt] .nat :=
    pGet (mEpoch (ssMir (scBase (.fst .v2)))) (.fst (.snd .v2))
  have hep1 := addOne_poly_sessOK (W := Fig8G Pt ℓ) (I := fig8SmIface ℓ Pt) (j := j) (A := A) (qc := qc)
    hw64 hncFit (P := P2) epE rfl fun ρ' hp' => by
      rcases ρ' with (_ | ⟨_, tl⟩); rw [show tl = ρ₁ from hp']
      change (if (inp0.2.1 : Bool) = true then inp0.1.1.1.2.2.1.2 else inp0.1.1.1.2.2.1.1) ≤ natCap j
      cases inp0.2.1 <;> [exact hp₀.1.1.1.2.2.1.1; exact hp₀.1.1.1.2.2.1.2]
  have hev2 := recvNewEvictedE_sessOK
    (noGrow_sessOK (A := A) (WD := WD16 hw0 qc) (P := P2) (Q := fun _ _ => True)
      (.snd (.snd (.snd (.snd (.snd .v2))))) rfl (fun _ _ _ => trivial)) (hep1 <~T le_rfl)
  let Qc2 : Env [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt] → (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote → Prop :=
    fun _ c' => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) c'
  have hfb2 := mkWireCtPair_poly_sessOK (W_cap := W_cap) (j := j) hep1
    (noGrow_sessOK (A := A) (WD := WD16 hw0 qc) (P := P2) (.some .v0) rfl fun _ _ _ => sat_optPt hPt _)
    (noGrow_sessOK (A := A) (WD := WD16 hw0 qc) (P := P2)
      (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v2))))))))) rfl fun ρ' hp' _ => by
        rcases ρ' with (_ | ⟨_, tl⟩); rw [show tl = ρ₁ from hp']
        exact ⟨hp₀.2.2.2.1, hp₀.2.2.2.2.1.trans hp₀.2.2.1⟩)
  have hc'Arg2 := (liftSessReE_ite_sessOK (Q := Qc2) hev2 (hfb2 <~ (Nat.zero_le 16000))
    ((mkCE_pred_sessOK (A := A) (qc := qc) hw64 hw192 Qc2
      (noGrow_sessOK (.snd (.snd (.snd (.snd (.snd .v2))))) rfl fun ρ' hp' _ c0 hc0 => by
        rcases ρ' with (_ | ⟨_, tl⟩); rw [show tl = ρ₁ from hp'] at hc0
        have hs0 := hp₀.2.2.2.2.2 c0 hc0
        exact ⟨⟨hs0.1.1.trans hncLe, hs0.1.2⟩, hs0.2.1.trans hncLe, hs0.2.2⟩) hfb2).conseq
      (B' := 16000) (fun _ h => h) (fun _ _ _ h => h) (by omega))).conseq
    (B' := 16000) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hhonArg2 : SOKw A (WD16 hw0 qc) P2 (lF8E hw0 (.ite
      (recvNewEvictedE (.snd (.snd (.snd (.snd (.snd .v2))))) (.add epE (.nat 1)))
      .none (.snd (.snd (.snd (.snd (.snd .v2)))))))
      (fun _ opt => ∀ c0, opt = some c0 →
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0) 0 :=
    (liftSessReE_ite_sessOK hev2 (noGrow_sessOK .none rfl (fun _ _ _ _ h => nomatch h))
      (noGrow_sessOK (.snd (.snd (.snd (.snd (.snd .v2))))) rfl fun ρ' hp' _ c0 hc0 => by
        rcases ρ' with (_ | ⟨_, tl⟩); rw [show tl = ρ₁ from hp'] at hc0; exact hp₀.2.2.2.2.2 c0 hc0))
      <~ (by omega)
  have hz2 := fun {t : Ty sSig} (e : Expr aSessOps _ t) (hng : noGrowE e = true) =>
    noGrow_sessOK (A := A) (WD := WD16 hw0 qc) (P := P2) (Q := fun ρ' v => v = e.eval ρ') e hng (fun _ _ _ => rfl)
  exact callSub1C_qpred (fig8SmWireBij ℓ Pt)
    ((liftSessReE_pair_sessOK (hz2 .v1 rfl) (liftSessReE_pair_sessOK (hz2 (.fst (.snd .v2)) rfl)
      (liftSessReE_pair_sessOK (hz2 (.fst (.snd (.snd .v2))) rfl)
        (liftSessReE_pair_sessOK (hz2 (.fst (.snd (.snd (.snd .v2)))) rfl)
          (liftSessReE_pair_sessOK (hz2 .none rfl)
            (liftSessReE_pair_sessOK (hz2 (.fst (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v2)))))))) rfl)
              (liftSessReE_pair_sessOK (hz2 (.fst (.fst (.snd (.snd (.snd (.snd .v2)))))) rfl)
                (liftSessReE_pair_sessOK hhonArg2 hc'Arg2)))))))).conseq
      (Q' := fun _ (x : (fwdHookInpT ℓ Pt).denote) => (∀ c0, x.2.2.2.2.2.2.2.1 = some c0 →
          SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0) ∧
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) x.2.2.2.2.2.2.2.2)
      (fun _ h => h) (fun _ _ _ ⟨_, _, _, _, _, _, _, hhonSat, hcWire⟩ => ⟨hhonSat, hcWire⟩) le_rfl)
    (fun ρf hpf hρf => semFwdHookAtomicC_qpred A idA idB L qep B_cap T Kc hnc1 hCap .v0
      (noGrow_sessOK (A := A) (WD := WD16 hw0 qc) (P := fun ρ' => ρ' = ρf) .v0 rfl fun ρ' hp' _ => by
        rw [hp']; rcases ρf with (_ | ⟨_, _⟩); exact hpf) rfl hρf)
    hp₂.1 hρ₂

private theorem recvHookOfBranchesC_qpred {W_cap qep j N : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6) (idA idB : IdentityKey)
    {hw0 : 0 < w} (A : AnsPred (reSampI f8BaseI (f8ReFn hw0))) (qc : QueryCode f8BaseI)
    (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 A qc)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q) (hWio : Fits w (400 * W_cap + 2 ^ 31))
    (hCap : 9 * W_cap + 1400 ≤ N) {ρ₀ : Env [recvHookInpT ℓ Pt]}
    (hp₀ : SatE (simFullT ℓ Pt) (simFullShp ℓ q j) (envHd ρ₀).1 ∧ RawSnapsWF (envHd ρ₀).1.2.2.2 ∧
      HonestSerLeBase (ℓ := ℓ) (Pt := Pt) (envHd ρ₀).1.1 ∧ (envHd ρ₀).2.2.1.length ≤ W_cap)
    (hρ₀ : EnvFitsW w sEnc ρ₀) :
    let fwdSpec := simFig8FwdHookSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    let sameSpec := simFig8RecvSameSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    let newSpec := simFig8RecvNewSpec_of_fwd C K Dh encPt encT decT lam idA idB qep q
      fwdSpec.comp fwdSpec.hq fwdSpec.hcost fwdSpec.hdesc fwdSpec.heval
    compQFit A (f8QP N) (lF8C hw0 (recvHookOfBranchesC C K Dh encPt encT decT lam idA idB q
      sameSpec.comp newSpec.comp)) ρ₀ := by
  intro fwdSpec sameSpec newSpec
  rcases ρ₀ with (_ | ⟨inp0, _ | _⟩); dsimp only [envHd] at hp₀
  have hnc1 : natCap (j + 1) < 2 ^ 62 := by dsimp only [natCap]; linarith
  have hncFit : Fits w (natCap (j + 1)) := fits64 hw64 (lt_trans hnc1 (by norm_num))
  have hqFit : Fits w q := fits64 hw64 (by clear * - hq32; omega)
  have hW100 : Fits w (100 * W_cap + 2 ^ 30) := fits_mono (by omega) hWio
  dsimp only [recvHookOfBranchesC]
  refine parseRecvGate_qpred (fig8SmWireBij ℓ Pt) (W_cap := W_cap) (j := j) hw64 hw192 hPt hℓ
    idA idB A qc hCrypto hWio _ _ _ (.fst (.snd .v0)) (pGet (ssPq (scBase (.fst .v0))) (.fst (.snd .v0)))
    (.fst (.snd (.snd .v0))) rfl rfl rfl _ inp0 hρ₀
    (by
      change SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
        (if (inp0.2.1 : Bool) = true then inp0.1.1.2.1.2 else inp0.1.1.2.1.1)
      cases inp0.2.1 <;> [exact hp₀.1.1.2.1.1; exact hp₀.1.1.2.1.2]) hp₀.2.2.2
    fun parseOpt parsed _ hparseFit hparsedFit hpnLe hlctLen => ?_
  let ρ₂ : Env [parseOutT ℓ Pt, .opt (parseOutT ℓ Pt), recvHookInpT ℓ Pt] := .cons parsed (.cons parseOpt (.cons inp0 .nil))
  have hhonLkp := sessOK_qFree_with_eq (W := Fig8G Pt ℓ) rfl
    ((honestFindE_sessOK (A := A) (qc := qc) hw64 hw192 hℓ q q j W_cap hqFit hW100
      (P := fun ρ' => ρ' = ρ₂) (sCE := .fst .v2) (qBE := .fst (.snd .v2)) (wE := .fst (.snd (.snd .v2)))
      (noGrow_sessOK _ rfl fun ρ' hp' _ => by rw [hp']; exact hp₀.1)
      (noGrow_sessOK _ rfl (fun _ _ _ => trivial))
      (noGrow_sessOK _ rfl fun ρ' hp' _ => by rw [hp']; exact hp₀.2.2.2)) <~
      (by omega : _ ≤ q * (150 * ℓ + 2 ^ 27) + 2 ^ 20))
  refine liftSessReC_bind_sessOK_qpred (fig8SmWireBij ℓ Pt) hhonLkp rfl
    ⟨hparsedFit, hparseFit, hρ₀⟩ (liftSessReE_qpred (fig8SmWireBij ℓ Pt) A _ ρ₂)
    fun honOpt ⟨hhonPost, hhonEq⟩ hhonFit => ?_
  have hhonWire : ∀ c0, honOpt = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0 :=
    fun c0 hc0 => wireFig8CtShp_replace_ser (hhonPost c0 hc0)
      ((honestLookupE_ser_le (hhonEq.symm.trans hc0) rfl hp₀.2.2.1).trans hp₀.2.2.2)
  exact liftSessReC_caseOpt_qFree_qpred (fig8SmWireBij ℓ Pt) (by apply qFree_findChainIdxE <;> rfl)
    (ρ := .cons honOpt ρ₂)
    (fun _ => callSub1C_qFree_qpred (fig8SmWireBij ℓ Pt) rfl
      (v := (inp0.1, inp0.2.1, inp0.2.2.1, inp0.2.2.2, parsed, honOpt)) rfl
      (recvNewOfFwdC_qpred hw64 hw192 hPt idA idB q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000)
        A qc hnc1 hncFit hCap ⟨hp₀.1, hp₀.2.1, hp₀.2.2.2, hpnLe, hlctLen, hhonWire⟩
        ⟨⟨hρ₀.1.1, hρ₀.1.2.1, hρ₀.1.2.2.1, hρ₀.1.2.2.2, hparsedFit, hhonFit⟩, trivial⟩))
    (fun ci hci => callSub1C_qFree_qpred (fig8SmWireBij ℓ Pt) rfl
      (v := (inp0.1, inp0.2.1, inp0.2.2.1, inp0.2.2.2, parsed, honOpt, ci)) rfl
      (recvSameBranchAtomicC_qpred hw64 hw192 hPt idA idB q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000)
        A qc hnc1 hCap ⟨hp₀.1, hp₀.2.2.2, hpnLe, hlctLen, hhonWire⟩
        ⟨⟨hρ₀.1.1, hρ₀.1.2.1, hρ₀.1.2.2.1, hρ₀.1.2.2.2, hparsedFit, hhonFit,
          fits64 hw64 (lt_trans (findChainIdxE_eval_lt_five hci) (by norm_num))⟩, trivial⟩))

end F8RecvWalk

/-! ## §3. `#52` DF Receive-Arm Length Walk (`dfRecvHookC_qpred`) -/

section DFRecvWalk

variable {ℓ w qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "dfBaseI" => sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "dfReFn" => sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
local notation "lDFE" => liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "lDFC" => liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "dfQP" N => sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt)
  (fun x => List.length (BitCodec.encode x) ≤ N)
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

private theorem singletonWk_renComp_df_qpred {N : ℕ} {hw0 : 0 < w}
    {A : AnsPred (reSampI dfBaseI (dfReFn hw0))}
    {WD : SiteD aSessOps (reSampI dfBaseI (dfReFn hw0))}
    {Γ : List (Ty sSig)} {a t : Ty sSig} {P : Env Γ → Prop} {Pa : a.denote → Prop} {Barg : ℕ}
    {c : Comp aSessOps (fig8SmIfaceDF ℓ Pt) [a] t} {argE : Expr aSessOps Γ a}
    (harg : SOKw A WD P (lDFE hw0 argE) (fun _ va => Pa va) Barg)
    (hc : ∀ ρ₀ : Env [a], Pa (envHd ρ₀) → EnvFitsW w sEnc ρ₀ → compQFit A (dfQP N) (lDFC hw0 c) ρ₀)
    {ρ : Env Γ} (hp : P ρ) (hρ : EnvFitsW w sEnc ρ) :
    compQFit A (dfQP N) (lDFC hw0 (Comp.bind (I := fig8SmIfaceDF ℓ Pt)
      (Comp.ret (I := fig8SmIfaceDF ℓ Pt) argE) (renComp singletonWk c))) ρ := by
  let cW : Comp aSessOps (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) [a] t := c
  have heq : renComp (Γ₂ := a :: Γ) singletonWk cW = wkTop1CompH cW := by
    rw [renComp_eq_renameM]; dsimp only [wkTop1CompH]; congr 1; funext u v
    cases v with | zero => rfl | succ v' => exact nomatch v'
  exact compQFit_congr ((congrArg (lDFC hw0) rfl).trans
      (congrArg (fun rc => lDFC hw0 (.bind (.ret argE) rc)) heq))
    (wkTop1CompH_qpred (fig8SmDFWireBij ℓ Pt) harg hc hp hρ)

omit [BitCodec Pt] [SampleableType Pt] in
private theorem fwdHonestCE_ser_le {Lq : ℕ} {Γ : List (Ty sSig)}
    {sE : Expr aSessOps Γ (simBaseT ℓ Pt)} {qBE : Expr aSessOps Γ .bool}
    {wE : Expr aSessOps Γ (B 32)} {ρ : Env Γ} {c0 : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hc0 : (fwdHonestCE C K Dh encPt encT decT lam Lq sE qBE wE).eval ρ = some c0)
    (hHon : HonestSerLeBase (ℓ := ℓ) (Pt := Pt) (sE.eval ρ)) :
    c0.2.2.1.1.length ≤ (wE.eval ρ).length := by
  dsimp only [fwdHonestCE, eLet, ssHonest, Expr.v0, Expr.v1, Expr.eval, Env.get] at hc0
  rcases hf : List.find? _ (List.take Lq ((Env.cons (t := .prod (simBaseT ℓ Pt) (.prod .bool (B 32)))
      (sE.eval ρ, (qBE.eval ρ, wE.eval ρ)) ρ).get Var.zero).1.2.2.2.2.1) with _ | wc
  · rw [hf] at hc0; exact nomatch hc0
  · rw [hf] at hc0; injection hc0 with hc0'; rw [← hc0']
    have hpred := List.find?_some hf
    exact honestSerLe_mem hHon (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
      (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hpred).1)

private theorem fwdAnswerC_qpred {W_cap Lq T j N : ℕ} {hw0 : 0 < w}
    (A : AnsPred (reSampI dfBaseI (dfReFn hw0))) (idA idB : IdentityKey)
    (hnc1 : natCap (j + 1) < 2 ^ 62) (hCap : 9 * W_cap + 1400 ≤ N) {Γ : List (Ty sSig)}
    (stE : Expr aSessOps Γ (dfStepT ℓ Pt)) (qBE : Expr aSessOps Γ .bool) (wE : Expr aSessOps Γ (B 32))
    (isDelE : Expr aSessOps Γ .bool) (ci?E : Expr aSessOps Γ (.opt .nat)) (pkE : Expr aSessOps Γ PK)
    (pq'E : Expr aSessOps Γ (B 32)) (c'E : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (hqfTup : qFree (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
      (.pair stE (.pair qBE (.pair wE (.pair isDelE (.pair ci?E (.pair pkE (.pair pq'E c'E))))))) = true)
    (ρ : Env Γ) (hc' : SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) (c'E.eval ρ)) :
    compQFit A (dfQP N) (lDFC hw0 (fwdAnswerC C K idA idB Dh encPt encT decT lam qep Lq T
      stE qBE wE isDelE ci?E pkE pq'E c'E)) ρ := by
  dsimp only [fwdAnswerC]
  refine answerCore_qpred (fig8SmDFWireBij ℓ Pt) A _ _ _ _ _ hqfTup
    (liftSessReC_query_qFree_qpred' (fig8SmDFWireBij ℓ Pt) rfl
      (qd_dl_ij_df hnc1 hCap (Or.inl rfl) (qBE.eval ρ, c'E.eval ρ) hc'))
    (liftSessReC_query_qFree_qpred' (fig8SmDFWireBij ℓ Pt) rfl
      (qd_dl_ij_df hnc1 hCap (Or.inr rfl) (qBE.eval ρ, c'E.eval ρ) hc')) ?_
  dsimp only [QueriesIn]
  exact ⟨trivial, trivial, ⟨trivial, ⟨⟨queriesIn_false_ghostAcceptC (fig8SmIfaceDF ℓ Pt) _ _, trivial⟩,
    queriesIn_false_modifyChainAcceptC (fig8SmIfaceDF ℓ Pt) _ _ _⟩, trivial⟩, trivial⟩

private theorem fwdResyncC_qpred {W_cap Lq T j N : ℕ} {hw0 : 0 < w}
    (A : AnsPred (reSampI dfBaseI (dfReFn hw0))) (idA idB : IdentityKey)
    (hnc : natCap j < 2 ^ 62) (hCap : 9 * W_cap + 1400 ≤ N) {Γ : List (Ty sSig)}
    (stE : Expr aSessOps Γ (dfStepT ℓ Pt)) (qBE : Expr aSessOps Γ .bool) (wE : Expr aSessOps Γ (B 32))
    (ci?E : Expr aSessOps Γ (.opt .nat)) (pkE : Expr aSessOps Γ PK) (pq'E : Expr aSessOps Γ (B 32))
    (c0E : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) (inE : Expr aSessOps Γ (.opt (kDecOutT ℓ Pt)))
    (hqfTup : qFree (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
      (.pair stE (.pair qBE (.pair wE (.pair ci?E (.pair pkE (.pair pq'E (.pair c0E inE))))))) = true)
    (ρ : Env Γ) (hc0 : SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) (c0E.eval ρ)) :
    compQFit A (dfQP N) (lDFC hw0 (fwdResyncC C K idA idB Dh encPt encT decT lam qep Lq T
      stE qBE wE ci?E pkE pq'E c0E inE)) ρ := by
  dsimp only [fwdResyncC]
  refine resyncCore_qpred (fig8SmDFWireBij ℓ Pt) A _ _ _ _ _ hqfTup rfl rfl ?_
    (fun _ => qd_dl_ij_df hnc hCap (Or.inl rfl) (qBE.eval ρ, c0E.eval ρ) hc0)
  dsimp only [QueriesIn]
  exact ⟨trivial, trivial, ⟨trivial, ⟨⟨queriesIn_false_ghostAcceptC (fig8SmIfaceDF ℓ Pt) _ _, trivial⟩,
    queriesIn_false_modifyChainAcceptC (fig8SmIfaceDF ℓ Pt) _ _ _⟩, trivial⟩, trivial⟩

section DFPriv

variable [Inhabited Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
  (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6) {hw0 : 0 < w}
  (idA idB : IdentityKey) (capTag : SMTagDF → ℕ)
  (A : AnsPred (reSampI
    (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)))
  (qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
  (hSuite : DFQuerySuite C K Dh encPt encT decT lam w hw0 capTag A qc)

include hw64 hw192 hPt hℓ capTag A qc hSuite

private theorem sameWireFig8AtomicE_ser_eq_sessOK (W_cap : ℕ) (hWio : Fits w (100 * W_cap + 2 ^ 30))
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {c1 c2 : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))} (f1 : Env Γ → Bytes) (targetSer : Bytes)
    (hc1 : SOKw A (WD16 hw0 qc) P (lDFE hw0 c1) (fun ρ v => v.2.2.1.1.length ≤ L_honest ℓ ∧ v.2.2.1.1 = f1 ρ) 0)
    (hc2 : SOKw A (WD16 hw0 qc) P (lDFE hw0 c2) (fun _ v => v.2.2.1.1.length ≤ W_cap ∧ v.2.2.1.1 = targetSer) 0) :
    SOKw A (WD16 hw0 qc) P (lDFE hw0 (sameWireFig8AtomicE c1 c2))
      (fun ρ b => b = true → f1 ρ = targetSer) (150 * ℓ + 2 ^ 28) := by
  dsimp only [sameWireFig8AtomicE, opPure, eLet]
  let tTop := Ty.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (fig8CtT (ℓ := ℓ) (Pt := Pt))
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ ((envHd ρ₁).1.2.2.1.1.length ≤ L_honest ℓ ∧ (envHd ρ₁).1.2.2.1.1 = f1 (envTl ρ₁)) ∧
      ((envHd ρ₁).2.2.2.1.1.length ≤ W_cap ∧ (envHd ρ₁).2.2.2.1.1 = targetSer)
  let xE : Expr aSessOps (tTop :: Γ) fig8CtT := .fst .v0
  let yE : Expr aSessOps (tTop :: Γ) fig8CtT := .snd .v0
  have hbytesEq : SOKw A (WD16 hw0 qc) P1 (lDFE hw0
        (sOpPure (.bytesEq 32 32) (.pair (.fst (.fst (.snd (.snd xE)))) (.fst (.fst (.snd (.snd yE)))))))
      (fun ρ₁ b => b = true → f1 (envTl ρ₁) = targetSer) (150 * ℓ + 2 ^ 27) := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A _
      (fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨⟨_, _⟩, _⟩); exact ⟨⟨trivial, trivial⟩, trivial, bytesEq_honest_ioFits Pt hw192 hℓ hWio hp₁.2.1.1 hp₁.2.2.1⟩)
      (fun ρ₁ hp₁ _ hb => by rcases ρ₁ with (_ | ⟨⟨_, _⟩, _⟩); rw [← hp₁.2.1.2, ← hp₁.2.2.2]; exact beq_iff_eq.mp hb)
      (fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨⟨_, _⟩, _⟩); exact (Nat.zero_add _).trans_le (bytesEq_honest_work_le hw64 qc hp₁.2.1.1))
  have hu64Eq : SOKw A (WD16 hw0 qc) P1 (lDFE hw0
        (sOpPure .u64Eq (.pair (.snd (.fst (.snd (.snd xE)))) (.snd (.fst (.snd (.snd yE))))))) (fun _ _ => True) 10000 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A _
      (fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial, fits64 hw64 (by change opFitsK * w * 5 < 2 ^ 64; dsimp only [opFitsK]; omega)⟩)
      (fun _ _ _ => trivial) (fun ρ₁ _ _ => by
        rcases ρ₁ with (_ | ⟨⟨c1v, c2v⟩, _⟩)
        exact (Nat.zero_add _).trans_le ((pureOp_siteD1600_le hw64 qc .u64Eq
          (c1v.2.2.1.2, c2v.2.2.1.2)).trans (by change 1600 * (2 + 4) ≤ 10000; norm_num)))
  exact (liftSessReE_letE_sessOK (Qb := fun ρ b => b = true → f1 ρ = targetSer)
    (liftSessReE_pair_sessOK hc1 hc2)
    ((liftSessReE_and_sessOK
      (noGrow_sessOK (P := P1) (Q := fun _ _ => True) (.eqN (.fst (.fst xE)) (.fst (.fst yE))) rfl fun _ _ _ => trivial)
      (liftSessReE_and_sessOK (optPtEqAtomicE_df_sessOK hw64 hw192 hPt hℓ capTag A qc hSuite (P := P1)
          (noGrow_sessOK (.snd (.fst xE)) rfl fun _ _ _ => trivial) (noGrow_sessOK (.snd (.fst yE)) rfl fun _ _ _ => trivial))
        (liftSessReE_and_sessOK
          (noGrow_sessOK (P := P1) (Q := fun _ _ => True) (.eqN (.fst (.snd xE)) (.fst (.snd yE))) rfl fun _ _ _ => trivial)
          (liftSessReE_and_sessOK hbytesEq hu64Eq)))).conseq
      (Q' := fun ρ₁ b => b = true → f1 (envTl ρ₁) = targetSer) (fun _ h => h)
      (fun _ _ _ ⟨_, _, hv1, _, ⟨_, _, hv2, _, ⟨_, _, hv3, _, ⟨_, _, hv4, hb4, _⟩⟩⟩⟩ hb => by
        rw [hv1] at hb; have h1 := (Bool.and_eq_true_iff.mp hb).2; rw [hv2] at h1
        have h2 := (Bool.and_eq_true_iff.mp h1).2; rw [hv3] at h2
        have h3 := (Bool.and_eq_true_iff.mp h2).2; rw [hv4] at h3; exact hb4 (Bool.and_eq_true_iff.mp h3).1) le_rfl)).conseq
    (B' := 150 * ℓ + 2 ^ 28) (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem fwdProbeC_qpred {W_cap Lq j N : ℕ}
    (hLq : Fits w Lq) (hW100 : Fits w (100 * W_cap + 2 ^ 30)) (hnc1 : natCap (j + 1) < 2 ^ 62)
    (hCapDf : 18 * W_cap + 2800 ≤ N) {Γ : List (Ty sSig)}
    (qBE : Expr aSessOps Γ .bool) (c'E : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (exE : Expr aSessOps Γ (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))))
    (hngQ : noGrowE qBE = true) (hngC : noGrowE c'E = true) (hngEx : noGrowE exE = true)
    {ρ : Env Γ} (hρ : EnvFitsW w sEnc ρ)
    (hc' : SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) (c'E.eval ρ))
    (hex : SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) (listCap q j, honestFig8CtShp ℓ (natCap j)) (exE.eval ρ)) :
    compQFit A (dfQP N) (lDFC hw0 (fwdProbeC C K Dh encPt encT decT lam Lq qBE c'E exE)) ρ := by
  have hnc : natCap j < 2 ^ 62 := lt_of_le_of_lt (natCap_mono (Nat.le_succ j)) hnc1
  let tupT := Ty.prod .bool (.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))))
  dsimp only [fwdProbeC]
  refine liftSessReC_bind_sessOK_qpred (fig8SmDFWireBij ℓ Pt)
    (noGrow_sessOK (A := A) (WD := WD16 hw0 qc) (P := fun ρ' => ρ' = ρ)
      (Q := fun _ tv => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) tv.2.1 ∧
        SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) (listCap q j, honestFig8CtShp ℓ (natCap j)) tv.2.2)
      (.pair qBE (.pair c'E exE)) (noGrowE_pair hngQ (noGrowE_pair hngC hngEx)) fun _ hp' _ => hp' ▸ ⟨hc', hex⟩)
    rfl hρ (liftSessReE_qpred (fig8SmDFWireBij ℓ Pt) A _ ρ) fun tv ⟨hc'v, hexv⟩ htvFit => ?_
  let P1 : Env (tupT :: Γ) → Prop := fun ρ₁ =>
    SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) (envHd ρ₁).2.1 ∧
    (envHd ρ₁).2.1.2.2.1.1 = tv.2.1.2.2.1.1 ∧
    SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) (listCap q j, honestFig8CtShp ℓ (natCap j)) (envHd ρ₁).2.2
  have hfind := (liftSessReE_findB_sessOK Lq Lq hLq
    (noGrow_sessOK (P := P1) (.snd (.snd .v0)) rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _⟩); exact ⟨List.length_take_le Lq _, fun c0 hc0 => hp₁.2.2.2 c0 (List.mem_of_mem_take hc0)⟩)
    (sameWireFig8AtomicE_ser_eq_sessOK hw64 hw192 hPt hℓ capTag A qc hSuite W_cap hW100
      (P := fun ρf => P1 (envTl ρf) ∧ SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) (envHd ρf))
      (c1 := .v0) (c2 := .fst (.snd .v1)) (fun ρf => (envHd ρf).2.2.1.1) tv.2.1.2.2.1.1
      (noGrow_sessOK _ rfl fun ρf hpf _ => by rcases ρf with (_ | ⟨_, _⟩); exact ⟨len_le_of_sat_bytes32 hpf.2.2.2.1.1, rfl⟩)
      (noGrow_sessOK _ rfl fun ρf hpf _ => by
        rcases ρf with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact ⟨len_le_of_sat_bytes32 hpf.1.1.2.2.1.1, hpf.1.2.1⟩))).conseq
    (B' := Lq * (150 * ℓ + 2 ^ 28))
    (Q' := fun _ res => ∀ c0, res = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0)
    (fun _ h => h) (fun _ _ _ h c0 hc0 =>
      wireFig8CtShp_replace_ser (L := L_honest ℓ) (h c0 hc0).1 ((h c0 hc0).2 rfl ▸ len_le_of_sat_bytes32 hc'v.2.2.1.1))
    (Nat.zero_add _).le
  refine liftSessReC_caseOpt_qpred (fig8SmDFWireBij ℓ Pt) hfind
    (fun ρ' _ _ => liftSessReE_qpred (fig8SmDFWireBij ℓ Pt) A _ ρ')
    (fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨c0, _ | ⟨⟨qBv, c'v', _⟩, _⟩⟩)
      exact liftSessReC_bind_uncond_qpred (fig8SmDFWireBij ℓ Pt)
        (liftSessReC_query_qFree_qpred' (fig8SmDFWireBij ℓ Pt) rfl (qd_df_probe hnc hnc1 hCapDf (qBv, (c0, c'v')) hp₂.2 hp₂.1.1))
        (fun _ => liftSessReE_qpred (fig8SmDFWireBij ℓ Pt) A _ _)) ⟨hc'v, rfl, hexv⟩ ⟨htvFit, hρ⟩

include idA idB

private theorem fwdHookC_qpred {W_cap j N : ℕ}
    (hqFit : Fits w q) (hW100 : Fits w (100 * W_cap + 2 ^ 30)) (hnc1 : natCap (j + 1) < 2 ^ 62)
    (hCapDlIj : 9 * W_cap + 1400 ≤ N) (hCapDf : 18 * W_cap + 2800 ≤ N)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} {Binp : ℕ}
    (stE : Expr aSessOps Γ (dfStepT ℓ Pt)) (qBE : Expr aSessOps Γ .bool) (wE : Expr aSessOps Γ (B 32))
    (isDelE : Expr aSessOps Γ .bool) (ci?E : Expr aSessOps Γ (.opt .nat)) (pkE : Expr aSessOps Γ PK)
    (pq'E : Expr aSessOps Γ (B 32)) (honestCE : Expr aSessOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))))
    (c'E : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (hinp : SOKw A (WD16 hw0 qc) P (lDFE hw0 (t := dfFwdInT ℓ Pt)
      (.pair stE (.pair qBE (.pair wE (.pair isDelE (.pair ci?E (.pair pkE (.pair pq'E (.pair honestCE c'E)))))))))
      (fun _ x => SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) (listCap q j, honestFig8CtShp ℓ (natCap j)) x.1.2 ∧
        (∀ c0, x.2.2.2.2.2.2.2.1 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0) ∧
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) x.2.2.2.2.2.2.2.2) Binp)
    {ρ : Env Γ} (hp : P ρ) (hρ : EnvFitsW w sEnc ρ) :
    compQFit A (dfQP N) (lDFC hw0 (fwdHookC C K idA idB Dh encPt encT decT lam qep q
      stE qBE wE isDelE ci?E pkE pq'E honestCE c'E)) ρ := by
  have hnc : natCap j < 2 ^ 62 := lt_of_le_of_lt (natCap_mono (Nat.le_succ j)) hnc1
  dsimp only [fwdHookC]
  refine liftSessReC_bind_sessOK_qpred (fig8SmDFWireBij ℓ Pt) hinp hp hρ
    (liftSessReE_qpred (fig8SmDFWireBij ℓ Pt) A _ ρ) fun x ⟨hex, hhon, hc'⟩ hxFit => ?_
  let ρ₁ : Env (dfFwdInT ℓ Pt :: Γ) := .cons x ρ
  refine liftSessReC_caseOpt_qFree_qpred (fig8SmDFWireBij ℓ Pt) rfl
    (fun _ => fwdAnswerC_qpred (qep := qep) A idA idB hnc1 hCapDlIj _ _ _ _ _ _ _ _ rfl ρ₁ hc')
    fun c0 hc0Eq => ?_
  have hc0Fit : ValFitsW w sEnc (fig8CtT (ℓ := ℓ) (Pt := Pt)) c0 := by
    have h := hxFit.2.2.2.2.2.2.2.1; rw [show x.2.2.2.2.2.2.2.1 = some c0 from hc0Eq] at h; exact h
  let ρ₂ : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: dfFwdInT ℓ Pt :: Γ) := .cons c0 ρ₁
  refine liftSessReC_ite_qpred_uncond (fig8SmDFWireBij ℓ Pt) ?_
    (fwdAnswerC_qpred (qep := qep) A idA idB hnc1 hCapDlIj _ _ _ _ _ _ _ _ rfl ρ₂ hc')
  refine liftSessReC_bind_uncond_qpred (fig8SmDFWireBij ℓ Pt)
    (liftSessReC_qpred_of_queriesIn_false (fig8SmDFWireBij ℓ Pt) A _ (by
      dsimp only [knownSeedBAtomicFastC, QueriesIn]
      exact ⟨trivial, queriesIn_false_knownSeedDecryptAtomicFastC idA idB (fig8SmIfaceDF ℓ Pt) _ _ _ _ _, trivial⟩) ρ₂)
    fun res => liftSessReC_caseOpt_qFree_qpred (fig8SmDFWireBij ℓ Pt) rfl
      (fun hnone => by
        have hresNone : res = none := hnone; subst hresNone
        exact liftSessReC_bind_uncond_qpred (fig8SmDFWireBij ℓ Pt)
          (fwdProbeC_qpred hw64 hw192 hPt hℓ capTag A qc hSuite hqFit hW100 hnc1 hCapDf
            (.fst (.snd .v2)) (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))) (.snd (.fst .v2))
            rfl rfl rfl ⟨trivial, hc0Fit, hxFit, hρ⟩ hc' hex)
          (fun _ => liftSessReE_qpred (fig8SmDFWireBij ℓ Pt) A _ _))
      (fun inner _ => fwdResyncC_qpred (qep := qep) A idA idB hnc hCapDlIj
        _ _ _ _ _ _ _ _ rfl (.cons inner (.cons res ρ₂)) (hhon c0 hc0Eq))

private theorem fwdRecvSameC_qpred {W_cap j N : ℕ}
    (hqFit : Fits w q) (hW100 : Fits w (100 * W_cap + 2 ^ 30)) (hnc1 : natCap (j + 1) < 2 ^ 62)
    (hCapDlIj : 9 * W_cap + 1400 ≤ N) (hCapDf : 18 * W_cap + 2800 ≤ N) {ρ₀ : Env [dfRecvSameInT ℓ Pt]}
    (hp₀ : let x := envHd ρ₀; SatE (dfStepT ℓ Pt) (dfStepShp ℓ q j) x.1 ∧ x.2.2.1.length ≤ W_cap ∧
      x.2.2.2.2.1.2.2.2.2.1 ≤ natCap (j + 1) ∧ x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
      (∀ c0, x.2.2.2.2.2.1 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0))
    (hρ₀ : EnvFitsW w sEnc ρ₀) :
    compQFit A (dfQP N) (lDFC hw0 (fwdRecvSameC C K idA idB Dh encPt encT decT lam qep q)) ρ₀ := by
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  rcases ρ₀ with (_ | ⟨x0, _ | _⟩); dsimp only [envHd] at hp₀
  let ρ₀ : Env [dfRecvSameInT ℓ Pt] := .cons x0 .nil; let P1 : Env [dfRecvSameInT ℓ Pt] → Prop := fun ρ' => ρ' = ρ₀
  dsimp only [fwdRecvSameC]
  refine liftSessReC_ite_qpred_uncond (fig8SmDFWireBij ℓ Pt) (liftSessReE_qpred (fig8SmDFWireBij ℓ Pt) A _ ρ₀) ?_
  have hgT := getChainDE_pGet_poly_sessOK (W := Fig8DFG Pt ℓ) (I := fig8SmIfaceDF ℓ Pt) (j := j) (A := A) (qc := qc)
    hw64 (P := P1) (scBase (.fst (.fst .v0))) (.fst (.snd .v0)) (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))
    rfl rfl rfl fun ρ' hp' => by rw [hp']; exact hp₀.1.1.1.2.2.2.2.2.1
  have hc'0 := fwdMkCE_pred_sessOK (A := A) (qc := qc) hw64 hw192 (P := P1)
    (Qc := fun _ c' => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) c')
    (Qt := fun _ t => t ≤ natCap (j + 1)) (QT := fun _ T? => SatE (.opt PtT) (1, 768) T?)
    (Qlct := fun _ lct => lct.1 ≤ natCap (j + 1) ∧ lct.2.1.1.length ≤ W_cap)
    (noGrow_sessOK (.fst (.snd (.snd (.snd (.snd (.snd .v0)))))) rfl fun ρ' hp' _ c hc => by
      rw [hp'] at hc; have hs0 := hp₀.2.2.2.2 c hc; exact ⟨⟨hs0.1.1.trans hncLe, hs0.1.2⟩, hs0.2.1.trans hncLe, hs0.2.2⟩)
    hgT (noGrow_sessOK (.fst (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0))))))))) rfl fun _ _ _ => sat_optPt hPt _)
    (noGrow_sessOK (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0))))))))) rfl fun ρ' hp' _ => by
      rw [hp']; exact ⟨hp₀.2.2.1, hp₀.2.2.2.1.trans hp₀.2.1⟩)
    (fun _ _ _ _ _ ht hT ⟨hl1, hl2⟩ => ⟨⟨ht, hT⟩, hl1, ⟨sat_bytes32_of_len_le hl2, sat_u64 _⟩, sat_bv256 _⟩)
  have hz := fun {t : Ty sSig} (e : Expr aSessOps _ t) (hng : noGrowE e = true) =>
    noGrow_sessOK (W := Fig8DFG Pt ℓ) (I := fig8SmIfaceDF ℓ Pt) (A := A) (WD := WD16 hw0 qc) (P := P1)
      (Q := fun ρ' v => v = e.eval ρ') e hng (fun _ _ _ => rfl)
  exact fwdHookC_qpred (qep := qep) hw64 hw192 hPt hℓ idA idB capTag A qc hSuite hqFit hW100 hnc1 hCapDlIj hCapDf
    _ _ _ _ _ _ _ _ _ ((liftSessReE_pair_sessOK (hz (.fst .v0) rfl) (liftSessReE_pair_sessOK (hz (.fst (.snd .v0)) rfl)
      (liftSessReE_pair_sessOK (hz (.fst (.snd (.snd .v0))) rfl) (liftSessReE_pair_sessOK (hz (.fst (.snd (.snd (.snd .v0)))) rfl)
        (liftSessReE_pair_sessOK (hz (.some (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))) rfl)
          (liftSessReE_pair_sessOK (hz (.fst (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0)))))))) rfl)
            (liftSessReE_pair_sessOK (hz (.fst (.fst (.snd (.snd (.snd (.snd .v0)))))) rfl)
              (liftSessReE_pair_sessOK (hz (.fst (.snd (.snd (.snd (.snd (.snd .v0)))))) rfl) hc'0)))))))).conseq
      (fun _ h => h) (fun ρ' _ hp' ⟨hstEq, _, _, _, _, _, _, hhonEq, hcWire⟩ => by
        rw [hp'] at hstEq hhonEq; exact ⟨hstEq ▸ hp₀.1.2, fun c0 hc0 => hp₀.2.2.2.2 c0 (hhonEq.symm.trans hc0), hcWire⟩) le_rfl)
    rfl hρ₀

private theorem fwdEvictC_qpred {W_cap j N : ℕ}
    (hqFit : Fits w q) (hW100 : Fits w (100 * W_cap + 2 ^ 30)) (hnc1 : natCap (j + 1) < 2 ^ 62)
    (hCapDlIj : 9 * W_cap + 1400 ≤ N) (hCapDf : 18 * W_cap + 2800 ≤ N)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} {Binp : ℕ}
    (stE : Expr aSessOps Γ (dfStepT ℓ Pt)) (qBE : Expr aSessOps Γ .bool) (wE : Expr aSessOps Γ (B 32))
    (isDelE : Expr aSessOps Γ .bool) (pkE : Expr aSessOps Γ PK) (pq'E : Expr aSessOps Γ (B 32))
    (c'E : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (hinp : SOKw A (WD16 hw0 qc) P (lDFE hw0 (t := dfFwdEvictInT ℓ Pt)
      (.pair stE (.pair qBE (.pair wE (.pair isDelE (.pair pkE (.pair pq'E c'E)))))))
      (fun _ x => SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) (listCap q j, honestFig8CtShp ℓ (natCap j)) x.1.2 ∧
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) x.2.2.2.2.2.2) Binp)
    {ρ : Env Γ} (hp : P ρ) (hρ : EnvFitsW w sEnc ρ) :
    compQFit A (dfQP N) (lDFC hw0 (fwdEvictC C K idA idB Dh encPt encT decT lam qep q
      stE qBE wE isDelE pkE pq'E c'E)) ρ := by
  dsimp only [fwdEvictC]
  refine liftSessReC_bind_sessOK_qpred (fig8SmDFWireBij ℓ Pt) hinp hp hρ
    (liftSessReE_qpred (fig8SmDFWireBij ℓ Pt) A _ ρ) fun x ⟨hex, hc'⟩ hxFit => ?_
  refine liftSessReC_ite_qpred_uncond (fig8SmDFWireBij ℓ Pt) ?_
    (fwdAnswerC_qpred (qep := qep) A idA idB hnc1 hCapDlIj _ _ _ _ _ _ _ _ rfl (.cons x ρ) hc')
  exact liftSessReC_bind_uncond_qpred (fig8SmDFWireBij ℓ Pt)
    (fwdProbeC_qpred hw64 hw192 hPt hℓ capTag A qc hSuite hqFit hW100 hnc1 hCapDf
      (.fst (.snd .v0)) (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))) (.snd (.fst .v0))
      rfl rfl rfl ⟨hxFit, hρ⟩ hc' hex)
    (fun _ => liftSessReE_qpred (fig8SmDFWireBij ℓ Pt) A _ _)

private theorem fwdRecvNewC_someT_qpred {W_cap j N : ℕ}
    (hqFit : Fits w q) (hW100 : Fits w (100 * W_cap + 2 ^ 30)) (hnc1 : natCap (j + 1) < 2 ^ 62)
    (hncFit : Fits w (natCap (j + 1))) (hncLe : natCap j ≤ natCap (j + 1))
    (hCapDlIj : 9 * W_cap + 1400 ≤ N) (hCapDf : 18 * W_cap + 2800 ≤ N)
    (x0 : (dfRecvNewInT ℓ Pt).denote) (T : (PtT (ℓ := ℓ) (Pt := Pt)).denote)
    (hp₀ : SatE (dfStepT ℓ Pt) (dfStepShp ℓ q j) x0.1 ∧ RawSnapsWF x0.1.1.2.2.2 ∧
      x0.2.2.1.length ≤ W_cap ∧ x0.2.2.2.2.1.2.2.2.2.1 ≤ natCap (j + 1) ∧
      x0.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x0.2.2.1.length ∧
      (∀ c0, x0.2.2.2.2.2 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0))
    (hTFit : ValFitsW w sEnc (PtT (ℓ := ℓ) (Pt := Pt)) T)
    (hρ₀ : EnvFitsW w sEnc (.cons x0 .nil : Env [dfRecvNewInT ℓ Pt]))
    (bCond : Expr aSessOps (PtT (ℓ := ℓ) (Pt := Pt) :: [dfRecvNewInT ℓ Pt]) .bool) :
    let ΓT : List (Ty sSig) := PtT (ℓ := ℓ) (Pt := Pt) :: [dfRecvNewInT ℓ Pt]
    let ρT : Env ΓT := .cons T (.cons x0 .nil)
    let stAmbE : Expr aSessOps ΓT (dfStepT ℓ Pt) :=
      .pair (fwdScAmbE C K Dh encPt encT decT lam (.fst (.fst .v1)) (.fst (.snd .v1))) (.snd (.fst .v1))
    let epNextE : Expr aSessOps ΓT .nat :=
      .add (pGet (mEpoch (ssMir (scBase (.fst (.fst .v1))))) (.fst (.snd .v1))) (.nat 1)
    let lctE : Expr aSessOps ΓT (lctT (ℓ := ℓ) (Pt := Pt)) :=
      .snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v1))))))))
    let pkE : Expr aSessOps ΓT PK := .fst (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v1)))))))
    let pq'E : Expr aSessOps ΓT (B 32) := .fst (.fst (.snd (.snd (.snd (.snd .v1)))))
    let honE : Expr aSessOps ΓT (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) := .snd (.snd (.snd (.snd (.snd .v1))))
    compQFit A (dfQP N) (lDFC hw0
      (.ite bCond
        (fwdEvictC C K idA idB Dh encPt encT decT lam qep q stAmbE (.fst (.snd .v1))
          (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1)))) pkE pq'E
          (.pair (.pair epNextE (.some .v0)) lctE))
        (fwdHookC C K idA idB Dh encPt encT decT lam qep q stAmbE (.fst (.snd .v1))
          (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1)))) .none pkE pq'E honE
          (Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdMkCE
            C K Dh encPt encT decT lam honE epNextE (.some .v0) lctE)))) ρT := by
  intro ΓT ρT stAmbE epNextE lctE pkE pq'E honE
  let PT : Env ΓT → Prop := fun ρ' => ρ' = ρT
  have hstAmb := (liftSessReE_pair_sessOK
    (fwdScAmbE_sessOK (A := A) (qc := qc) hw64 q j hncFit (P := PT)
      (noGrow_sessOK (.fst (.fst .v1)) rfl fun ρ' hp' _ => by rw [hp']; exact ⟨hp₀.1.1, hp₀.2.1⟩)
      (noGrow_sessOK (.fst (.snd .v1)) rfl (fun _ _ _ => trivial)))
    (noGrow_sessOK (P := PT)
      (Q := fun _ ex => SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) (listCap q j, honestFig8CtShp ℓ (natCap j)) ex)
      (.snd (.fst .v1)) rfl fun ρ' hp' _ => by rw [hp']; exact hp₀.1.2)).conseq
    (Q' := fun _ (x : (dfStepT ℓ Pt).denote) =>
      SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) (listCap q j, honestFig8CtShp ℓ (natCap j)) x.2)
    (fun _ h => h) (fun _ _ _ ⟨_, h⟩ => h) le_rfl
  have hnextEp := addOne_poly_sessOK (W := Fig8DFG Pt ℓ) (I := fig8SmIfaceDF ℓ Pt) (j := j) (A := A) (qc := qc)
    hw64 hncFit (P := PT) (pGet (mEpoch (ssMir (scBase (.fst (.fst .v1))))) (.fst (.snd .v1))) rfl fun ρ' hp' => by
      rw [hp', pGet_eval]
      change (if (x0.2.1 : Bool) = true then x0.1.1.1.1.2.2.1.2 else x0.1.1.1.1.2.2.1.1) ≤ natCap j
      cases x0.2.1 <;> [exact hp₀.1.1.1.1.2.2.1.1; exact hp₀.1.1.1.1.2.2.1.2]
  have hlctOK : SOKw A (WD16 hw0 qc) PT (lDFE hw0 lctE)
      (fun _ lct => lct.1 ≤ natCap (j + 1) ∧ lct.2.1.1.length ≤ W_cap) 0 :=
    noGrow_sessOK (P := PT) lctE rfl fun ρ' hp' _ => by rw [hp']; exact ⟨hp₀.2.2.2.1, hp₀.2.2.2.2.1.trans hp₀.2.2.1⟩
  have hevC := mkWireCtPair_poly_sessOK (W_cap := W_cap) (j := j) hnextEp
    (noGrow_sessOK (.some .v0) rfl fun _ _ _ => sat_optPt hPt _) hlctOK
  have hmkC := fwdMkCE_pred_sessOK (A := A) (qc := qc) hw64 hw192 (P := PT)
    (Qc := fun _ c' => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) c')
    (Qt := fun _ t => t ≤ natCap (j + 1)) (QT := fun _ T? => SatE (.opt PtT) (1, 768) T?)
    (Qlct := fun _ lct => lct.1 ≤ natCap (j + 1) ∧ lct.2.1.1.length ≤ W_cap)
    (noGrow_sessOK honE rfl fun ρ' hp' _ c hc => by
      rw [hp'] at hc; have hs0 := hp₀.2.2.2.2.2 c hc; exact ⟨⟨hs0.1.1.trans hncLe, hs0.1.2⟩, hs0.2.1.trans hncLe, hs0.2.2⟩)
    hnextEp (noGrow_sessOK (.some .v0) rfl fun _ _ _ => sat_optPt hPt _) hlctOK
    (fun _ _ _ _ _ ht hT ⟨hl1, hl2⟩ => ⟨⟨ht, hT⟩, hl1, ⟨sat_bytes32_of_len_le hl2, sat_u64 _⟩, sat_bv256 _⟩)
  have hzT := fun {t : Ty sSig} (e : Expr aSessOps ΓT t) (hng : noGrowE e = true) =>
    noGrow_sessOK (W := Fig8DFG Pt ℓ) (I := fig8SmIfaceDF ℓ Pt) (A := A) (WD := WD16 hw0 qc) (P := PT)
      (Q := fun ρ' v => v = e.eval ρ') e hng (fun _ _ _ => rfl)
  exact liftSessReC_ite_qpred_uncond (fig8SmDFWireBij ℓ Pt)
    (fwdEvictC_qpred (qep := qep) hw64 hw192 hPt hℓ idA idB capTag A qc hSuite
      hqFit hW100 hnc1 hCapDlIj hCapDf _ _ _ _ _ _ _
      ((liftSessReE_pair_sessOK hstAmb (liftSessReE_pair_sessOK (hzT (.fst (.snd .v1)) rfl)
        (liftSessReE_pair_sessOK (hzT (.fst (.snd (.snd .v1))) rfl)
          (liftSessReE_pair_sessOK (hzT (.fst (.snd (.snd (.snd .v1)))) rfl)
            (liftSessReE_pair_sessOK (hzT pkE rfl) (liftSessReE_pair_sessOK (hzT pq'E rfl) hevC)))))).conseq
        (fun _ h => h) (fun _ _ _ ⟨hexS, _, _, _, _, _, hcS⟩ => ⟨hexS, hcS⟩) le_rfl)
      rfl ⟨hTFit, hρ₀⟩)
    (fwdHookC_qpred (qep := qep) hw64 hw192 hPt hℓ idA idB capTag A qc hSuite hqFit hW100 hnc1 hCapDlIj hCapDf
      _ _ _ _ _ _ _ _ _ ((liftSessReE_pair_sessOK hstAmb (liftSessReE_pair_sessOK (hzT (.fst (.snd .v1)) rfl)
        (liftSessReE_pair_sessOK (hzT (.fst (.snd (.snd .v1))) rfl)
          (liftSessReE_pair_sessOK (hzT (.fst (.snd (.snd (.snd .v1)))) rfl)
            (liftSessReE_pair_sessOK (hzT .none rfl) (liftSessReE_pair_sessOK (hzT pkE rfl)
              (liftSessReE_pair_sessOK (hzT pq'E rfl) (liftSessReE_pair_sessOK (hzT honE rfl) hmkC)))))))).conseq
        (fun _ h => h) (fun ρ' _ hp' ⟨hexS, _, _, _, _, _, _, hhonEq, hcS⟩ => by
          rw [hp'] at hhonEq; exact ⟨hexS, fun c0 hc0 => hp₀.2.2.2.2.2 c0 (hhonEq.symm.trans hc0), hcS⟩) le_rfl)
      rfl ⟨hTFit, hρ₀⟩)

private theorem fwdRecvNewC_qpred {W_cap j N : ℕ}
    (hqFit : Fits w q) (hW100 : Fits w (100 * W_cap + 2 ^ 30)) (hnc1 : natCap (j + 1) < 2 ^ 62)
    (hncFit : Fits w (natCap (j + 1))) (hCapDlIj : 9 * W_cap + 1400 ≤ N) (hCapDf : 18 * W_cap + 2800 ≤ N)
    {ρ₀ : Env [dfRecvNewInT ℓ Pt]}
    (hp₀ : let x := envHd ρ₀; SatE (dfStepT ℓ Pt) (dfStepShp ℓ q j) x.1 ∧ RawSnapsWF x.1.1.2.2.2 ∧
      x.2.2.1.length ≤ W_cap ∧ x.2.2.2.2.1.2.2.2.2.1 ≤ natCap (j + 1) ∧
      x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
      (∀ c0, x.2.2.2.2.2 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0))
    (hρ₀ : EnvFitsW w sEnc ρ₀) :
    compQFit A (dfQP N) (lDFC hw0 (fwdRecvNewC C K idA idB Dh encPt encT decT lam qep q)) ρ₀ := by
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  rcases ρ₀ with (_ | ⟨x0, _ | _⟩); dsimp only [envHd] at hp₀
  let ρ₀ : Env [dfRecvNewInT ℓ Pt] := .cons x0 .nil; dsimp only [fwdRecvNewC]
  refine liftSessReC_ite_qpred_uncond (fig8SmDFWireBij ℓ Pt) (liftSessReE_qpred (fig8SmDFWireBij ℓ Pt) A _ ρ₀)
    (liftSessReC_ite_qpred_uncond (fig8SmDFWireBij ℓ Pt) (liftSessReE_qpred (fig8SmDFWireBij ℓ Pt) A _ ρ₀)
      (liftSessReC_ite_qpred_uncond (fig8SmDFWireBij ℓ Pt) (liftSessReE_qpred (fig8SmDFWireBij ℓ Pt) A _ ρ₀)
        (liftSessReC_caseOpt_qFree_qpred (fig8SmDFWireBij ℓ Pt) rfl
          (fun _ => liftSessReE_qpred (fig8SmDFWireBij ℓ Pt) A _ ρ₀) fun T hTEq => ?_)))
  have hTFit : ValFitsW w sEnc (PtT (ℓ := ℓ) (Pt := Pt)) T := by
    have h := hρ₀.1.2.2.2.2.1.2.2.2.1; rw [show x0.2.2.2.2.1.2.2.2.1 = some T from hTEq] at h; exact h
  exact fwdRecvNewC_someT_qpred (qep := qep) hw64 hw192 hPt hℓ idA idB capTag A qc hSuite
    hqFit hW100 hnc1 hncFit hncLe hCapDlIj hCapDf x0 T hp₀ hTFit hρ₀ _

omit [Inhabited Pt] hPt idA idB capTag hSuite in
private theorem mkFwdHonestWire_sessOK {W_cap j : ℕ} (hqFit : Fits w q)
    (hW100 : Fits w (100 * W_cap + 2 ^ 30)) {Δ : List (Ty sSig)} {P' : Env Δ → Prop}
    (inp0 : (dfRecvInT ℓ Pt).denote) (hBase : SatE (simBaseT ℓ Pt) (dfStepShp ℓ q j).1.1 inp0.1.1.1)
    (hHon : HonestSerLeBase (ℓ := ℓ) (Pt := Pt) inp0.1.1.1) (hW : inp0.2.2.1.length ≤ W_cap)
    (xE : Expr aSessOps Δ (dfRecvInT ℓ Pt)) (hngX : noGrowE xE = true)
    (hqfHon : qFree (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
      (fwdHonestCE C K Dh encPt encT decT lam q
        (scBase (.fst (.fst xE))) (.fst (.snd xE)) (.fst (.snd (.snd xE)))) = true)
    (hxEq : ∀ ρ', P' ρ' → xE.eval ρ' = inp0) :
    SOKw A (WD16 hw0 qc) P' (lDFE hw0 (fwdHonestCE C K Dh encPt encT decT lam q
      (scBase (.fst (.fst xE))) (.fst (.snd xE)) (.fst (.snd (.snd xE)))))
      (fun _ opt => ∀ c0, opt = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0)
      (q * (150 * ℓ + 2 ^ 27) + 2 ^ 20) :=
  (sessOK_qFree_with_eq (W := Fig8DFG Pt ℓ) hqfHon (fwdHonestCE_df_sessOK (A := A) (qc := qc) hw64 hw192 hℓ q q j
    W_cap hqFit hW100 (P := P')
    (noGrow_sessOK (scBase (.fst (.fst xE))) (by dsimp only [scBase, noGrowE]; simp [hngX]) fun ρ' hp' _ => by
      dsimp only [scBase, Expr.eval]; rw [hxEq ρ' hp']; exact hBase)
    (noGrow_sessOK (.fst (.snd xE)) (by dsimp only [noGrowE]; simp [hngX]) fun _ _ _ => trivial)
    (noGrow_sessOK (.fst (.snd (.snd xE))) (by dsimp only [noGrowE]; simp [hngX]) fun ρ' hp' _ => by
      dsimp only [Expr.eval]; rw [hxEq ρ' hp']; exact hW))).conseq (fun _ h => h)
    (fun ρ' _ hp' ⟨hhonPost, hhonEq⟩ c0 hc0 =>
      wireFig8CtShp_replace_ser (L := L_honest ℓ) (hhonPost c0 hc0) (by
        have h1 := fwdHonestCE_ser_le (hhonEq.symm.trans hc0)
          (by dsimp only [scBase, Expr.eval]; rw [hxEq ρ' hp']; exact hHon)
        dsimp only [Expr.eval] at h1; rw [hxEq ρ' hp'] at h1; exact h1.trans hW)) (by omega)

private theorem dfRecvHookC_afterParse_qpred {W_cap j N : ℕ}
    (hqFit : Fits w q) (hW100 : Fits w (100 * W_cap + 2 ^ 30))
    (hnc1 : natCap (j + 1) < 2 ^ 62) (hncFit : Fits w (natCap (j + 1)))
    (hCapDlIj : 9 * W_cap + 1400 ≤ N) (hCapDf : 18 * W_cap + 2800 ≤ N)
    (inp0 : (dfRecvInT ℓ Pt).denote) (parseOpt : (Ty.opt (parseOutT ℓ Pt)).denote)
    (parsed : (parseOutT ℓ Pt).denote)
    (hp₀ : SatE (dfStepT ℓ Pt) (dfStepShp ℓ q j) inp0.1 ∧ RawSnapsWF inp0.1.1.2.2.2 ∧
      HonestSerLeBase (ℓ := ℓ) (Pt := Pt) inp0.1.1.1 ∧ inp0.2.2.1.length ≤ W_cap)
    (hpnLe : parsed.2.2.2.2.1 ≤ natCap (j + 1)) (hlctLen : parsed.2.2.2.2.2.1.1.length ≤ inp0.2.2.1.length)
    (hρ₂ : EnvFitsW w sEnc (.cons parsed (.cons parseOpt (.cons inp0 .nil)) :
      Env [parseOutT ℓ Pt, .opt (parseOutT ℓ Pt), dfRecvInT ℓ Pt])) :
    compQFit A (dfQP N) (lDFC hw0
      (Comp.caseOpt (I := fig8SmIfaceDF ℓ Pt)
        (findChainIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam)
          (pGet (ssChains (scBase (.fst (.fst .v2)))) (.fst (.snd .v2))) (.fst (.snd (.snd .v0))))
        (.bind (.ret (.pair (.fst .v2) (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2)))
          (.pair (.snd (.snd (.snd .v2))) (.pair .v0
            (fwdHonestCE C K Dh encPt encT decT lam q
              (scBase (.fst (.fst .v2))) (.fst (.snd .v2)) (.fst (.snd (.snd .v2))))))))))
          (renComp singletonWk (fwdRecvNewC C K idA idB Dh encPt encT decT lam qep q)))
        (.bind (.ret (.pair (.fst .v3) (.pair (.fst (.snd .v3)) (.pair (.fst (.snd (.snd .v3)))
          (.pair (.snd (.snd (.snd .v3))) (.pair .v1 (.pair
            (fwdHonestCE C K Dh encPt encT decT lam q
              (scBase (.fst (.fst .v3))) (.fst (.snd .v3)) (.fst (.snd (.snd .v3)))) .v0)))))))
          (renComp singletonWk (fwdRecvSameC C K idA idB Dh encPt encT decT lam qep q)))))
      (.cons parsed (.cons parseOpt (.cons inp0 .nil)) :
        Env [parseOutT ℓ Pt, .opt (parseOutT ℓ Pt), dfRecvInT ℓ Pt]) := by
  let Γ₂ : List (Ty sSig) := [parseOutT ℓ Pt, .opt (parseOutT ℓ Pt), dfRecvInT ℓ Pt]
  let ρ₂ : Env Γ₂ := .cons parsed (.cons parseOpt (.cons inp0 .nil))
  have hzNew := fun {t : Ty sSig} (e : Expr aSessOps Γ₂ t) (hng : noGrowE e = true) =>
    noGrow_sessOK (W := Fig8DFG Pt ℓ) (I := fig8SmIfaceDF ℓ Pt) (A := A) (WD := WD16 hw0 qc)
      (P := fun ρn => ρn = ρ₂) (Q := fun ρn v => v = e.eval ρn) e hng (fun _ _ _ => rfl)
  let Psame : Env (.nat :: Γ₂) → Prop := fun ρs => envTl ρs = ρ₂
  have hzSame := fun {t : Ty sSig} (e : Expr aSessOps (.nat :: Γ₂) t) (hng : noGrowE e = true) =>
    noGrow_sessOK (W := Fig8DFG Pt ℓ) (I := fig8SmIfaceDF ℓ Pt) (A := A) (WD := WD16 hw0 qc)
      (P := Psame) (Q := fun ρs v => v = e.eval ρs) e hng (fun _ _ _ => rfl)
  have hnewArg := (liftSessReE_pair_sessOK (hzNew (.fst .v2) rfl) (liftSessReE_pair_sessOK (hzNew (.fst (.snd .v2)) rfl)
    (liftSessReE_pair_sessOK (hzNew (.fst (.snd (.snd .v2))) rfl)
      (liftSessReE_pair_sessOK (hzNew (.snd (.snd (.snd .v2))) rfl)
        (liftSessReE_pair_sessOK (hzNew .v0 rfl)
          (mkFwdHonestWire_sessOK hw64 hw192 hℓ A qc hqFit hW100 inp0 hp₀.1.1.1 hp₀.2.2.1 hp₀.2.2.2
            .v2 rfl rfl fun ρn hpn => by rw [hpn]; rfl)))))).conseq
    (Q' := fun _ (x : (dfRecvNewInT ℓ Pt).denote) =>
      SatE (dfStepT ℓ Pt) (dfStepShp ℓ q j) x.1 ∧ RawSnapsWF x.1.1.2.2.2 ∧
      x.2.2.1.length ≤ W_cap ∧ x.2.2.2.2.1.2.2.2.2.1 ≤ natCap (j + 1) ∧
      x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
      (∀ c0, x.2.2.2.2.2 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0))
    (fun _ h => h) (fun ρn _ hpn ⟨hstEq, _, hwEq', _, hparEq, hhonSat⟩ => by
      rw [hpn] at hstEq hwEq' hparEq; rw [hstEq, hwEq', hparEq]
      exact ⟨hp₀.1, hp₀.2.1, hp₀.2.2.2, hpnLe, hlctLen, hhonSat⟩) le_rfl
  have hsameArg := (liftSessReE_pair_sessOK (hzSame (.fst .v3) rfl) (liftSessReE_pair_sessOK (hzSame (.fst (.snd .v3)) rfl)
    (liftSessReE_pair_sessOK (hzSame (.fst (.snd (.snd .v3))) rfl)
      (liftSessReE_pair_sessOK (hzSame (.snd (.snd (.snd .v3))) rfl)
        (liftSessReE_pair_sessOK (hzSame .v1 rfl) (liftSessReE_pair_sessOK
          (mkFwdHonestWire_sessOK hw64 hw192 hℓ A qc hqFit hW100 inp0 hp₀.1.1.1 hp₀.2.2.1 hp₀.2.2.2
            .v3 rfl rfl fun ρs hps => by rcases ρs with (_ | ⟨_, tl⟩); rw [show tl = ρ₂ from hps]; rfl)
          (hzSame .v0 rfl))))))).conseq
    (Q' := fun _ (x : (dfRecvSameInT ℓ Pt).denote) =>
      SatE (dfStepT ℓ Pt) (dfStepShp ℓ q j) x.1 ∧ x.2.2.1.length ≤ W_cap ∧
      x.2.2.2.2.1.2.2.2.2.1 ≤ natCap (j + 1) ∧ x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
      (∀ c0, x.2.2.2.2.2.1 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0))
    (fun _ h => h) (fun ρs _ hps ⟨hstEq, _, hwEq', _, hparEq, hhonSat, _⟩ => by
      rcases ρs with (_ | ⟨_, tl⟩); have htl : tl = ρ₂ := hps; subst htl; rw [hstEq, hwEq', hparEq]
      exact ⟨hp₀.1, hp₀.2.2.2, hpnLe, hlctLen, hhonSat⟩) le_rfl
  refine liftSessReC_caseOpt_qFree_qpred (fig8SmDFWireBij ℓ Pt)
    (by apply qFree_findChainIdxE <;> rfl) (ρ := ρ₂) ?_ ?_
  · intro _
    exact singletonWk_renComp_df_qpred hnewArg
      (fun _ hpn hρn => fwdRecvNewC_qpred (qep := qep) hw64 hw192 hPt hℓ idA idB capTag A qc hSuite
        hqFit hW100 hnc1 hncFit hCapDlIj hCapDf hpn hρn) rfl hρ₂
  · intro ci hci
    exact singletonWk_renComp_df_qpred hsameArg
      (fun _ hps hρs => fwdRecvSameC_qpred (qep := qep) hw64 hw192 hPt hℓ idA idB capTag A qc hSuite
        hqFit hW100 hnc1 hCapDlIj hCapDf hps hρs) rfl
      ⟨fits64 hw64 (lt_trans (findChainIdxE_eval_lt_five hci) (by norm_num)), hρ₂⟩

private theorem dfRecvHookC_qpred {W_cap j N : ℕ}
    (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0 A qc)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q) (hWio : Fits w (400 * W_cap + 2 ^ 31))
    (hCapDlIj : 9 * W_cap + 1400 ≤ N) (hCapDf : 18 * W_cap + 2800 ≤ N) {ρ₀ : Env [dfRecvInT ℓ Pt]}
    (hp₀ : SatE (dfStepT ℓ Pt) (dfStepShp ℓ q j) (envHd ρ₀).1 ∧ RawSnapsWF (envHd ρ₀).1.1.2.2.2 ∧
      HonestSerLeBase (ℓ := ℓ) (Pt := Pt) (envHd ρ₀).1.1.1 ∧ (envHd ρ₀).2.2.1.length ≤ W_cap)
    (hρ₀ : EnvFitsW w sEnc ρ₀) :
    compQFit A (dfQP N) (lDFC hw0 (dfRecvHookC C K idA idB Dh encPt encT decT lam qep q)) ρ₀ := by
  have hqFit : Fits w q := fits64 hw64 (by clear * - hq32; omega)
  have hnc1 : natCap (j + 1) < 2 ^ 62 := by dsimp only [natCap]; linarith
  have hncFit : Fits w (natCap (j + 1)) := fits64 hw64 (lt_trans hnc1 (by norm_num))
  have hW100 : Fits w (100 * W_cap + 2 ^ 30) := fits_mono (by omega) hWio
  rcases ρ₀ with (_ | ⟨inp0, _ | _⟩); dsimp only [envHd] at hp₀
  dsimp only [dfRecvHookC, fwdRecvDispatchC]
  exact parseRecvGate_qpred (fig8SmDFWireBij ℓ Pt) (W_cap := W_cap) (j := j) hw64 hw192 hPt hℓ
    idA idB A qc hCrypto hWio _ _ _ (.fst (.snd .v0)) (pGet (ssPq (scBase (.fst (.fst .v0)))) (.fst (.snd .v0)))
    (.fst (.snd (.snd .v0))) rfl rfl rfl _ inp0 hρ₀
    (by
      change SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
        (if (inp0.2.1 : Bool) = true then inp0.1.1.1.2.1.2 else inp0.1.1.1.2.1.1)
      cases inp0.2.1 <;> [exact hp₀.1.1.1.2.1.1; exact hp₀.1.1.1.2.1.2]) hp₀.2.2.2
    fun parseOpt parsed _ hparseFit hparsedFit hpnLe hlctLen =>
      dfRecvHookC_afterParse_qpred (qep := qep) hw64 hw192 hPt hℓ idA idB capTag A qc hSuite
        hqFit hW100 hnc1 hncFit hCapDlIj hCapDf inp0 parseOpt parsed hp₀ hpnLe hlctLen
        ⟨hparsedFit, hparseFit, hρ₀⟩

end DFPriv

end DFRecvWalk

/-! ## §4. Assembled `#51` & `#52` Per-Step `compQFit` Theorems -/

private theorem dfStepHaltedC_corr_qfit {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
    let A := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
    let Qd := sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (sessQueryMaxF8 ℓ n)
    let sc := simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q
    ∀ (ρ₂ : Env [.bool, .sum (dfRecvArgTH ℓ Pt) .bool, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]),
      compQFit (I := J) A Qd
        (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
          (.bind (sc.corrC (.fst (.var (.succ (.succ .zero)))) (.var .zero))
            (.ret (.pair (.fst (.var .zero))
              (.pair (.snd (.var .zero)) (.snd (.var (.succ (.succ (.succ .zero)))))))))) ρ₂ := by
  intro hw0 J A Qd sc ρ₂
  refine qfit_of_qpred (fig8SmDFWireBij ℓ Pt)
    (liftSessReC_qpred_of_queriesIn (fig8SmDFWireBij ℓ Pt)
      (fun q0 => (BitCodec.encode q0).length ≤ sessQueryMaxF8 ℓ n) A (fun g => g = SMTagDF.cr)
      ?_ _ (by
        dsimp only [sc, simDeliverForgeSendCorrSpec,
          Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost.dfCorrStepC,
          QueriesIn]
        exact ⟨⟨trivial, trivial, rfl, trivial, trivial⟩, trivial⟩) ρ₂)
  rintro g rfl x
  have hl := fig8DFToQ_encode_len_le (ℓ := ℓ) (Pt := Pt) SMTagDF.cr () x trivial
  have htb : tyDomBits ((fig8SmIfaceDF ℓ Pt).dom SMTagDF.cr) () = 1 := rfl
  rw [htb] at hl
  exact le_trans hl (by dsimp only [sessQueryMaxF8]; omega)

private theorem classifySmQEH_recv_wire_bounds {ℓ n : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {inp : (SessG ℓ).Domain} (hQ : Q_sess ℓ n inp)
    {ρ : Env [dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]}
    (hqEq : envHd (envTl ρ) = (e2eSessionCodec ℓ Pt).qenc inp) {rarg : (dfRecvArgTH ℓ Pt).denote}
    (hcls : (classifySmQEH (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (.var (.succ .zero))).eval ρ = .inr (.inl rarg)) :
    rarg.2.1.length ≤ L_inj ℓ n ∧ 9 * rarg.2.1.length + 1 ≤ n := by
  rcases ρ with (_ | ⟨st, _ | ⟨qv, _⟩⟩); dsimp only [envHd, envTl, e2eSessionCodec] at hqEq; subst hqEq
  dsimp only [Q_sess] at hQ
  rcases inp with ((((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) <;> try cases hcls
  · have henc : (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ n := hQ
    simp only [List.length_cons, List.length_append] at henc; exact bytes_len_bounds_of_enc_le (c := c) (by omega)
  · have henc : (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ n := hQ
    simp only [List.length_cons, List.length_append] at henc; exact bytes_len_bounds_of_enc_le (c := c) (by omega)

/-- **#52: per-step `compQFit` for the DF handle `dfStepHaltedC`.** -/
theorem dfStepHaltedC_compQFit {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (hLawfulPt : LawfulBitCodec Pt) (hPtF : ∃ kPt ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (hnMin : sessionWireMin ≤ n) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hk : k < q) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hqep : Fits w (qep + 1))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp)
    (s : (dfHaltedT ℓ Pt).denote) (hReach : DFReach ℓ q (k + 1) s) (hHon : HonestSerLeDF s) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
    compQFit (I := J) (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (sessQueryMaxF8 ℓ n))
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q))
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil)) := by
  have _ := hLawfulPt; have _ := hnMin; intro hw0 J
  have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
  have hkq : k + 1 ≤ q := Nat.succ_le_of_lt hk; have hPt := hPt_of_hPtF hPtF
  let ρ : Env [dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] := .cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil)
  have hρ : EnvFitsW w (aEnc ℓ Pt) ρ :=
    ⟨dfReach_valFitsW hw64 hℓ hq32 hkq hReach, valFitsW_smQenc hw64 hℓ hW inp hQ, trivial⟩
  have hclsFit : ValFitsW w (aEnc ℓ Pt) (dfClassTH ℓ Pt)
      ((classifySmQEH (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (.var (.succ .zero))).eval ρ) :=
    exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ (exprFitsW_of_noGrowE w (aEnc ℓ Pt) _ rfl ρ)
  dsimp only [dfStepHaltedC]
  rw [liftSessReC_caseSum_qFree C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 _ _ _ rfl]
  dsimp only [compQFit]
  cases hcls : (classifySmQEH (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (.var (.succ .zero))).eval ρ with
  | inl sarg =>
      rw [hcls] at hclsFit
      exact dfStepHaltedC_send_qfit (k := k + 1) hWin hPt hℓ hq32 (Nat.succ_pos k) hkq hW hqep
        C K idA idB Dh encPt encT decT lam (P := fun ρ' => ρ' = .cons sarg ρ)
        (fun ρ' hp' => by subst hp'; exact hReach) (.cons sarg ρ) rfl ⟨hclsFit, hρ⟩
  | inr rhs =>
      rw [hcls] at hclsFit
      rw [liftSessReC_caseSum_qFree C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 (.var .zero) _ _ rfl]
      dsimp only [compQFit]
      cases hrhs : (rhs : (dfRecvArgTH ℓ Pt).denote ⊕ Bool) with
      | inl rarg =>
          rw [hrhs] at hcls hclsFit
          obtain ⟨hlenInj, h9len⟩ := classifySmQEH_recv_wire_bounds hQ rfl hcls
          let ρ₂ : Env [dfRecvArgTH ℓ Pt, .sum (dfRecvArgTH ℓ Pt) .bool, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] :=
            .cons rarg (.cons (Sum.inl rarg) ρ)
          let W_cap := rarg.2.1.length; let j := q - (k + 1)
          have hWioInj : Fits w (400 * L_inj ℓ n + 2 ^ 31) := fits_of_le_outerSessXS (qep := qep)
            hw64 hℓ hW (by dsimp only [L_inj, L_honest, outerSessXS]; have := Nat.div_le_self n 9; linarith)
          let qc := dfSessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
            (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
          let A : AnsPred J := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
          have hjOpt := findRevHonestIdxE_df_sessOK hw64 hw192 hℓ q q j (L_inj ℓ n) (fits64 hw64 (by clear * - hq32; omega))
            (fits_mono (by omega) hWioInj) (A := A) (qc := qc) (P := fun ρ' => ρ' = ρ₂)
            (honestE := ssHonest (scBase (.fst (.fst (.var (.succ (.succ .zero)))))))
            (qBE := .fst (.var .zero)) (wE := .fst (.snd (.var .zero))) rfl rfl rfl
            fun ρ' hp' => by subst hp'; exact ⟨hReach.1.1.1.1.2.2.2.2.1, hlenInj⟩
          change SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) _
            (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 (.ret _)) _ _ at hjOpt
          refine qfit_of_qpred (fig8SmDFWireBij ℓ Pt)
            (liftSessReC_bind_sessOK_qpred (fig8SmDFWireBij ℓ Pt) hjOpt rfl ⟨hclsFit, hclsFit, hρ⟩
              (liftSessReE_qpred (fig8SmDFWireBij ℓ Pt) A _ ρ₂) fun jOpt _ hjOptFit =>
              liftSessReC_bind_uncond_qpred (fig8SmDFWireBij ℓ Pt)
                (wkTop1CompH_qpred (fig8SmDFWireBij ℓ Pt)
                  (noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc) (P := fun ρ' => ρ' = .cons jOpt ρ₂)
                    (Q := fun _ (x : (dfRecvInT ℓ Pt).denote) =>
                      Sat (aEnc ℓ Pt) (dfStepT ℓ Pt) (dfStepShp ℓ q j) x.1 ∧ RawSnapsWF x.1.1.2.2.2 ∧
                      HonestSerLeBase (ℓ := ℓ) (Pt := Pt) x.1.1.1 ∧ x.2.2.1.length ≤ W_cap)
                    (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.var (.succ .zero))) rfl
                    fun ρ' hp' _ => by rw [hp']; exact ⟨hReach.1.1, hReach.2, hHon, le_rfl⟩)
                  (fun _ hph hρh => dfRecvHookC_qpred (qep := qep) hw64 hw192 hPt hℓ idA idB (fig8DFAnsCap ℓ q n)
                    A qc (dfQuerySuite_opCap C K Dh encPt encT decT lam hw0 hw192 (fig8DFAnsCap ℓ q n))
                    (dfCryptoQuerySuite_opCap C K Dh encPt encT decT lam hw0 (fig8DFAnsCap ℓ q n))
                    hq32 (by clear * - hk; omega)
                    (fits_mono (Nat.add_le_add_right (Nat.mul_le_mul_left 400 hlenInj) _) hWioInj)
                    (by dsimp only [sessQueryMaxF8]; omega) (by dsimp only [sessQueryMaxF8]; omega) hph hρh)
                  rfl ⟨hjOptFit, hclsFit, hclsFit, hρ⟩)
                (fun _ => liftSessReE_qpred (fig8SmDFWireBij ℓ Pt) A _ _))
      | inr b =>
          exact dfStepHaltedC_corr_qfit (qep := qep) (q := q) (n := n) hWin C K idA idB Dh encPt
            encT decT lam (.cons b (.cons (Sum.inr b) ρ))

/-- **#51: per-step `compQFit` for the F8 halted raw step `simFig8HaltedRawStepC`.** -/
theorem simFig8HaltedRawStepC_compQFit {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPtF : ∃ kPt ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (hnMin : sessionWireMin ≤ n) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hk : k < q) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hqep : Fits w (qep + 1))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp)
    (s : (simHaltedT ℓ Pt).denote) (hReach : F8Reach ℓ q (k + 1) s) (hHon : HonestSerLeF8 s) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)
    compQFit (I := J) (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (sessQueryMaxF8 ℓ n))
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q))
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil)) := by
  have _ := hLawfulPt; have _ := hnMin; intro hw0 J
  have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
  have hkq : k + 1 ≤ q := Nat.succ_le_of_lt hk; have hPt := hPt_of_hPtF hPtF
  have hfit : EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil) :
        Env [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]) :=
    ⟨f8Reach_valFitsW hw64 hℓ hq32 hkq hReach, valFitsW_smQenc hw64 hℓ hW inp hQ, trivial⟩
  have hqpredToDom : ∀ (g : J.Tag) (x : (J.dom g).denote),
      sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (fig8SmWireBij ℓ Pt) (Computational.Proofs.WordRAM.Session.BankedSessionSpecs.sessFig8QPred ℓ n) g x →
      sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (fig8SmWireBij ℓ Pt) (sessQueryMaxF8 ℓ n) g x := by
    rintro (_ | _ | g0) x h
    · trivial
    · trivial
    · dsimp only [sessChalQPred, sessChalQDom, Computational.Proofs.WordRAM.Session.BankedSessionSpecs.sessFig8QPred,
        Computational.Proofs.WordRAM.Session.BankedSessionSpecs.fig8QueryFit] at h ⊢
      have hf := h.1
      rcases hq0 : (fig8SmWireBij ℓ Pt).toQ g0 x with (((_ | _) | _) | _) | _ <;> rw [hq0] at hf
      · exact hf.trans (by dsimp only [sessSendMaxF8, sessQueryMaxF8]; omega)
      · exact hf.trans (by dsimp only [sessSendMaxF8, sessQueryMaxF8]; omega)
      · exact hf
      · exact hf
      · exact hf
  dsimp only [simFig8HaltedRawStepC, simHaltedStepDispatchC]
  rw [liftSessReC_caseOpt_qFree C K Dh encPt encT decT lam _ hw0 _ _ _ rfl,
    liftSessReC_ite_qFree C K Dh encPt encT decT lam _ hw0 _ _ _ rfl]
  dsimp only [compQFit]
  split
  · split
    · exact compQFit_mono hqpredToDom _ _ (simFig8HaltedStepSendC_qpred (qep := qep) (qep_eff := qep) (k := k + 1)
        hWin hPt hℓ hq32 (Nat.succ_pos k) hkq hW hqep C K idA idB Dh encPt encT decT lam inp hQ
        (P := fun ρ => ρ = .cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil))
        (by rintro ρ rfl; exact ⟨hReach, rfl⟩) _ rfl hfit)
    · refine compQFit_mono (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) hqpredToDom _ _ ?_
      refine simFig8StepCorrC_qpred (q := q) hw0 C K Dh encPt encT decT lam _ ?_ _ _
      exact ⟨⟨trivial, trivial, (queriesIn_renameM _ _).mpr (by
        simp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr.simFig8StepCorrC,
          Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr.simFig8StepCorrBody,
          QueriesIn, and_true])⟩, trivial⟩
  · rename_i x hx
    obtain ⟨hLinj, h9n⟩ := extract_some_len inp hQ s x hx
    let ρ₁ : Env (.prod .bool (.prod (B 32) .bool) :: [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]) :=
      .cons x (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil))
    have hρ₁ : EnvFitsW w (aEnc ℓ Pt) ρ₁ :=
      ⟨⟨trivial, valFitsW_bytes_of_le (M := L_inj ℓ n) (fits_mono (by omega) (fits_wire_of_ramWidthOK hℓ hW).1) hLinj, trivial⟩, hfit⟩
    let W_cap := x.2.1.length; let j := q - (k + 1)
    have hWioInj : Fits w (400 * L_inj ℓ n + 2 ^ 31) := fits_of_le_outerSessXS (qep := qep) hw64 hℓ hW
      (by dsimp only [L_inj, L_honest, outerSessXS]; have := Nat.div_le_self n 9; linarith)
    let qc := f8SessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
    let A : AnsPred J := fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
    have hjOpt : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) (fun ρ' => ρ' = ρ₁)
        (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
          (.ite (.snd (.snd .v0)) (findRevHonestIdxE q (ssHonest (scBase (.fst .v1))) (.fst .v0) (.fst (.snd .v0))) .none))
        (fun _ _ => True) (q * (150 * ℓ + 2 ^ 27) + 2 ^ 20) :=
      (liftSessReE_ite_sessOK (Q := fun _ _ => True) (noGrow_sessOK (.snd (.snd .v0)) rfl fun _ _ _ => trivial)
        (findRevHonestIdxE_sessOK (A := A) (qc := qc) hw64 hw192 hℓ q q j (L_inj ℓ n) (fits64 hw64 (by clear * - hq32; omega))
          (fits_mono (by omega) hWioInj) (P := fun ρ' => ρ' = ρ₁)
          (honestE := ssHonest (scBase (.fst .v1))) (qBE := .fst .v0) (wE := .fst (.snd .v0))
          rfl rfl rfl fun ρ' hp' => by subst hp'; exact ⟨hReach.1.1.1.2.2.2.2.1, hLinj⟩)
        ((noGrow_sessOK .none rfl fun _ _ _ => trivial) <~ (Nat.zero_le _))) <~ (Nat.zero_add _).le
    refine qfit_of_qpred (fig8SmWireBij ℓ Pt)
      (liftSessReC_bind_sessOK_qpred (fig8SmWireBij ℓ Pt) hjOpt rfl hρ₁
        (liftSessReE_qpred (fig8SmWireBij ℓ Pt) A _ ρ₁) fun jOpt _ hjOptFit =>
        liftSessReC_bind_uncond_qpred (fig8SmWireBij ℓ Pt)
          (callSub1C_qpred (fig8SmWireBij ℓ Pt)
            (noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc) (P := fun ρ' => ρ' = .cons jOpt ρ₁)
              (Q := fun _ (y : (recvHookInpT ℓ Pt).denote) =>
                Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) y.1 ∧ RawSnapsWF y.1.2.2.2 ∧
                HonestSerLeBase (ℓ := ℓ) (Pt := Pt) y.1.1 ∧ y.2.2.1.length ≤ W_cap)
              (.pair (.fst .v2) .v1) rfl fun ρ' hp' _ => by rw [hp']; exact ⟨hReach.1.1, hReach.2, hHon, le_rfl⟩)
            (fun _ hph hρh => recvHookOfBranchesC_qpred hw64 hw192 hPt hℓ idA idB A qc
              (f8CryptoQuerySuite_opCap C K Dh encPt encT decT lam hw0 (fig8AnsCap ℓ q n))
              hq32 (by omega) (fits_mono (Nat.add_le_add_right (Nat.mul_le_mul_left 400 hLinj) _) hWioInj)
              (by dsimp only [sessQueryMaxF8]; omega) hph hρh) rfl ⟨hjOptFit, hρ₁⟩)
          (fun _ => liftSessReE_qpred (fig8SmWireBij ℓ Pt) A _ _))

end Computational.Proofs.WordRAM.Session.OuterDFSimQFitAssemble
