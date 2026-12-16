/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFS -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperChallSim -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Fig8Atomic -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthBridge -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.TopAssembly -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedFS3 -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthMultiRealBase -- proof-setup: allow-public-import
import Computational.Proofs.E2E.SessionAuthPubToAD
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt
import Computational.Proofs.E2E.SessionAuthMultiRealCore
import Computational.Proofs.E2E.SessionAuthMultiRealPaperAux
import Computational.Proofs.E2E.SessionAuthMultiRealShiftedAux

/-!
# Real Multi-Session Hop-3 Coupling (`localAuthDFShiftedDir2Paper ≤ multiSessRealWinProb`)

Couples the post-PRNG local game `localAuthDFShiftedDir2Paper` (`B1`) to the two-mode
(`la = false` + `la = true`) real multi-session `FSMultiSpec` experiment
`multiSessRealWinProb`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.E2E.SessionAuthMultiReal

public section

open scoped ENNReal MeasureTheory
open OracleSpec OracleComp
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.SM (Config GameState Pos Record RecvResult healedBy
  lastLeakGuessAdmissible)
open _root_.CryptoGames.SM.Engine (Ctx Policy EM HM EState Hooks TComp VP abortE authOut challE
  coinsE commitE deliverE deliverForgeEGen injectEGen liftH run_liftH_bind transmitE
  vRecv vRecvStep1 vRecv_eq_bind vSend)
open _root_.CryptoGames.SM.Construction (FSMultiBook FSMultiState Header Mode PartyState
  hooksFSMulti initFSMultiRaw liftFSMulti mkParties realParty regSessMulti regSessOptMulti
  rootFSMulti sampleT FSMultiSpec)
open _root_.CryptoGames.SM.Construction.AuthL11 (EStateL LHSDead LState SMCompDF SMSpecDF
  accept_update_self corrDoom_true_of_ge eraseSt eraseSt_accept eraseSt_inTransit
  eraseSt_leakDoom eraseSt_record hooksLocalFixed initLocalFixed lImpl
  party_eq_receiverOf_of_sendsIn_false regSessOf rootLFixed simulateQ_lImpl_run_lift_sampleT
  vRecvTail)
open _root_.CryptoGames.SM.Construction.DeliverForge (AdversaryDF MakesAtMostQueriesDF
  afterCorrShifted corrEShiftedPaper deliverForgeEB1 deliverForgeTailB1
  deliverForgeTailB1_eq_injectTailB1 evalDist_runLocAtFixedDFShiftedDir2Paper_eq_zero_of_dead
  implEDFShiftedB1 implEDFShiftedPaperGen inTransit_mem_trans injectEB1 injectTailB1
  localAuthAtDFShiftedDir2Paper_le_localAuthAtFixedDFShiftedDir2Paper
  localAuthAtFixedDFShiftedDir2Paper localAuthDFShiftedDir2Paper moAuth
  runLocAtFixedDFShiftedDir2Paper runLocAtFixedDFShiftedDir2Paper_pure
  runLocAtFixedDFShiftedDir2Paper_query_bind stepLFixedDFShiftedDir2Paper trivB1)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32
  LibsignalMsgPublicPart dummyKey lFS lPubOf)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (signalRoundTripShort_proto)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 (SendMsgsOkDF badSendMsgDF)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB atomicShortPubB_imp_shortB)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (sessOffRange)
open Computational.Proofs.E2E.SessionAuthBridge (multiSessPubToAD)
open Computational.Proofs.E2E.SessionAuthPubToAD (multiSessPubToAD_offRange)
open Computational.Proofs.SessionCostedFig8.TopAssembly (multiSessRealWinProb)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow (LeAdd LeOne
  leAdd_of_le_main leAdd_of_la_one leAdd_bind leOne_bind lFS_receive_eq sampleVec
  simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl pubFsMultiImpl_inl_run)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt (ActiveSessInv SessHSt
  activeSessInv_init activeSessInv_to_phase2 activeSessInv_corruptSender
  activeSessInv_transmit activeSessInv_deliver activeSessInv_inject_phase2
  activeSessInv_inject_phase1)
open Computational.Proofs.E2E.SessionAuthMultiRealCore (LePhase lePhase_of_leOne
  lePhase_of_lhs_zero lePhase_bind liftH_run_eq pubFsImplOpt sim_sampleT_pubImpl
  sendsIn_iff_senderOf sendsIn_of_not_sendsIn_succ hrt_and_len_check ct_beq_iff_local
  hdr_beq_iff_local filter_delete_pos_ne filter_map_delete_pos)
open Computational.Proofs.E2E.SessionAuthMultiRealPaperAux (liftFSMulti_transmit_eval
  liftFSMulti_corruptSender_eval liftFSMulti_deliver_some_eval liftFSMulti_inject_none_eval
  liftFSMulti_inject_some_eval challE_auth_run_gen)
open Computational.Proofs.E2E.SessionAuthMultiRealShiftedAux (
  localAuthDFShiftedDir2Paper_le_at_zero redFSAuthDFShiftedDir2PaperMulti_offRange_one)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (
  redFSAuthDFShiftedDir2PaperMulti redFSAuthDFShiftedPaperMultiGen runFSMultiDFShiftedPaper)

section Dir2PrivateHelpers

private abbrev DDHSt (Pt : Type) := _root_.CryptoGames.CKA.DDH.State (BitVec 256) Pt
private abbrev SS256 := _root_.CryptoGames.FSAEAD.RatchetSenderState (BitVec 256)
private abbrev RS256 := _root_.CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)
private abbrev MsgPt (ℓ : ℕ) := LibsignalMsgPublicPart × Plain ℓ
private abbrev Ct32 := ℕ × LibsignalCiphertextWithSalt32
private abbrev VPL (Pt : Type) :=
  PartyState (DDHSt Pt) Pt (BitVec 256) (SS256 × Option ℕ) (RS256 × Option ℕ)
private abbrev VPM (Pt : Type) := VP (DDHSt Pt) Pt (BitVec 256) (SS256 ⊕ ℕ) (RS256 ⊕ ℕ)
private abbrev HSL (Pt : Type) := LState Pt (BitVec 256) (BitVec 256) Pt
private abbrev HSM (Pt : Type) := FSMultiState Pt (BitVec 256) (BitVec 256) Pt Ct32
private abbrev CtxL (Pt : Type) (ℓ : ℕ) :=
  Ctx (DDHSt Pt) Pt (BitVec 256) (SS256 × Option ℕ) (RS256 × Option ℕ) (MsgPt ℓ) Ct32
private abbrev CtxM (Pt : Type) (ℓ : ℕ) :=
  Ctx (DDHSt Pt) Pt (BitVec 256) (SS256 ⊕ ℕ) (RS256 ⊕ ℕ) (MsgPt ℓ) Ct32
private abbrev Dir2ESL (Pt : Type) (ℓ : ℕ) :=
  EStateL (DDHSt Pt) Pt (BitVec 256) SS256 RS256 (MsgPt ℓ) Ct32 (BitVec 256) Pt
private abbrev Dir2ESM (Pt : Type) (ℓ : ℕ) :=
  EState (VPM Pt) (MsgPt ℓ) (Header Pt × Ct32) (HSM Pt)
private abbrev Dir2St (Pt : Type) (ℓ : ℕ) := (ℕ → Bool) × (ℕ → SessHSt Pt ℓ)
private abbrev CompDF (Pt : Type) (ℓ : ℕ) :=
  SMCompDF (DDHSt Pt) Pt (BitVec 256) SS256 RS256 (MsgPt ℓ) (BitVec 256) Ct32 Bool

private theorem estate_eta_false {V M C H : Type} (es : EState V M C H) (h : es.abort = false) :
    ({ g := es.g, h := es.h, abort := false } : EState V M C H) = es := by
  cases es; dsimp at h ⊢; subst h; rfl

private theorem sendsIn_false_iff_other_senderOf (P : Party) (ep : ℕ) :
    P.sendsIn ep = false ↔ P.other = Party.senderOf ep := by
  cases P <;> simp [Party.other, Party.sendsIn, Party.senderOf]

private theorem hdr_ct_beq_iff {Pt : Type} [DecidableEq Pt] (x y : Header Pt × Ct32) :
    (x == y) = true ↔ x = y := by
  rcases x with ⟨⟨a1, b1⟩, c1⟩; rcases y with ⟨⟨a2, b2⟩, c2⟩
  change ((a1, b1) == (a2, b2) && c1 == c2) = true ↔ _
  rw [Bool.and_eq_true, hdr_beq_iff_local, ct_beq_iff_local]
  simp [Prod.mk.injEq]

private theorem sendMsgsOkDF_query_bind {St Msg Coins C : Type} (ok : Msg → Bool)
    (q : (unifSpec + _root_.CryptoGames.SM.Construction.DeliverForge.specDF St Msg Coins C).Domain)
    (cont : _ → OracleComp
      (unifSpec + _root_.CryptoGames.SM.Construction.DeliverForge.specDF St Msg Coins C) Bool)
    (h : SendMsgsOkDF ok (((liftM (OracleSpec.query q) :
      OracleComp (unifSpec + _root_.CryptoGames.SM.Construction.DeliverForge.specDF
        St Msg Coins C) _) >>= cont :
      OracleComp (unifSpec + _root_.CryptoGames.SM.Construction.DeliverForge.specDF
        St Msg Coins C) Bool))) :
    (∀ P m rc, q = .inr (.inl (.inl (.inl (.inl (.inl (P, m, rc)))))) → ok m = true) ∧
      ∀ u, SendMsgsOkDF ok (cont u) := by
  have h0 := _root_.CryptoGames.LibsignalSM.Proofs.WireHop.isQueryBoundP_zero_query_bind
    (P := fun x => badSendMsgDF (St := St) (Coins := Coins) (C := C) ok x = true) q cont h
  exact ⟨fun P m rc hq => by have hnb := h0.1; subst hq; simpa [badSendMsgDF] using hnb, h0.2⟩

private theorem dir2_epMgmt_sync {StL StM Msg C : Type}
    {gL : GameState StL Msg C} {gM : GameState StM Msg C}
    (herase : eraseSt gL = eraseSt gM) (qep : ℕ) (P : Party) (bad : Bool) :
    (gL.epMgmt 2 qep P bad = none ∧ gM.epMgmt 2 qep P bad = none) ∨
    ∃ s₁L s₁M, gL.epMgmt 2 qep P bad = some s₁L ∧ gM.epMgmt 2 qep P bad = some s₁M ∧
      eraseSt s₁L = eraseSt s₁M ∧ s₁L.st = gL.st ∧ s₁M.st = gM.st ∧
      s₁L.win = gL.win ∧ s₁M.win = gM.win ∧ s₁L.trans = gL.trans ∧
      (∀ Q, Q ≠ P → s₁L.epoch Q = gL.epoch Q ∧ s₁L.idx Q = gL.idx Q) ∧
      ((P.sendsIn (gL.epoch P + 1) = false ∧ s₁L.epoch P = gL.epoch P ∧ s₁L.idx P = gL.idx P) ∨
       (P.sendsIn (gL.epoch P + 1) = true ∧ s₁L.epoch P = gL.epoch P + 1 ∧
        s₁L.idx P = 0 ∧ gL.epoch P + 1 ≤ qep)) := by
  obtain ⟨hep, hidx, htL, htr, hch, hcp, hma, hb, hwin, hlk, hcr⟩ :
      gL.epoch = gM.epoch ∧ gL.idx = gM.idx ∧ gL.tL = gM.tL ∧ gL.trans = gM.trans ∧
      gL.chall = gM.chall ∧ gL.comp = gM.comp ∧ gL.maxAcc = gM.maxAcc ∧ gL.b = gM.b ∧
      gL.win = gM.win ∧ gL.leaks = gM.leaks ∧ gL.corrs = gM.corrs := by
    simpa [eraseSt] using herase
  have hsafe : gM.safeCh 2 P = gL.safeCh 2 P := by unfold GameState.safeCh; rw [← htL, ← hep]
  by_cases hsends : P.sendsIn (gL.epoch P + 1) = true
  · by_cases hq : qep < gL.epoch P + 1
    · exact Or.inl ⟨by simp [GameState.epMgmt, hsends, hq],
        by simp [GameState.epMgmt, ← hep, hsends, hq]⟩
    · let gL' := if bad && !gL.safeCh 2 P then gL.leak (gL.epoch P + 1) else gL
      let gM' := if bad && !gL.safeCh 2 P then gM.leak (gL.epoch P + 1) else gM
      refine Or.inr ⟨
        { gL' with epoch := Function.update gL'.epoch P (gL'.epoch P + 1),
                   idx := Function.update gL'.idx P 0 },
        { gM' with epoch := Function.update gM'.epoch P (gM'.epoch P + 1),
                   idx := Function.update gM'.idx P 0 },
        by simp [GameState.epMgmt, hsends, hq, gL'],
        by simp [GameState.epMgmt, ← hep, hsends, hq, hsafe, gM'],
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inr ⟨hsends, ?_, ?_, by omega⟩⟩ <;>
        (try intro Q hQP) <;> cases hb_bad : (bad && !gL.safeCh 2 P) <;>
          simp [gL', gM', eraseSt, GameState.leak, Function.update_self, Function.update_of_ne, *]
  · have hsends_f : P.sendsIn (gL.epoch P + 1) = false := Bool.eq_false_iff.mpr hsends
    by_cases hq : qep < gL.epoch P
    · exact Or.inl ⟨by simp [GameState.epMgmt, hsends_f, hq],
        by simp [GameState.epMgmt, ← hep, hsends_f, hq]⟩
    · exact Or.inr ⟨gL, gM, by simp [GameState.epMgmt, hsends_f, hq],
        by simp [GameState.epMgmt, ← hep, hsends_f, hq],
        herase, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, Or.inl ⟨hsends_f, rfl, rfl⟩⟩

private def vSendStepTail {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γv T Sv SSv RSv M E : Type} [DecidableEq T] [DecidableEq M] [DecidableEq E]
    (Δcka : ℕ) (s₁ : GameState (VP Γv T Sv SSv RSv) M (Header T × E)) (P : Party) (m : M)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (p : Option (VP Γv T Sv SSv RSv × (Header T × E)) × HS) :
    TComp tspec (Option (Header T × E) × EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :=
  (match p.1 with
    | none => do abortE; return none
    | some (st', c) => do
      modify fun (es' : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) =>
        { es' with g := s₁.record Δcka P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ false }
      return some c).run { es with h := p.2 }

private theorem transmitE_to_vSendStepTail {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δcka qep : ℕ) (pol : Policy) (P : Party) (m : M) (rc : Option CCoins)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (s₁ : GameState (VP Γv T Sv SSv RSv) M (Header T × E))
    (hab : es.abort = false) (hwin : es.g.win = false)
    (hep : es.g.epMgmt Δcka qep P rc.isSome = some s₁) (hld : pol.leakDoom es.g s₁ = false) :
    (transmitE hk Δcka qep pol (P, m, rc)).run es =
      ((vSend hk s₁ P (s₁.st P) m none rc).run es.h >>= vSendStepTail Δcka s₁ P m es) := by
  unfold transmitE; rw [StateT.run_bind, StateT.run_get, pure_bind]
  simp only [hab, hwin, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hep, hld]
  rw [run_liftH_bind]; refine bind_congr fun p => ?_
  rcases p with ⟨_ | ⟨st', c⟩, h'⟩ <;> simp [vSendStepTail, hab]

private def recvStep1Tail {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (qep : ℕ) (mo : Mode) (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (P : Party) (c : Header T × E) (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (q : Option (Option (VP Γv T Sv SSv RSv)) × HS) :
    TComp tspec (Option (RecvResult M) × EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :=
  match q.1 with
  | none => (do abortE; return none).run { es with h := q.2 }
  | some none => pure (some RecvResult.rejected, { es with h := q.2 })
  | some (some s₁) => injectTailB1 qep mo hk P c s₁ { es with h := q.2 }

private theorem injectEB1_to_tail {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (qep : ℕ) (mo : Mode) (P : Party) (c : Header T × E)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (hab : es.abort = false) (hwin : es.g.win = false)
    (hin : es.g.inTransit P.other c = none) (hsafe : es.g.safeInj 2 = true)
    (hc : ((es.g.st P).id.sendsIn c.1.1 || decide ((es.g.st P).tcur + 1 < c.1.1)) = false) :
    (injectEB1 hk qep mo.tStar mo.cfg (P, c)).run es =
      ((vRecvStep1 hk es.g P (es.g.st P) c).run es.h >>= recvStep1Tail qep mo hk P c es) := by
  unfold injectEB1
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hab, hwin, hin, Option.isSome_none,
    hsafe, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [vRecv_eq_bind]
  simp only [hc, Bool.false_eq_true, ↓reduceIte, liftH_run_eq, StateT.run_bind, bind_assoc]
  refine bind_congr fun ⟨q1, q2⟩ => ?_
  rcases q1 with _ | (_ | s₁)
  · simp [recvStep1Tail, hab]
  · simp [recvStep1Tail, hab]
  · simp only [recvStep1Tail, injectTailB1, run_liftH_bind, vRecvTail, pure_bind]; congr 1

private theorem deliverForgeEB1_to_tail {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (qep : ℕ) (mo : Mode) (P : Party) (c c' : Header T × E) (r : Record M (Header T × E))
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (hab : es.abort = false) (hwin : es.g.win = false)
    (hin : es.g.inTransit P.other c = some r) (hin' : es.g.inTransit P.other c' = none)
    (hguard : (es.g.comp.contains r.pos || (c.1 != c'.1)) = false) (hr_ep : r.pos.epoch = c'.1.1)
    (hc : ((es.g.st P).id.sendsIn c'.1.1 || decide ((es.g.st P).tcur + 1 < c'.1.1)) = false) :
    (deliverForgeEB1 hk qep mo.tStar mo.cfg (P, c, c')).run es =
      ((vRecvStep1 hk es.g P (es.g.st P) c').run es.h >>= recvStep1Tail qep mo hk P c' es) := by
  have hguard' : ((es.g.inTransit P.other c').isSome || es.g.comp.contains r.pos ||
      (c.1 != c'.1)) = false := by
    rw [hin', Option.isSome_none, Bool.false_or]; exact hguard
  unfold deliverForgeEB1
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hab, hwin, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, hin, hguard']
  rw [vRecv_eq_bind]
  simp only [hc, Bool.false_eq_true, ↓reduceIte, liftH_run_eq, StateT.run_bind, bind_assoc]
  refine bind_congr fun ⟨q1, q2⟩ => ?_
  rcases q1 with _ | (_ | s₁)
  · simp [recvStep1Tail, hab]
  · simp [recvStep1Tail, hab]
  · dsimp only [recvStep1Tail]
    rw [← deliverForgeTailB1_eq_injectTailB1 qep mo hk P c' r hr_ep s₁ { es with h := q2 }]
    simp only [deliverForgeTailB1, run_liftH_bind, vRecvTail, pure_bind]; congr 1

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
  (qep l t : ℕ) (k_fs : BitVec 256)

private abbrev dir2FS := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
private abbrev dir2PRNG := CryptoGames.Ratchet.rootPRNG C.F encPt
private abbrev dir2ImplM (la : Bool) := pubFsImplOpt C ℓ encT idOf la

private abbrev dir2HkL :=
  hooksLocalFixed (dhScheme Dh) (dir2PRNG C encPt)
    (dir2FS C encT idOf (ℓ := ℓ)) ⟨false, some (l - 1), t⟩ 0 k_fs

private abbrev dir2HkM (la : Bool) :=
  hooksFSMulti (dhScheme Dh) (dir2PRNG C encPt)
    (dir2FS C encT idOf (ℓ := ℓ)) 0 ⟨false, some (l - 1), t⟩ false la

private abbrev dir2RunLoc (oa : CompDF Pt ℓ) (esL : Dir2ESL Pt ℓ) :=
  runLocAtFixedDFShiftedDir2Paper (dhScheme Dh) (dir2PRNG C encPt)
    (dir2FS C encT idOf (ℓ := ℓ)) 0 qep l ⟨false, some (l - 1), t⟩ 0 k_fs oa esL

private def runMulti0 (la : Bool) (oa : CompDF Pt ℓ) (es : Dir2ESM Pt ℓ) (st0 : Dir2St Pt ℓ) :
    ProbComp Bool :=
  Prod.fst <$> (simulateQ (dir2ImplM C encT idOf la) (do
        let (_, es') ← (simulateQ
            (implEDFShiftedPaperGen true l (dir2HkM C Dh encPt encT idOf l t la)
              2 qep maxForwardJumps t (⟨true, some (l - 1), t⟩ : Mode).cfg
              (⟨true, some (l - 1), t⟩ : Mode).policy) oa).run es
        return (if la then es'.h.lfWin
                else authOut 2 (⟨true, some (l - 1), t⟩ : Mode).policy es'))).run st0

private theorem runMulti0_pure (la a : Bool) (es : Dir2ESM Pt ℓ) (st0 : Dir2St Pt ℓ) :
    runMulti0 C Dh encPt encT idOf qep l t la (pure a) es st0 =
      pure (if la then es.h.lfWin else authOut 2 (⟨true, some (l - 1), t⟩ : Mode).policy es) := by
  simp [runMulti0]

private theorem runMulti0_query_bind (la : Bool)
    (q : (SMSpecDF (DDHSt Pt) Pt (BitVec 256) SS256 RS256 (MsgPt ℓ) (BitVec 256) Ct32).Domain)
    (cont : _ → CompDF Pt ℓ) (es : Dir2ESM Pt ℓ) (st0 : Dir2St Pt ℓ) :
    runMulti0 C Dh encPt encT idOf qep l t la
        ((liftM (OracleSpec.query q) : SMCompDF _ _ _ _ _ _ _ _ _) >>= cont) es st0 =
      ((simulateQ (dir2ImplM C encT idOf la)
        ((implEDFShiftedPaperGen true l (dir2HkM C Dh encPt encT idOf l t la) 2 qep
          maxForwardJumps t (⟨true, some (l - 1), t⟩ : Mode).cfg
          (⟨true, some (l - 1), t⟩ : Mode).policy q).run es)).run st0 >>=
        fun z => runMulti0 C Dh encPt encT idOf qep l t la (cont z.1.1) z.1.2 z.2) := by
  unfold runMulti0; rw [simulateQ_query_bind]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, monadLift_self,
    simulateQ_bind, StateT.run_bind, bind_assoc, map_bind]

private theorem sim_lift_sampleT_dir2 {HS α : Type} [SampleableType α]
    (la : Bool) (hM : HS) (st0 : Dir2St Pt ℓ) :
    (simulateQ (dir2ImplM C encT idOf la)
      ((StateT.lift (sampleT α) : HM (FSMultiSpec SS256 RS256 Pt (MsgPt ℓ) Ct32) HS α).run hM)).run
        st0 = (($ᵗ α : ProbComp α) >>= fun x => pure ((x, hM), st0)) := by
  change (simulateQ (pubFsImplOpt C ℓ encT idOf la)
    (sampleT α >>= fun a => pure (a, hM))).run st0 = _
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
    sim_sampleT_pubImpl, bind_assoc, pure_bind]

private theorem initFSMultiRaw_dir2ImplM_run (lam : Pt) (ht2 : 2 ≤ t) (la : Bool)
    (st0 : Dir2St Pt ℓ) :
    (simulateQ (dir2ImplM C encT idOf la)
      (initFSMultiRaw (dhScheme Dh) (dir2PRNG C encPt) (dir2FS C encT idOf (ℓ := ℓ))
        lam ⟨false, some (l - 1), t⟩ false)).run st0 =
    (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun kr =>
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun kc =>
        if ((⟨false, some (l - 1), t⟩ : Mode).tL.isSome &&
            0 = (⟨false, some (l - 1), t⟩ : Mode).tH) = true then
          ($ᵗ Pt : ProbComp Pt) >>= fun Ir =>
            let p := (dir2PRNG C encPt).up ((dir2PRNG C encPt).init kr) Ir
            let pAB := mkParties ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc) p.1
              (.inl ((dir2FS C encT idOf (ℓ := ℓ)).initSender p.2))
              (.inl ((dir2FS C encT idOf (ℓ := ℓ)).initReceiver p.2))
            pure ({ g := { st := fun | .A => pAB.1 | .B => pAB.2, b := false }, h := {} }, st0)
        else
          let p := (dir2PRNG C encPt).up ((dir2PRNG C encPt).init kr) lam
          let pAB := mkParties ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc) p.1
            (.inl ((dir2FS C encT idOf (ℓ := ℓ)).initSender p.2))
            (.inl ((dir2FS C encT idOf (ℓ := ℓ)).initReceiver p.2))
          pure ({ g := { st := fun | .A => pAB.1 | .B => pAB.2, b := false }, h := {} }, st0)) := by
  have htStar_lt : ¬ (⟨false, some (l - 1), t⟩ : Mode).tStar < 0 := by dsimp; omega
  have htStar_ne : ¬ (0 = (⟨false, some (l - 1), t⟩ : Mode).tStar) := by dsimp; omega
  unfold initFSMultiRaw
  simp only [simulateQ_bind, StateT.run_bind, sim_sampleT_pubImpl, bind_assoc, pure_bind]
  refine congrArg (($ᵗ BitVec 256 : ProbComp _) >>= ·) (funext fun kr =>
    congrArg (($ᵗ BitVec 256 : ProbComp _) >>= ·) (funext fun kc => ?_))
  by_cases htH0 : ((⟨false, some (l - 1), t⟩ : Mode).tL.isSome &&
      0 = (⟨false, some (l - 1), t⟩ : Mode).tH) = true
  · simp only [rootFSMulti, htStar_lt, htStar_ne, htH0, ↓reduceIte, StateT.run_bind, simulateQ_bind,
      sim_lift_sampleT_dir2, StateT.run_pure, simulateQ_pure, regSessOptMulti, bind_assoc, pure_bind]
    exact congrArg (($ᵗ Pt : ProbComp _) >>= ·) (funext fun _ => rfl)
  · simp only [rootFSMulti, htStar_lt, htStar_ne, htH0, Bool.false_eq_true, ↓reduceIte,
      StateT.run_pure, simulateQ_pure, regSessOptMulti, pure_bind]; rfl

private theorem evalDist_runMulti0_true_eq_one_of_lfWin (oa : CompDF Pt ℓ)
    (esL_F : Dir2ESM Pt ℓ) (stL : Dir2St Pt ℓ) (hab : esL_F.abort = true)
    (hlf : esL_F.h.lfWin = true) :
    𝒟[runMulti0 C Dh encPt encT idOf qep l t true oa esL_F stL] {true} = 1 := by
  induction oa using OracleComp.inductionOn with
  | pure a => rw [runMulti0_pure]; simp [hlf]
  | query_bind q cont ih =>
    rw [runMulti0_query_bind C Dh encPt encT idOf qep l t true q cont esL_F stL]
    rcases q with n | (((((⟨P, m, rc⟩ | ⟨P, m₀, m₁, rc⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
    · have hStep : (implEDFShiftedPaperGen true l (dir2HkM C Dh encPt encT idOf l t true) 2 qep
          maxForwardJumps t (⟨true, some (l - 1), t⟩ : Mode).cfg
          (⟨true, some (l - 1), t⟩ : Mode).policy (.inl n)).run esL_F =
        (liftM (OracleSpec.query
          (spec := unifSpec + FSMultiSpec SS256 RS256 Pt (MsgPt ℓ) Ct32) (.inl n)) >>=
          fun u => pure (u, esL_F)) := by simp [implEDFShiftedPaperGen, QueryImpl.add_apply_inl, coinsE]
      rw [hStep, simulateQ_query_bind]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
        simulateQ_pure, StateT.run_bind, StateT.run_pure, pubFsMultiImpl_inl_run, bind_assoc,
        pure_bind]
      rw [evalDist_bind_of_discrete, MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete
        Measurable.of_discrete.aemeasurable]
      trans ∫⁻ (_ : Fin (n + 1)), (1 : ℝ≥0∞) ∂
          𝒟[(liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1)))]
      · exact MeasureTheory.lintegral_congr fun u => ih u
      · rw [MeasureTheory.lintegral_const, MeasureTheory.IsProbabilityMeasure.measure_univ, mul_one]
    all_goals
      simp only [implEDFShiftedPaperGen, injectEGen, deliverForgeEGen, QueryImpl.add_apply,
        transmitE, challE, deliverE, injectEB1, corrEShiftedPaper, deliverForgeEB1,
        StateT.run_bind, StateT.run_get, pure_bind, hab, Bool.true_or, ↓reduceIte,
        StateT.run_pure, simulateQ_pure]
      exact ih none

private theorem both_win_leOne (oa : CompDF Pt ℓ) (esL : Dir2ESL Pt ℓ) (esM : Dir2ESM Pt ℓ)
    (stM : Dir2St Pt ℓ) (habL : esL.abort = false) (habM : esM.abort = false)
    (hwinL : esL.g.win = true) (hwinM : esM.g.win = true)
    (herase : eraseSt esL.g = eraseSt esM.g) :
    LeOne (dir2RunLoc C Dh encPt encT idOf qep l t k_fs oa esL)
      (runMulti0 C Dh encPt encT idOf qep l t false oa esM stM) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    dsimp only [dir2RunLoc]; rw [runLocAtFixedDFShiftedDir2Paper_pure, runMulti0_pure]
    have hauth : authOut 2 (moAuth ⟨false, some (l - 1), t⟩).policy esL =
        authOut 2 (⟨true, some (l - 1), t⟩ : Mode).policy esM := by
      simp only [authOut, moAuth, habL, habM, hwinL, hwinM,
        _root_.CryptoGames.SM.Construction.AuthL11.eraseSt_authOK herase]
    cases hb : authOut 2 (⟨true, some (l - 1), t⟩ : Mode).policy esM
    · simp [LeOne, hauth, hb]
    · cases (esL.h.lastIdx == some 0) <;> simp [LeOne, hauth, hb]
  | query_bind q cont ih =>
    dsimp only [dir2RunLoc]
    rw [runLocAtFixedDFShiftedDir2Paper_query_bind,
        runMulti0_query_bind C Dh encPt encT idOf qep l t false q cont esM stM]
    unfold stepLFixedDFShiftedDir2Paper
    rcases q with n | (((((⟨P, m, rc⟩ | ⟨P, m₀, m₁, rc⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
    · have hL : (implEDFShiftedB1 l (dir2HkL C Dh encPt encT idOf l t k_fs) (2 + 0) qep
          (dir2FS C encT idOf (ℓ := ℓ)).maxSkip (⟨false, some (l - 1), t⟩ : Mode).tStar
          (moAuth ⟨false, some (l - 1), t⟩).cfg (moAuth ⟨false, some (l - 1), t⟩).policy
          (.inl n)).run esL =
        (liftM (OracleSpec.query
          (spec := unifSpec + _root_.CryptoGames.SM.Construction.AuthL11.nilSpec) (.inl n)) >>=
          fun u => pure (u, esL)) := by simp [implEDFShiftedB1, QueryImpl.add_apply_inl, coinsE]
      have hM : (implEDFShiftedPaperGen true l (dir2HkM C Dh encPt encT idOf l t false) 2 qep
          maxForwardJumps t (⟨true, some (l - 1), t⟩ : Mode).cfg
          (⟨true, some (l - 1), t⟩ : Mode).policy (.inl n)).run esM =
        (liftM (OracleSpec.query
          (spec := unifSpec + FSMultiSpec SS256 RS256 Pt (MsgPt ℓ) Ct32) (.inl n)) >>=
          fun u => pure (u, esM)) := by
        simp [implEDFShiftedPaperGen, QueryImpl.add_apply_inl, coinsE]
      rw [hL, hM, simulateQ_query_bind, simulateQ_query_bind]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift, lImpl,
        QueryImpl.add_apply_inl, QueryImpl.ofLift_apply, simulateQ_pure, StateT.run_bind,
        StateT.run_pure, pubFsMultiImpl_inl_run, bind_assoc, pure_bind]
      exact leOne_bind (liftM (OracleSpec.query (spec := unifSpec) n)) fun u _ => ih u
    all_goals
      simp only [implEDFShiftedB1, implEDFShiftedPaperGen, injectEGen, deliverForgeEGen,
        QueryImpl.add_apply, transmitE, challE, deliverE, injectEB1, corrEShiftedPaper,
        deliverForgeEB1, StateT.run_bind, StateT.run_get, pure_bind, hwinL, hwinM, Bool.or_true,
        ↓reduceIte, StateT.run_pure, simulateQ_pure]
      exact ih none

private structure Dir2Sync (phase1 : Bool) (ss0 : SS256) (rs0 : RS256)
    (esL : Dir2ESL Pt ℓ) (esM : Dir2ESM Pt ℓ) (tblM tblL : ℕ → SessHSt Pt ℓ) : Prop where
  habL : esL.abort = false
  habM : esM.abort = false
  hwinL : esL.g.win = false
  hwinM : esM.g.win = false
  hlfM : esM.h.lfWin = false
  herase : eraseSt esL.g = eraseSt esM.g
  hidL : ∀ P, (esL.g.st P).id = P
  hidM : ∀ P, (esM.g.st P).id = P
  htcurL : ∀ P, (esL.g.st P).tcur = esL.g.epoch P
  htcurM : ∀ P, (esM.g.st P).tcur = esL.g.epoch P
  hγ : ∀ P, (esM.g.st P).γ = (esL.g.st P).γ
  hroot : ∀ P, (esM.g.st P).root = (esL.g.st P).root
  htrans_wf : ∀ r ∈ esL.g.trans, r.ct.1.1 = r.pos.epoch ∧ r.pos.sender = Party.senderOf r.pos.epoch
  hinv : ActiveSessInv C ℓ encT idOf phase1 k_fs ss0 rs0 ((esM.h.book 0).getD {}) (tblM 0) (tblL 0)
  hscorr2 : phase1 = false → ((esM.h.book 0).getD {}).sCorr = true
  hbk_trans : ((esM.h.book 0).getD {}).fsTrans =
    (esL.g.trans.filter (fun r => r.pos.epoch == t)).map (fun r => (r.pos.idx, r.ct.1, r.ct.2))
  hbk_count : (esL.g.st (Party.senderOf t)).tcur = t →
    ((esM.h.book 0).getD {}).fsCount = esL.g.idx (Party.senderOf t)
  hsess_nil : ¬ t ≤ (esL.g.st (Party.senderOf t)).tcur →
    esL.h.sessions = [] ∧ esM.h.sessions = [] ∧
    esL.h.cache t = none ∧ esM.h.cache t = none ∧ esM.h.book 0 = none ∧ phase1 = true ∧
    ss0 = (dir2FS C encT idOf (ℓ := ℓ)).initSender k_fs ∧
    rs0 = (dir2FS C encT idOf (ℓ := ℓ)).initReceiver k_fs
  hsess_sent : t ≤ (esL.g.st (Party.senderOf t)).tcur →
    t ≤ qep ∧ ∃ Tc σc km, esL.h.cache t = some (Tc, σc, k_fs, some 0) ∧
      esM.h.cache t = some (Tc, σc, km, some 0)
  hcache_ne : ∀ ep, ep ≠ t → (esL.h.cache ep = none ∧ esM.h.cache ep = none) ∨
    ∃ Tc σc k, esL.h.cache ep = some (Tc, σc, k, none) ∧ esM.h.cache ep = some (Tc, σc, k, none)
  hvS_rel : ∀ P, ((esL.g.st P).vS = none ∧ (esM.g.st P).vS = none ∧
      ¬ (P = Party.senderOf t ∧ (esL.g.st P).tcur = t) ∧
      (esM.g.st P).curCkaMsg = (esL.g.st P).curCkaMsg) ∨
    (∃ ss, (esL.g.st P).vS = some (ss, none) ∧ (esM.g.st P).vS = some (.inl ss) ∧
      ¬ (P = Party.senderOf t ∧ (esL.g.st P).tcur = t) ∧
      (esM.g.st P).curCkaMsg = (esL.g.st P).curCkaMsg) ∨
    (t ≤ (esL.g.st (Party.senderOf t)).tcur ∧ P = Party.senderOf t ∧
      ((esL.g.st P).tcur = t ∨ P.sendsIn (esL.g.st P).tcur = false) ∧
      (esL.g.st P).vS = some (ss0, some 0) ∧ (esM.g.st P).vS = some (.inr 0) ∧
      (esM.g.st P).curCkaMsg = (esL.g.st P).curCkaMsg)
  hvR_ne : ∀ P ep, (P, ep) ≠ (Party.receiverOf t, t) →
    ((esL.g.st P).vR ep = none ∧ (esM.g.st P).vR ep = none) ∨
    ∃ rs, (esL.g.st P).vR ep = some (rs, none) ∧ (esM.g.st P).vR ep = some (.inl rs)
  hvR_star :
    ((esL.g.st (Party.receiverOf t)).vR t = none ∧ (esM.g.st (Party.receiverOf t)).vR t = none ∧
      rs0 = (dir2FS C encT idOf (ℓ := ℓ)).initReceiver k_fs) ∨
    (t ≤ (esL.g.st (Party.senderOf t)).tcur ∧ t ≤ (esL.g.st (Party.receiverOf t)).tcur ∧
      (esL.g.st (Party.receiverOf t)).vR t = some (rs0, some 0) ∧
      (esM.g.st (Party.receiverOf t)).vR t = some (.inr 0))

local notation "d2Loc" => dir2RunLoc C Dh encPt encT idOf qep l t k_fs
local notation "d2Mul" => runMulti0 C Dh encPt encT idOf qep l t
local notation "d2HkL" => dir2HkL C Dh encPt encT idOf l t k_fs
local notation "d2HkM" => dir2HkM C Dh encPt encT idOf l t
local notation "d2Imp" => dir2ImplM C encT idOf
local notation "d2FS" => dir2FS C encT idOf (ℓ := ℓ)
local notation "d2PRNG" => dir2PRNG C encPt
private theorem dir2Sync_init_state (ht2 : 2 ≤ t) (kc : BitVec 256) (b_fs : Bool)
    (σ0 k0 : BitVec 256) (tbl : ℕ → SessHSt Pt ℓ)
    (htbl0 : tbl 0 = _root_.CryptoGames.FSAEAD.Thm5.hInit b_fs (.seed k_fs)) :
    let fs := d2FS
    let pL := mkParties ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc) σ0
      (fs.initSender k0, none) (fs.initReceiver k0, none)
    let pM := mkParties ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc) σ0
      (.inl (fs.initSender k0)) (.inl (fs.initReceiver k0))
    Dir2Sync (ℓ := ℓ) C encT idOf qep t k_fs true (fs.initSender k_fs) (fs.initReceiver k_fs)
      { g := { st := fun | .A => pL.1 | .B => pL.2, b := false }, h := {} }
      { g := { st := fun | .A => pM.1 | .B => pM.2, b := false }, h := {} } tbl tbl := by
  intro fs pL pM
  refine
    { habL := rfl, habM := rfl, hwinL := rfl, hwinM := rfl, hlfM := rfl,
      herase := by dsimp [eraseSt, pL, pM, mkParties],
      hidL := fun P => by cases P <;> rfl, hidM := fun P => by cases P <;> rfl,
      htcurL := fun P => by cases P <;> rfl, htcurM := fun P => by cases P <;> rfl,
      hγ := fun P => by cases P <;> rfl, hroot := fun P => by cases P <;> rfl,
      htrans_wf := fun _ hr => (by cases hr),
      hinv := by rw [htbl0]; exact activeSessInv_init C ℓ encT idOf true k_fs b_fs,
      hscorr2 := fun hp => (by cases hp), hbk_trans := rfl,
      hbk_count := fun heq => by cases hs : Party.senderOf t <;> simp [hs, pL, mkParties] at heq <;> omega,
      hsess_nil := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      hsess_sent := fun hge => by cases hs : Party.senderOf t <;> simp [hs, pL, mkParties] at hge <;> omega,
      hcache_ne := fun _ _ => Or.inl ⟨rfl, rfl⟩,
      hvS_rel := fun P => by
        cases P with
        | A => dsimp [pL, pM, mkParties]; exact Or.inl ⟨rfl, rfl, fun ⟨_, heq⟩ => by omega, rfl⟩
        | B => dsimp [pL, pM, mkParties]; exact Or.inr (Or.inl ⟨_, rfl, rfl, fun ⟨_, heq⟩ => by omega, rfl⟩),
      hvR_ne := fun P ep _ => by
        cases P with
        | A => cases ep <;> dsimp [pL, pM, mkParties]; exact Or.inr ⟨_, rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
        | B => cases ep <;> (dsimp [pL, pM, mkParties]; exact Or.inl ⟨rfl, rfl⟩),
      hvR_star := Or.inl ⟨by cases Party.receiverOf t <;> (simp [pL, mkParties]; try omega),
        by cases Party.receiverOf t <;> (simp [pM, mkParties]; try omega), rfl⟩ }

private theorem dir2Sync_init (lam : Pt) (ht2 : 2 ≤ t) (b_fs : Bool) (tbl : ℕ → SessHSt Pt ℓ)
    (htbl0 : tbl 0 = _root_.CryptoGames.FSAEAD.Thm5.hInit b_fs (.seed k_fs))
    (A : AdversaryDF (Fig8St Pt) (MsgPt ℓ) (BitVec 256) (Fig8C Pt)) (hstep : ∀ esL esM ss0 rs0,
      Dir2Sync (ℓ := ℓ) C encT idOf qep t k_fs true ss0 rs0 esL esM tbl tbl →
      LeAdd (d2Loc A esL) (d2Mul false A esM (fun _ => false, tbl))
        (d2Mul true A esM (fun _ => false, tbl))) :
    LeAdd (localAuthAtFixedDFShiftedDir2Paper (dhScheme Dh) (d2PRNG)
        (d2FS) lam 0 qep 0 l k_fs (some (l - 1)) t A)
      (Prod.fst <$> (simulateQ (d2Imp false)
        (redFSAuthDFShiftedDir2PaperMulti (dhScheme Dh) (d2PRNG)
          (d2FS) lam qep l t false A)).run (fun _ => false, tbl))
      (Prod.fst <$> (simulateQ (d2Imp true)
        (redFSAuthDFShiftedDir2PaperMulti (dhScheme Dh) (d2PRNG)
          (d2FS) lam qep l t true A)).run (fun _ => false, tbl)) := by
  have htStar_lt : ¬ (⟨false, some (l - 1), t⟩ : Mode).tStar < 0 := by dsimp; omega
  have htStar_ne : ¬ (0 = (⟨false, some (l - 1), t⟩ : Mode).tStar) := by dsimp; omega
  have hRHS : ∀ la : Bool, Prod.fst <$> (simulateQ (d2Imp la)
        (redFSAuthDFShiftedDir2PaperMulti (dhScheme Dh) (d2PRNG)
          (d2FS) lam qep l t la A)).run (fun _ => false, tbl) =
      (((simulateQ (d2Imp la) (initFSMultiRaw (dhScheme Dh) (d2PRNG) (d2FS)
          lam ⟨false, some (l - 1), t⟩ false)).run (fun _ => false, tbl)) >>=
        fun z => d2Mul la A z.1 z.2) := fun la => by
    have hms : (d2FS).maxSkip = maxForwardJumps := rfl
    unfold redFSAuthDFShiftedDir2PaperMulti redFSAuthDFShiftedPaperMultiGen
      runFSMultiDFShiftedPaper runMulti0
    dsimp only [Bool.not_false, Nat.add_zero]; rw [hms]
    simp only [bind_assoc, simulateQ_bind, StateT.run_bind, map_eq_bind_pure_comp,
      Function.comp_def]; rfl
  rw [hRHS false, hRHS true, initFSMultiRaw_dir2ImplM_run C Dh encPt encT idOf l t lam ht2,
    initFSMultiRaw_dir2ImplM_run C Dh encPt encT idOf l t lam ht2]
  unfold localAuthAtFixedDFShiftedDir2Paper initLocalFixed
  simp only [StateT.run_bind, simulateQ_bind, simulateQ_lImpl_run_lift_sampleT, bind_assoc, pure_bind]
  refine leAdd_bind ($ᵗ BitVec 256 : ProbComp (BitVec 256)) fun kr _ =>
    leAdd_bind ($ᵗ BitVec 256 : ProbComp (BitVec 256)) fun kc _ => ?_
  by_cases htH0 : ((⟨false, some (l - 1), t⟩ : Mode).tL.isSome &&
      0 = (⟨false, some (l - 1), t⟩ : Mode).tH) = true
  · simp only [rootLFixed, htStar_lt, htStar_ne, htH0, ↓reduceIte, StateT.run_bind, simulateQ_bind,
      simulateQ_lImpl_run_lift_sampleT, StateT.run_pure, simulateQ_pure, regSessOf, bind_assoc,
      pure_bind]
    exact leAdd_bind ($ᵗ Pt : ProbComp Pt) fun _ _ =>
      hstep _ _ _ _ (dir2Sync_init_state C Dh encT idOf qep t k_fs ht2 kc b_fs _ _ tbl htbl0)
  · simp only [rootLFixed, htStar_lt, htStar_ne, htH0, Bool.false_eq_true, ↓reduceIte,
      StateT.run_pure, simulateQ_pure, regSessOf, pure_bind]
    exact hstep _ _ _ _ (dir2Sync_init_state C Dh encT idOf qep t k_fs ht2 kc b_fs _ _ tbl htbl0)

private theorem dir2_vR_not_inr_at_t {C encT idOf qep t k_fs phase1 ss0 rs0 esL esM tblM tblL}
    (ht2 : 2 ≤ t) (hl : l = t - 1) (hs : Dir2Sync (Pt := Pt) (ℓ := ℓ) C encT idOf qep t k_fs phase1 ss0 rs0 esL esM tblM tblL)
    (P : Party) (hcdoom : (⟨true, some (l - 1), t⟩ : Mode).policy.corrDoom esL.g P = false) :
    ((esM.g.st P).vR t = none ∨ ∃ rs, (esM.g.st P).vR t = some (.inl rs)) ∧
    ∀ ep, ((esL.g.st P).vR ep = none ∧ (esM.g.st P).vR ep = none) ∨
      ∃ rs, (esL.g.st P).vR ep = some (rs, none) ∧ (esM.g.st P).vR ep = some (.inl rs) := by
  have hno_star : ∀ sIdx, (esM.g.st P).vR t ≠ some (.inr sIdx) := fun sIdx hvR => by
    by_cases hP : P = Party.receiverOf t
    · subst hP; rcases hs.hvR_star with ⟨_, hM, _⟩ | ⟨_, hge, _, _⟩
      · rw [hM] at hvR; cases hvR
      · rw [hs.htcurL] at hge
        have hc := corrDoom_true_of_ge 0 ⟨true, some (l - 1), t⟩ rfl
          (by simp [lastLeakGuessAdmissible]; omega) esL.g hge
        rw [hc] at hcdoom; cases hcdoom
    · rcases hs.hvR_ne P t (fun h => hP (congrArg Prod.fst h)) with ⟨_, hM⟩ | ⟨_, _, hM⟩ <;>
        (rw [hM] at hvR; cases hvR)
  refine ⟨?_, fun ep => ?_⟩
  · cases hv : (esM.g.st P).vR t with
    | none => exact Or.inl rfl
    | some v =>
      cases v with | inl rs => exact Or.inr ⟨rs, rfl⟩ | inr sIdx => exact False.elim (hno_star sIdx hv)
  · by_cases hPep : (P, ep) = (Party.receiverOf t, t)
    · rcases Prod.mk.inj hPep with ⟨rfl, rfl⟩
      rcases hs.hvR_star with ⟨hL, hM, _⟩ | ⟨_, _, _, hM⟩
      · exact Or.inl ⟨hL, hM⟩
      · exact False.elim (hno_star 0 hM)
    · exact hs.hvR_ne P ep hPep

private theorem dir2Sync_afterCorrShifted {C encT idOf qep t k_fs phase1 ss0 rs0 esL esM tblM tblL}
    (hs : Dir2Sync (Pt := Pt) (ℓ := ℓ) C encT idOf qep t k_fs phase1 ss0 rs0 esL esM tblM tblL) (P : Party) :
    Dir2Sync (Pt := Pt) (ℓ := ℓ) C encT idOf qep t k_fs phase1 ss0 rs0
      { esL with g := afterCorrShifted l esL.g P }
      { esM with g := afterCorrShifted l esM.g P } tblM tblL := by
  have hL : (afterCorrShifted l esL.g P).st = esL.g.st ∧
      (afterCorrShifted l esL.g P).win = esL.g.win ∧ (afterCorrShifted l esL.g P).epoch = esL.g.epoch ∧
      (afterCorrShifted l esL.g P).idx = esL.g.idx ∧ (afterCorrShifted l esL.g P).trans = esL.g.trans := by
    unfold afterCorrShifted GameState.leak; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hM : (afterCorrShifted l esM.g P).st = esM.g.st ∧
      (afterCorrShifted l esM.g P).win = esM.g.win := by
    unfold afterCorrShifted GameState.leak; split_ifs <;> exact ⟨rfl, rfl⟩
  exact ⟨hs.habL, hs.habM, hL.2.1.trans hs.hwinL, hM.2.trans hs.hwinM, hs.hlfM,
    _root_.CryptoGames.SM.Construction.DeliverForge.eraseSt_afterCorrShifted hs.herase l P,
    fun Q => by dsimp; rw [hL.1]; exact hs.hidL Q, fun Q => by dsimp; rw [hM.1]; exact hs.hidM Q,
    fun Q => by dsimp; rw [hL.1, hL.2.2.1]; exact hs.htcurL Q,
    fun Q => by dsimp; rw [hM.1, hL.2.2.1]; exact hs.htcurM Q,
    fun Q => by dsimp; rw [hM.1, hL.1]; exact hs.hγ Q,
    fun Q => by dsimp; rw [hM.1, hL.1]; exact hs.hroot Q,
    fun r hr => hs.htrans_wf r (hL.2.2.2.2 ▸ hr), hs.hinv, hs.hscorr2,
    by dsimp; rw [hL.2.2.2.2]; exact hs.hbk_trans,
    by dsimp; rw [hL.1, hL.2.2.2.1]; exact hs.hbk_count,
    by dsimp; rw [hL.1]; exact hs.hsess_nil, by dsimp; rw [hL.1]; exact hs.hsess_sent,
    hs.hcache_ne, fun Q => by dsimp; rw [hL.1, hM.1]; exact hs.hvS_rel Q,
    fun Q ep hne => by dsimp; rw [hL.1, hM.1]; exact hs.hvR_ne Q ep hne,
    by dsimp; rw [hL.1, hM.1]; exact hs.hvR_star⟩

private theorem dir2_corrE_cases {phase1 : Bool} {ss0 rs0 esL esM tblM tblL}
    (ht2 : 2 ≤ t) (hl : l = t - 1) (hs : Dir2Sync (Pt := Pt) (ℓ := ℓ) C encT idOf qep t k_fs phase1 ss0 rs0 esL esM tblM tblL) (P : Party) :
    (∃ esL', esL'.abort = true ∧ simulateQ lImpl ((corrEShiftedPaper l (d2HkL)
        (⟨true, some (l - 1), t⟩ : Mode).policy P).run esL) = pure (none, esL')) ∨
    (∃ u esL' esM', Dir2Sync (Pt := Pt) (ℓ := ℓ) C encT idOf qep t k_fs phase1 ss0 rs0 esL' esM' tblM tblL ∧
      simulateQ lImpl ((corrEShiftedPaper l (d2HkL)
        (⟨true, some (l - 1), t⟩ : Mode).policy P).run esL) = pure (u, esL') ∧
      ∀ la st0, (simulateQ (d2Imp la) ((corrEShiftedPaper l (d2HkM la)
          (⟨true, some (l - 1), t⟩ : Mode).policy P).run esM)).run st0 = pure ((u, esM'), st0)) ∨
    (∃ u esL' esM' tblM', Dir2Sync (Pt := Pt) (ℓ := ℓ) C encT idOf qep t k_fs false ss0 rs0 esL' esM' tblM' tblL ∧
      simulateQ lImpl ((corrEShiftedPaper l (d2HkL)
        (⟨true, some (l - 1), t⟩ : Mode).policy P).run esL) = pure (u, esL') ∧
      (simulateQ (d2Imp false) ((corrEShiftedPaper l (d2HkM false)
          (⟨true, some (l - 1), t⟩ : Mode).policy P).run esM)).run (fun _ => false, tblM) =
        pure ((u, esM'), (fun _ => false, tblM'))) := by
  have hepoch : esM.g.epoch = esL.g.epoch := congrArg GameState.epoch hs.herase.symm
  have htL : esM.g.tL = esL.g.tL := congrArg GameState.tL hs.herase.symm
  have hchall : esM.g.chall = esL.g.chall := congrArg GameState.chall hs.herase.symm
  have hleaks : esM.g.leaks = esL.g.leaks := congrArg GameState.leaks hs.herase.symm
  have hallow_eq : esM.g.corrAllowedPaper P = esL.g.corrAllowedPaper P := by
    simp only [GameState.corrAllowedPaper, hchall]
  by_cases hallow : esL.g.corrAllowedPaper P = true
  · have hdoom_eq :
        ((⟨true, some (l - 1), t⟩ : Mode).policy.leakDoom esM.g (afterCorrShifted l esM.g P) ||
          (⟨true, some (l - 1), t⟩ : Mode).policy.corrDoom esM.g P) =
        ((⟨true, some (l - 1), t⟩ : Mode).policy.leakDoom esL.g (afterCorrShifted l esL.g P) ||
          (⟨true, some (l - 1), t⟩ : Mode).policy.corrDoom esL.g P) := by
      simp only [Policy.leakDoom, Policy.corrDoom, afterCorrShifted, GameState.leak, hepoch, htL,
        hleaks]
    by_cases hdoom : ((⟨true, some (l - 1), t⟩ : Mode).policy.leakDoom esL.g
        (afterCorrShifted l esL.g P) ||
        (⟨true, some (l - 1), t⟩ : Mode).policy.corrDoom esL.g P) = true
    · refine Or.inl ⟨{ esL with abort := true }, rfl, ?_⟩
      unfold corrEShiftedPaper
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hs.habL, hs.hwinL, Bool.false_or,
        hallow, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdoom, abortE, StateT.run_modify,
        StateT.run_pure, simulateQ_pure]
    · have hcdoom : (⟨true, some (l - 1), t⟩ : Mode).policy.corrDoom esL.g P = false := by
        cases h : (⟨true, some (l - 1), t⟩ : Mode).policy.corrDoom esL.g P <;> simp_all
      obtain ⟨hvRt, hvR_all⟩ := dir2_vR_not_inr_at_t l ht2 hl hs P hcdoom
      have hs_ac := dir2Sync_afterCorrShifted l hs P
      have hstL : (afterCorrShifted l esL.g P).st = esL.g.st := by
        unfold afterCorrShifted GameState.leak; split_ifs <;> rfl
      have hrp : ∀ (vS : Option SS256) (vRM : ℕ → Option RS256),
          (∀ ep, vRM ep = ((esL.g.st P).vR ep).map Prod.fst) →
          realParty (esM.g.st P) (esM.g.st P).γ (esM.g.st P).root vS vRM =
          realParty (esL.g.st P) (esL.g.st P).γ (esL.g.st P).root vS
            (fun ep => ((esL.g.st P).vR ep).map Prod.fst) := fun vS vRM hvR => by
        have hcka : (esM.g.st P).curCkaMsg = (esL.g.st P).curCkaMsg := by
          rcases hs.hvS_rel P with ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> exact h
        dsimp only [realParty]
        rw [(hs.hidM P).trans (hs.hidL P).symm, hs.hroot P, hs.hγ P, hcka,
          (hs.htcurM P).trans (hs.htcurL P).symm]
        congr 1; funext ep; exact hvR ep
      have hnon_inr : ∀ (vS : Option SS256),
          (esL.g.st P).vS = vS.map (·, none) → (esM.g.st P).vS = vS.map Sum.inl →
          (∃ u esL' esM', Dir2Sync (Pt := Pt) (ℓ := ℓ) C encT idOf qep t k_fs phase1 ss0 rs0 esL' esM' tblM tblL ∧
            simulateQ lImpl ((corrEShiftedPaper l (d2HkL)
              (⟨true, some (l - 1), t⟩ : Mode).policy P).run esL) = pure (u, esL') ∧
            ∀ la st0, (simulateQ (d2Imp la) ((corrEShiftedPaper l (d2HkM la)
                (⟨true, some (l - 1), t⟩ : Mode).policy P).run esM)).run st0 =
              pure ((u, esM'), st0)) := fun vS hvSL hvSM => by
        refine ⟨some (realParty (esL.g.st P) (esL.g.st P).γ (esL.g.st P).root vS
            (fun ep => ((esL.g.st P).vR ep).map Prod.fst)), _, _, hs_ac, ?_, fun la st0 => ?_⟩
        · rcases vS with _ | ss <;> (
             dsimp only [Option.map] at hvSL
             simp only [corrEShiftedPaper, StateT.run_bind, StateT.run_get, pure_bind, hs.habL,
               hs.hwinL, Bool.false_or, hallow, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
               hdoom, liftH_run_eq, dir2HkL, hooksLocalFixed, hvSL, StateT.run_modify,
               StateT.run_pure, simulateQ_pure]; simp [Option.map])
        · rcases vS with _ | ss <;> (
             dsimp only [Option.map] at hvSM
             rcases hvRt with hvRt | ⟨_, hvRt⟩ <;>
              (simp only [corrEShiftedPaper, StateT.run_bind, StateT.run_get, pure_bind, hs.habM,
                 hs.hwinM, Bool.false_or, hallow_eq, hallow, Bool.not_true, Bool.false_eq_true,
                 ↓reduceIte, hdoom_eq, hdoom, liftH_run_eq, dir2HkM, hooksFSMulti, hvSM, hvRt,
                 StateT.run_modify, StateT.run_pure, simulateQ_pure];
               congr 4
               exact hrp _ _ (fun ep => by
                 rcases hvR_all ep with ⟨hL, hM⟩ | ⟨rs, hL, hM⟩ <;> simp [hL, hM])))
      rcases hs.hvS_rel P with ⟨hvSL, hvSM, _, _⟩ | ⟨ss, hvSL, hvSM, _, _⟩ |
          ⟨ht_le, _, _, hvSL, hvSM, _⟩
      · exact Or.inr (Or.inl (hnon_inr none hvSL hvSM))
      · exact Or.inr (Or.inl (hnon_inr (some ss) hvSL hvSM))
      · have hinv2 : ActiveSessInv C ℓ encT idOf false k_fs ss0 rs0 ((esM.h.book 0).getD {}) (tblM 0) (tblL 0) :=
          match phase1, hs.hinv with
          | false, h => h | true, h => activeSessInv_to_phase2 C ℓ encT idOf h
        obtain ⟨sM', hcorr_step, hinv'⟩ := activeSessInv_corruptSender C ℓ encT idOf hinv2
        have hrun_corr := liftFSMulti_corruptSender_eval C encT idOf 0 esM.h tblM hcorr_step
        let bk_c : FSMultiBook Pt Ct32 := { ((esM.h.book 0).getD {}) with sCorr := true }
        let h_c : HSM Pt := { esM.h with book := Function.update esM.h.book 0 (some bk_c) }
        refine Or.inr (Or.inr ⟨some (realParty (esL.g.st P) (esL.g.st P).γ (esL.g.st P).root
            (some ss0) (fun ep => ((esL.g.st P).vR ep).map Prod.fst)),
          { esL with g := afterCorrShifted l esL.g P },
          { esM with g := afterCorrShifted l esM.g P, h := h_c },
          Function.update tblM 0 sM', ?_, ?_, ?_⟩)
        · exact { hs_ac with
            hinv := by simpa [h_c, bk_c, Function.update_self] using hinv'
            hscorr2 := fun _ => by simp [h_c, bk_c, Function.update_self]
            hbk_trans := by simpa [h_c, bk_c, Function.update_self] using hs_ac.hbk_trans
            hbk_count := by simpa [h_c, bk_c, Function.update_self] using hs_ac.hbk_count
            hsess_nil := fun hnot => False.elim (hnot (by simpa [hstL] using ht_le)) }
        · simp only [corrEShiftedPaper, StateT.run_bind, StateT.run_get, pure_bind, hs.habL,
            hs.hwinL, Bool.false_or, hallow, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdoom,
            liftH_run_eq, dir2HkL, hooksLocalFixed, hvSL, StateT.run_modify, StateT.run_pure,
            simulateQ_pure]; simp [Option.map]
        · rcases hvRt with hvRt | ⟨_, hvRt⟩ <;>
            (simp only [corrEShiftedPaper, StateT.run_bind, StateT.run_get, pure_bind, hs.habM,
              hs.hwinM, Bool.false_or, hallow_eq, hallow, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte, hdoom_eq, hdoom, liftH_run_eq, dir2HkM, hooksFSMulti, hvSM, hvRt,
              StateT.run_modify, StateT.run_pure, simulateQ_bind, simulateQ_pure, bind_assoc,
              hrun_corr];
             congr 4
             exact hrp (some ss0) _ (fun ep => by
               rcases hvR_all ep with ⟨hL, hM⟩ | ⟨rs, hL, hM⟩ <;> simp [hL, hM]))
  · have hallow_f : esL.g.corrAllowedPaper P = false := Bool.eq_false_iff.mpr hallow
    exact Or.inr (Or.inl ⟨none, esL, esM, hs,
      by simp [corrEShiftedPaper, hs.habL, hs.hwinL, hallow_f],
      fun _ _ => by simp [corrEShiftedPaper, hs.habM, hs.hwinM, hallow_eq, hallow_f]⟩)

private theorem dir2_fsTrans_idx_eq {C encT idOf phase1 k_fs ss0 rs0 bk sM sL}
    (hinv : ActiveSessInv (Pt := Pt) C ℓ encT idOf phase1 k_fs ss0 rs0 bk sM sL)
    {x : ℕ × Header Pt × Ct32} (hx : x ∈ bk.fsTrans) : x.1 = x.2.2.1 := by
  rcases hinv with ⟨_, hinv⟩; rw [hinv.bk_trans] at hx
  rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
  exact (congrArg Prod.fst (hinv.syncRM.wf_state.inTransit_valid r hr).2.2).symm

private theorem dir2_matched_of_inTransit_some {C encT idOf qep t k_fs phase1 ss0 rs0 esL esM tblM tblL}
    (hs : Dir2Sync (Pt := Pt) (ℓ := ℓ) C encT idOf qep t k_fs phase1 ss0 rs0 esL esM tblM tblL)
    {c : Header Pt × Ct32} {r : Record (MsgPt ℓ) (Header Pt × Ct32)}
    (hin : esL.g.inTransit (Party.senderOf t) c = some r) (hct : c.1.1 = t) :
    ∃ mEntry, ((esM.h.book 0).getD {}).fsTrans.find? (fun x => x.2 == (c.1, c.2)) = some mEntry ∧
      mEntry.1 = r.pos.idx ∧ r.pos.epoch = t ∧ r.pos.sender = Party.senderOf t := by
  obtain ⟨hr_mem, hr_snd, hr_ct⟩ := inTransit_mem_trans hin
  have hr_ep : r.pos.epoch = t := by rw [← (hs.htrans_wf r hr_mem).1, hr_ct, hct]
  have hx_mem : (r.pos.idx, c.1, c.2) ∈ ((esM.h.book 0).getD {}).fsTrans := by
    rw [hs.hbk_trans]
    exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr_mem, by simp [hr_ep]⟩, by rw [hr_ct]⟩
  cases hfind : ((esM.h.book 0).getD {}).fsTrans.find? (fun x => x.2 == (c.1, c.2)) with
  | none =>
    have hfalse := List.find?_eq_none.mp hfind _ hx_mem
    rw [(hdr_ct_beq_iff (c.1, c.2) (c.1, c.2)).mpr rfl] at hfalse; simp at hfalse
  | some mEntry =>
    have hm_eq : mEntry.2 = (c.1, c.2) := (hdr_ct_beq_iff _ _).mp
      (List.find?_some (p := fun x : ℕ × Header Pt × Ct32 => x.2 == (c.1, c.2)) hfind)
    refine ⟨mEntry, rfl, ?_, hr_ep, hr_snd⟩
    rw [dir2_fsTrans_idx_eq hs.hinv (List.mem_of_find?_eq_some hfind), hm_eq]
    exact (dir2_fsTrans_idx_eq hs.hinv hx_mem).symm

private theorem dir2_matched_of_inTransit_none {C encT idOf qep t k_fs phase1 ss0 rs0 esL esM tblM tblL}
    (hs : Dir2Sync (Pt := Pt) (ℓ := ℓ) C encT idOf qep t k_fs phase1 ss0 rs0 esL esM tblM tblL)
    {c : Header Pt × Ct32} (hin : esL.g.inTransit (Party.senderOf t) c = none) :
    ((esM.h.book 0).getD {}).fsTrans.find? (fun x => x.2 == (c.1, c.2)) = none := by
  cases hfind : ((esM.h.book 0).getD {}).fsTrans.find? (fun x => x.2 == (c.1, c.2)) with
  | none => rfl
  | some mEntry =>
    exfalso
    have hm_mem := List.mem_of_find?_eq_some hfind
    have hm_eq : mEntry.2 = (c.1, c.2) := (hdr_ct_beq_iff _ _).mp
      (List.find?_some (p := fun x : ℕ × Header Pt × Ct32 => x.2 == (c.1, c.2)) hfind)
    rw [hs.hbk_trans] at hm_mem
    rcases List.mem_map.mp hm_mem with ⟨r, hr_filt, hr_m⟩
    obtain ⟨hr_mem, hr_ep_b⟩ := List.mem_filter.mp hr_filt
    have hr_snd : r.pos.sender = Party.senderOf t := by
      rw [(hs.htrans_wf r hr_mem).2, beq_iff_eq.mp hr_ep_b]
    have hr_ct : r.ct = c := by
      have h2 := (congrArg Prod.snd hr_m).trans hm_eq
      exact Prod.ext (congrArg Prod.fst h2) (congrArg Prod.snd h2)
    unfold GameState.inTransit at hin
    have hnone := List.find?_eq_none.mp hin r hr_mem; simp [hr_snd, hr_ct] at hnone

private theorem dir2Sync_accept_ne {C encT idOf qep t k_fs phase1 ss0 rs0 esL esM tblM tblL}
    (hs : Dir2Sync (Pt := Pt) (ℓ := ℓ) C encT idOf qep t k_fs phase1 ss0 rs0 esL esM tblM tblL)
    (P : Party) (ep i' : ℕ) (hsends_f : P.sendsIn ep = false)
    (hep_le : ep ≤ (esL.g.st P).tcur + 1) (hPep : (P, ep) ≠ (Party.receiverOf t, t))
    (γ' : DDHSt Pt) (σ' : BitVec 256) (rs' : RS256) (hL' : HSL Pt)
    (hL_sess : hL'.sessions = esL.h.sessions) (hL_cache : hL'.cache = esL.h.cache) :
    let stL' : VPL Pt :=
      { esL.g.st P with
        tcur := max (esL.g.st P).tcur ep, γ := γ', root := σ',
        vR := Function.update (esL.g.st P).vR ep (some (rs', none)) }
    let stM' : VPM Pt :=
      { esM.g.st P with
        tcur := max (esM.g.st P).tcur ep, γ := γ', root := σ',
        vR := Function.update (esM.g.st P).vR ep (some (.inl rs')) }
    Dir2Sync (Pt := Pt) (ℓ := ℓ) C encT idOf qep t k_fs phase1 ss0 rs0
      { esL with g := esL.g.accept P stL' ⟨P.other, ep, i'⟩, h := hL' }
      { esM with g := esM.g.accept P stM' ⟨P.other, ep, i'⟩ } tblM tblL := by
  intro stL' stM'
  have hep_ne_t : ep ≠ t := fun h =>
    hPep (by subst h; simp [party_eq_receiverOf_of_sendsIn_false P ep hsends_f])
  have htcur_eq := (hs.htcurM P).trans (hs.htcurL P).symm
  have htcur_s : t ≤ ((esL.g.accept P stL' ⟨P.other, ep, i'⟩).st (Party.senderOf t)).tcur ↔
      t ≤ (esL.g.st (Party.senderOf t)).tcur := by
    simp only [GameState.accept, GameState.delete]
    by_cases hPs : Party.senderOf t = P
    · subst hPs; simp only [Function.update_self, stL']; omega
    · simp only [Function.update_of_ne hPs]
  refine ⟨hs.habL, hs.habM, hs.hwinL, hs.hwinM, hs.hlfM, eraseSt_accept hs.herase P stL' stM' _,
    fun Q => by simp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P <;>
      simp [hQ, stL', hs.hidL, Function.update_of_ne],
    fun Q => by simp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P <;>
      simp [hQ, stM', hs.hidM, Function.update_of_ne],
    fun Q => by simp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P <;>
      simp [hQ, stL', hs.htcurL, Function.update_of_ne],
    fun Q => by simp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P <;>
      simp [hQ, stM', htcur_eq, hs.htcurL, hs.htcurM, Function.update_of_ne],
    fun Q => by simp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P <;>
      simp [hQ, stL', stM', hs.hγ, Function.update_of_ne],
    fun Q => by simp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P <;>
      simp [hQ, stL', stM', hs.hroot, Function.update_of_ne],
    fun r hr => hs.htrans_wf r
      (by simp only [GameState.accept, GameState.delete, List.mem_filter] at hr; exact hr.1),
    hs.hinv, hs.hscorr2,
    by dsimp only; rw [GameState.accept, GameState.delete]; dsimp only
       rw [filter_delete_pos_ne _ _ t hep_ne_t.symm]; exact hs.hbk_trans,
    fun heq => by
      simp only [GameState.accept, GameState.delete] at heq ⊢
      by_cases hPs : Party.senderOf t = P
      · subst hPs; simp only [Function.update_self, stL'] at heq; exact hs.hbk_count (by omega)
      · simp only [Function.update_of_ne hPs] at heq; exact hs.hbk_count heq,
    fun hnot => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hs.hsess_nil (mt htcur_s.mpr hnot)
      exact ⟨hL_sess.trans h1, h2, by rw [hL_cache]; exact h3, h4, h5, h6, h7, h8⟩,
    fun hge => by
      obtain ⟨hq, Tc, σc, km, hcL, hcM⟩ := hs.hsess_sent (htcur_s.mp hge)
      exact ⟨hq, Tc, σc, km, by dsimp; rw [hL_cache]; exact hcL, hcM⟩,
    fun ep' hne => by dsimp; rw [hL_cache]; exact hs.hcache_ne ep' hne,
    fun Q => by
      simp only [GameState.accept, GameState.delete]
      by_cases hQ : Q = P
      · subst hQ; simp only [Function.update_self, stL', stM']
        rcases hs.hvS_rel Q with ⟨hL, hM, hnot, hc⟩ | ⟨ss, hL, hM, hnot, hc⟩ |
            ⟨ht_le, hQs, hcur_or, hL, hM, hc⟩
        · exact Or.inl ⟨hL, hM, fun ⟨hQs, hm⟩ => hnot ⟨hQs, by omega⟩, hc⟩
        · exact Or.inr (Or.inl ⟨ss, hL, hM, fun ⟨hQs, hm⟩ => hnot ⟨hQs, by omega⟩, hc⟩)
        · refine Or.inr (Or.inr ⟨by subst hQs; simp; omega, hQs, ?_, hL, hM, hc⟩)
          by_cases hle : ep ≤ (esL.g.st Q).tcur
          · rw [Nat.max_eq_left hle]; exact hcur_or
          · rw [Nat.max_eq_right (by omega)]; exact Or.inr hsends_f
      · simp only [Function.update_of_ne hQ]
        rcases hs.hvS_rel Q with h1 | h2 | ⟨ht_le, hQs, hrest⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨by simpa [GameState.accept, GameState.delete] using htcur_s.mpr ht_le,
            hQs, hrest⟩),
    fun Q ep' hne => by
      simp only [GameState.accept, GameState.delete]
      by_cases hQ : Q = P
      · subst hQ; simp only [Function.update_self, stL', stM']
        by_cases hep' : ep' = ep
        · subst hep'; exact Or.inr ⟨rs', by simp, by simp⟩
        · simp only [Function.update_of_ne hep']; exact hs.hvR_ne Q ep' hne
      · simp only [Function.update_of_ne hQ]; exact hs.hvR_ne Q ep' hne, ?_⟩
  simp only [GameState.accept, GameState.delete]
  by_cases hPr : Party.receiverOf t = P
  · subst hPr; simp only [Function.update_self, stL', stM', Function.update_of_ne hep_ne_t.symm]
    rcases hs.hvR_star with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr ⟨by simpa [GameState.accept, GameState.delete] using htcur_s.mpr h1, by omega, h3, h4⟩
  · simp only [Function.update_of_ne hPr]
    rcases hs.hvR_star with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr ⟨by simpa [GameState.accept, GameState.delete] using htcur_s.mpr h1, h2, h3, h4⟩

private theorem dir2Sync_accept_at_t {C encT idOf qep t k_fs phase1 ss0 rs0 rs' esL esM tblM tblL
    sM' sL'} (hs : Dir2Sync (Pt := Pt) (ℓ := ℓ) C encT idOf qep t k_fs phase1 ss0 rs0 esL esM tblM tblL)
    (ht_sent : t ≤ (esL.g.st (Party.senderOf t)).tcur)
    (γ' : DDHSt Pt) (σ' : BitVec 256) (drop : ℕ) (hinv' : ActiveSessInv C ℓ encT idOf phase1 k_fs ss0 rs'
      { ((esM.h.book 0).getD {}) with
        fsTrans := ((esM.h.book 0).getD {}).fsTrans.filter (·.1 != drop) } sM' sL') :
    let P := Party.receiverOf t
    let stL' : VPL Pt :=
      { esL.g.st P with
        tcur := max (esL.g.st P).tcur t, γ := γ', root := σ',
        vR := Function.update (esL.g.st P).vR t (some (rs', some 0)) }
    let stM' : VPM Pt :=
      { esM.g.st P with
        tcur := max (esM.g.st P).tcur t, γ := γ', root := σ',
        vR := Function.update (esM.g.st P).vR t (some (.inr 0)) }
    let bk' : FSMultiBook Pt Ct32 :=
      { ((esM.h.book 0).getD {}) with
        fsTrans := ((esM.h.book 0).getD {}).fsTrans.filter (·.1 != drop) }
    Dir2Sync (Pt := Pt) (ℓ := ℓ) C encT idOf qep t k_fs phase1 ss0 rs'
      { esL with g := esL.g.accept P stL' ⟨Party.senderOf t, t, drop⟩,
                 h := { esL.h with lastIdx := some 0 } }
      { esM with g := esM.g.accept P stM' ⟨Party.senderOf t, t, drop⟩,
                 h := { esM.h with book := Function.update esM.h.book 0 (some bk') } }
      (Function.update tblM 0 sM') (Function.update tblL 0 sL') := by
  intro P stL' stM' bk'
  have hPs_ne : Party.senderOf t ≠ P := by
    dsimp [P, Party.receiverOf, Party.other]; cases Party.senderOf t <;> decide
  have htcur_eq := (hs.htcurM P).trans (hs.htcurL P).symm
  exact ⟨hs.habL, hs.habM, hs.hwinL, hs.hwinM, hs.hlfM, eraseSt_accept hs.herase P stL' stM' _,
    fun Q => by simp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P <;>
      simp [hQ, stL', hs.hidL, Function.update_of_ne],
    fun Q => by simp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P <;>
      simp [hQ, stM', hs.hidM, Function.update_of_ne],
    fun Q => by simp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P <;>
      simp [hQ, stL', hs.htcurL, Function.update_of_ne],
    fun Q => by simp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P <;>
      simp [hQ, stM', htcur_eq, hs.htcurL, hs.htcurM, Function.update_of_ne],
    fun Q => by simp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P <;>
      simp [hQ, stL', stM', hs.hγ, Function.update_of_ne],
    fun Q => by simp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P <;>
      simp [hQ, stL', stM', hs.hroot, Function.update_of_ne],
    fun r hr => hs.htrans_wf r
      (by simp only [GameState.accept, GameState.delete, List.mem_filter] at hr; exact hr.1),
    by simpa [bk', Function.update_self] using hinv',
    fun hp => by dsimp [bk']; rw [Function.update_self]; exact hs.hscorr2 hp,
    by dsimp only [bk']; rw [Function.update_self, Option.getD_some, hs.hbk_trans]
       simp only [GameState.accept, GameState.delete]
       exact (filter_map_delete_pos esL.g.trans ⟨Party.senderOf t, t, drop⟩ t rfl
         (fun r hr hep => by rw [(hs.htrans_wf r hr).2, hep])).symm,
    fun heq => by
      simp only [GameState.accept, GameState.delete, Function.update_of_ne hPs_ne] at heq
      dsimp [bk']; rw [Function.update_self]; exact hs.hbk_count heq,
    fun hnot => by
      simp only [GameState.accept, GameState.delete, Function.update_of_ne hPs_ne] at hnot
      exact absurd ht_sent hnot,
    fun _ => hs.hsess_sent ht_sent, hs.hcache_ne,
    fun Q => by
      simp only [GameState.accept, GameState.delete]
      by_cases hQ : Q = P
      · subst hQ; simp only [Function.update_self, stL', stM']
        rcases hs.hvS_rel P with ⟨hL, hM, _, hc⟩ | ⟨ss, hL, hM, _, hc⟩ | ⟨_, hPs_eq, _⟩
        · exact Or.inl ⟨hL, hM, fun ⟨h1, _⟩ => hPs_ne h1.symm, hc⟩
        · exact Or.inr (Or.inl ⟨ss, hL, hM, fun ⟨h1, _⟩ => hPs_ne h1.symm, hc⟩)
        · exact absurd hPs_eq.symm hPs_ne
      · simp only [Function.update_of_ne hQ, Function.update_of_ne hPs_ne]; exact hs.hvS_rel Q,
    fun Q ep' hne => by
      simp only [GameState.accept, GameState.delete]
      by_cases hQ : Q = P
      · subst hQ; simp only [Function.update_self, stL', stM']
        have hep' : ep' ≠ t := fun h => hne (by subst h; rfl)
        simp only [Function.update_of_ne hep']; exact hs.hvR_ne P ep' hne
      · simp only [Function.update_of_ne hQ]; exact hs.hvR_ne Q ep' hne,
    by simp only [GameState.accept, GameState.delete, Function.update_of_ne hPs_ne]
       exact Or.inr ⟨ht_sent, by simp [P, stL'], by simp [P, stL'], by simp [P, stM']⟩⟩

private theorem dir2Sync_record_ne {C encT idOf qep t k_fs phase1 ss0 rs0 esL esM tblM tblL}
    (hs : Dir2Sync (Pt := Pt) (ℓ := ℓ) C encT idOf qep t k_fs phase1 ss0 rs0 esL esM tblM tblL) {s₁L : CtxL Pt ℓ} {s₁M : CtxM Pt ℓ}
    (P : Party) (hs₁_er : eraseSt s₁L = eraseSt s₁M)
    (hs₁_stL : s₁L.st = esL.g.st) (hs₁_stM : s₁M.st = esM.g.st)
    (hs₁_winL : s₁L.win = esL.g.win) (hs₁_winM : s₁M.win = esM.g.win) (hs₁_tr : s₁L.trans = esL.g.trans)
    (hs₁_other : ∀ Q, Q ≠ P → s₁L.epoch Q = esL.g.epoch Q ∧ s₁L.idx Q = esL.g.idx Q)
    (hep_ge : esL.g.epoch P ≤ s₁L.epoch P) (hep_le : s₁L.epoch P ≤ esL.g.epoch P + 1)
    (hP_sends : P = Party.senderOf (s₁L.epoch P)) (hep_ne_t : s₁L.epoch P ≠ t)
    (γ' : DDHSt Pt) (T' : Option Pt) (σ' : BitVec 256)
    (vSL : Option (SS256 × Option ℕ)) (vSM : Option (SS256 ⊕ ℕ))
    (hvS_new : (vSL = none ∧ vSM = none) ∨ ∃ ss, vSL = some (ss, none) ∧ vSM = some (.inl ss))
    (m : MsgPt ℓ) (e : Ct32) (hL' : HSL Pt) (hM' : HSM Pt)
    (hh_sess : hL'.sessions = esL.h.sessions ∧ hM'.sessions = esM.h.sessions)
    (hh_book : hM'.book = esM.h.book ∧ hM'.lfWin = esM.h.lfWin)
    (hh_cache_t : hL'.cache t = esL.h.cache t ∧ hM'.cache t = esM.h.cache t)
    (hh_cache_ne : ∀ ep', ep' ≠ t → (hL'.cache ep' = none ∧ hM'.cache ep' = none) ∨
      ∃ Tc σc k, hL'.cache ep' = some (Tc, σc, k, none) ∧ hM'.cache ep' = some (Tc, σc, k, none)) :
    let stL' : VPL Pt :=
      { esL.g.st P with tcur := s₁L.epoch P, γ := γ', curCkaMsg := T', root := σ', vS := vSL }
    let stM' : VPM Pt :=
      { esM.g.st P with tcur := s₁L.epoch P, γ := γ', curCkaMsg := T', root := σ', vS := vSM }
    let recL : Record (MsgPt ℓ) (Header Pt × Ct32) :=
      ⟨⟨P, s₁L.epoch P, s₁L.idx P + 1⟩, m, (s₁L.epoch P, T'), e⟩
    let recM : Record (MsgPt ℓ) (Header Pt × Ct32) :=
      ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, (s₁L.epoch P, T'), e⟩
    Dir2Sync (Pt := Pt) (ℓ := ℓ) C encT idOf qep t k_fs phase1 ss0 rs0
      { esL with g := s₁L.record 2 P stL' recL false, h := hL' }
      { esM with g := s₁M.record 2 P stM' recM false, h := hM' } tblM tblL := by
  intro stL' stM' recL recM
  have hs₁_ep : s₁M.epoch = s₁L.epoch := congrArg GameState.epoch hs₁_er.symm
  have hs₁_idx : s₁M.idx = s₁L.idx := congrArg GameState.idx hs₁_er.symm
  have hrec_eq : recM = recL := by dsimp [recL, recM]; rw [hs₁_ep, hs₁_idx]
  have htcur_s : t ≤ ((s₁L.record 2 P stL' recL false).st (Party.senderOf t)).tcur ↔
      t ≤ (esL.g.st (Party.senderOf t)).tcur := by
    simp only [GameState.record, hs₁_stL]
    by_cases hPs : Party.senderOf t = P
    · subst hPs; simp only [Function.update_self, stL', hs.htcurL]; omega
    · simp only [Function.update_of_ne hPs]
  have htcur_mono : ∀ Q, (esL.g.st Q).tcur ≤ ((s₁L.record 2 P stL' recL false).st Q).tcur :=
    fun Q => by
      simp only [GameState.record, hs₁_stL]
      by_cases hQ : Q = P
      · subst hQ; simp only [Function.update_self, stL', hs.htcurL]; exact hep_ge
      · simp only [Function.update_of_ne hQ]; exact le_rfl
  exact ⟨hs.habL, hs.habM, by simp [GameState.record, hs₁_winL, hs.hwinL],
    by simp [GameState.record, hs₁_winM, hs.hwinM],
    by dsimp; rw [hh_book.2]; exact hs.hlfM,
    hrec_eq ▸ eraseSt_record hs₁_er 2 P stL' stM' recL false,
    fun Q => by simp only [GameState.record, hs₁_stL]; by_cases hQ : Q = P <;>
      simp [hQ, stL', hs.hidL, Function.update_of_ne],
    fun Q => by simp only [GameState.record, hs₁_stM]; by_cases hQ : Q = P <;>
      simp [hQ, stM', hs.hidM, Function.update_of_ne],
    fun Q => by simp only [GameState.record, hs₁_stL]; by_cases hQ : Q = P <;>
      simp [hQ, stL', hs.htcurL, hs₁_other, Function.update_of_ne],
    fun Q => by simp only [GameState.record, hs₁_stM]; by_cases hQ : Q = P <;>
      simp [hQ, stM', hs.htcurM, hs₁_other, Function.update_of_ne],
    fun Q => by simp only [GameState.record, hs₁_stL, hs₁_stM]; by_cases hQ : Q = P <;>
      simp [hQ, stL', stM', hs.hγ, Function.update_of_ne],
    fun Q => by simp only [GameState.record, hs₁_stL, hs₁_stM]; by_cases hQ : Q = P <;>
      simp [hQ, stL', stM', hs.hroot, Function.update_of_ne],
    fun r hr => by
      rcases (by simpa [GameState.record, hs₁_tr] using hr) with rfl | hr
      · exact ⟨rfl, hP_sends⟩
      · exact hs.htrans_wf r hr,
    by dsimp; rw [hh_book.1]; exact hs.hinv, by dsimp; rw [hh_book.1]; exact hs.hscorr2,
    by dsimp; rw [hh_book.1]
       have hbeq : (recL.pos.epoch == t) = false := beq_false_of_ne hep_ne_t
       simp only [GameState.record, hs₁_tr, List.filter_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
       exact hs.hbk_trans,
    fun htcur => by
      dsimp; rw [hh_book.1]; simp only [GameState.record, hs₁_stL] at htcur ⊢
      by_cases hPs : Party.senderOf t = P
      · subst hPs; simp only [Function.update_self, stL'] at htcur; exact absurd htcur hep_ne_t
      · simp only [Function.update_of_ne hPs] at htcur ⊢
        rw [(hs₁_other _ hPs).2]; exact hs.hbk_count htcur,
    fun hnot => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hs.hsess_nil (mt htcur_s.mpr hnot)
      exact ⟨hh_sess.1.trans h1, hh_sess.2.trans h2, hh_cache_t.1.trans h3, hh_cache_t.2.trans h4,
        (congrFun hh_book.1 0).trans h5, h6, h7, h8⟩,
    fun hle => by
      obtain ⟨hq, Tc, σc, km, hcL, hcM⟩ := hs.hsess_sent (htcur_s.mp hle)
      exact ⟨hq, Tc, σc, km, hh_cache_t.1.trans hcL, hh_cache_t.2.trans hcM⟩,
    hh_cache_ne,
    fun Q => by
      by_cases hQ : Q = P
      · subst Q; simp only [GameState.record, hs₁_stL, hs₁_stM, Function.update_self]
        rcases hvS_new with ⟨hL0, hM0⟩ | ⟨ss, hL0, hM0⟩
        · exact Or.inl ⟨hL0, hM0, fun h => hep_ne_t h.2, rfl⟩
        · exact Or.inr (Or.inl ⟨ss, hL0, hM0, fun h => hep_ne_t h.2, rfl⟩)
      · simp only [GameState.record, hs₁_stL, hs₁_stM, Function.update_of_ne hQ]
        rcases hs.hvS_rel Q with h1 | h2 | ⟨h1, hrest⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨by simpa [GameState.record, hs₁_stL] using htcur_s.mpr h1, hrest⟩),
    fun Q ep' hne => by
      simp only [GameState.record, hs₁_stL, hs₁_stM]
      by_cases hQ : Q = P
      · subst Q; simpa [stL', stM'] using hs.hvR_ne P ep' hne
      · simpa [Function.update_of_ne hQ] using hs.hvR_ne Q ep' hne,
    by
      have hvL : ((s₁L.record 2 P stL' recL false).st (Party.receiverOf t)).vR t =
          (esL.g.st (Party.receiverOf t)).vR t := by
        simp only [GameState.record, hs₁_stL]; by_cases hPs : Party.receiverOf t = P
        · rw [hPs, Function.update_self]
        · rw [Function.update_of_ne hPs]
      have hvM : ((s₁M.record 2 P stM' recM false).st (Party.receiverOf t)).vR t =
          (esM.g.st (Party.receiverOf t)).vR t := by
        simp only [GameState.record, hs₁_stM]; by_cases hPs : Party.receiverOf t = P
        · rw [hPs, Function.update_self]
        · rw [Function.update_of_ne hPs]
      rcases hs.hvR_star with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
      · exact Or.inl ⟨hvL.trans h1, hvM.trans h2, h3⟩
      · exact Or.inr ⟨le_trans h1 (htcur_mono _), le_trans h2 (htcur_mono _),
          hvL.trans h3, hvM.trans h4⟩⟩

private theorem dir2Sync_record_at_t {C encT idOf qep t k_fs phase1 phase1' ss0 ss0' rs0 esL esM
    tblM tblL tblM' tblL'} (hs : Dir2Sync (Pt := Pt) (ℓ := ℓ) C encT idOf qep t k_fs phase1 ss0 rs0 esL esM tblM tblL)
    {s₁L : CtxL Pt ℓ} {s₁M : CtxM Pt ℓ}
    (P : Party) (hs₁_er : eraseSt s₁L = eraseSt s₁M)
    (hs₁_stL : s₁L.st = esL.g.st) (hs₁_stM : s₁M.st = esM.g.st)
    (hs₁_winL : s₁L.win = esL.g.win) (hs₁_winM : s₁M.win = esM.g.win) (hs₁_tr : s₁L.trans = esL.g.trans)
    (hs₁_other : ∀ Q, Q ≠ P → s₁L.epoch Q = esL.g.epoch Q ∧ s₁L.idx Q = esL.g.idx Q)
    (hep_ge : esL.g.epoch P ≤ s₁L.epoch P) (hP_sends : P = Party.senderOf t)
    (hep_eq_t : s₁L.epoch P = t) (ht_le_qep : t ≤ qep)
    (γ' : DDHSt Pt) (T' : Option Pt) (σ' : BitVec 256) (m : MsgPt ℓ) (e : Ct32)
    (hL' : HSL Pt) (hM' : HSM Pt) (bk' : FSMultiBook Pt Ct32)
    (hbk_eq : hM'.book 0 = some bk') (hlf_eq : hM'.lfWin = false)
    (hh_cache_t : ∃ Tc σc km, hL'.cache t = some (Tc, σc, k_fs, some 0) ∧
      hM'.cache t = some (Tc, σc, km, some 0))
    (hh_cache_ne : ∀ ep', ep' ≠ t → (hL'.cache ep' = none ∧ hM'.cache ep' = none) ∨
      ∃ Tc σc k, hL'.cache ep' = some (Tc, σc, k, none) ∧ hM'.cache ep' = some (Tc, σc, k, none))
    (hinv' : ActiveSessInv C ℓ encT idOf phase1' k_fs ss0' rs0 bk' (tblM' 0) (tblL' 0))
    (hscorr2' : phase1' = false → bk'.sCorr = true) (hbk_cnt' : bk'.fsCount = s₁L.idx P + 1)
    (hbk_tr' : bk'.fsTrans = (s₁L.idx P + 1, (t, T'), e) :: ((esM.h.book 0).getD {}).fsTrans) :
    let stL' : VPL Pt :=
      { esL.g.st P with tcur := t, γ := γ', curCkaMsg := T', root := σ', vS := some (ss0', some 0) }
    let stM' : VPM Pt :=
      { esM.g.st P with tcur := t, γ := γ', curCkaMsg := T', root := σ', vS := some (.inr 0) }
    let recL : Record (MsgPt ℓ) (Header Pt × Ct32) := ⟨⟨P, s₁L.epoch P, s₁L.idx P + 1⟩, m, (t, T'), e⟩
    let recM : Record (MsgPt ℓ) (Header Pt × Ct32) := ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, (t, T'), e⟩
    Dir2Sync (Pt := Pt) (ℓ := ℓ) C encT idOf qep t k_fs phase1' ss0' rs0
      { esL with g := s₁L.record 2 P stL' recL false, h := hL' }
      { esM with g := s₁M.record 2 P stM' recM false, h := hM' } tblM' tblL' := by
  intro stL' stM' recL recM
  have hs₁_ep : s₁M.epoch = s₁L.epoch := congrArg GameState.epoch hs₁_er.symm
  have hs₁_idx : s₁M.idx = s₁L.idx := congrArg GameState.idx hs₁_er.symm
  have hrec_eq : recM = recL := by dsimp [recL, recM]; rw [hs₁_ep, hs₁_idx]
  have hbk_getD : (hM'.book 0).getD {} = bk' := by simp [hbk_eq]
  have htcur_s : ((s₁L.record 2 P stL' recL false).st (Party.senderOf t)).tcur = t := by
    simp [GameState.record, hs₁_stL, ← hP_sends, stL']
  have htcur_mono : ∀ Q, (esL.g.st Q).tcur ≤ ((s₁L.record 2 P stL' recL false).st Q).tcur :=
    fun Q => by
      simp only [GameState.record, hs₁_stL]
      by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self, stL', hs.htcurL, ← hep_eq_t]; exact hep_ge
      · simp only [Function.update_of_ne hQ]; exact le_rfl
  exact ⟨hs.habL, hs.habM, by simp [GameState.record, hs₁_winL, hs.hwinL],
    by simp [GameState.record, hs₁_winM, hs.hwinM], hlf_eq,
    hrec_eq ▸ eraseSt_record hs₁_er 2 P stL' stM' recL false,
    fun Q => by simp only [GameState.record, hs₁_stL]; by_cases hQ : Q = P <;>
      simp [hQ, stL', hs.hidL, Function.update_of_ne],
    fun Q => by simp only [GameState.record, hs₁_stM]; by_cases hQ : Q = P <;>
      simp [hQ, stM', hs.hidM, Function.update_of_ne],
    fun Q => by simp only [GameState.record, hs₁_stL]; by_cases hQ : Q = P <;>
      simp [hQ, stL', hep_eq_t, hs.htcurL, hs₁_other, Function.update_of_ne],
    fun Q => by simp only [GameState.record, hs₁_stM]; by_cases hQ : Q = P <;>
      simp [hQ, stM', hep_eq_t, hs.htcurM, hs₁_other, Function.update_of_ne],
    fun Q => by simp only [GameState.record, hs₁_stL, hs₁_stM]; by_cases hQ : Q = P <;>
      simp [hQ, stL', stM', hs.hγ, Function.update_of_ne],
    fun Q => by simp only [GameState.record, hs₁_stL, hs₁_stM]; by_cases hQ : Q = P <;>
      simp [hQ, stL', stM', hs.hroot, Function.update_of_ne],
    fun r hr => by
      rcases (by simpa [GameState.record, hs₁_tr] using hr) with rfl | hr
      · exact ⟨hep_eq_t.symm, by dsimp [recL]; rw [hep_eq_t]; exact hP_sends⟩
      · exact hs.htrans_wf r hr,
    by dsimp; rw [hbk_getD]; exact hinv', by dsimp; rw [hbk_getD]; exact hscorr2',
    by dsimp; rw [hbk_getD, hbk_tr']
       simp only [GameState.record, recL, hs₁_tr, hep_eq_t, BEq.rfl, ↓reduceIte, List.filter_cons,
         List.map_cons]; exact congrArg _ hs.hbk_trans,
    fun _ => by dsimp; rw [hbk_getD, hbk_cnt']; simp [GameState.record, recL, ← hP_sends],
    fun hnot => absurd (le_of_eq htcur_s.symm) hnot, fun _ => ⟨ht_le_qep, hh_cache_t⟩, hh_cache_ne,
    fun Q => by
      by_cases hQ : Q = P
      · subst Q; simp only [GameState.record, hs₁_stL, hs₁_stM, Function.update_self]
        exact Or.inr (Or.inr ⟨by rw [← hP_sends]; simp [stL'], hP_sends, Or.inl rfl, rfl, rfl, rfl⟩)
      · simp only [GameState.record, hs₁_stL, hs₁_stM, Function.update_of_ne hQ]
        rcases hs.hvS_rel Q with h1 | h2 | ⟨_, h2, _⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact absurd (h2.trans hP_sends.symm) hQ,
    fun Q ep' hne => by
      simp only [GameState.record, hs₁_stL, hs₁_stM]
      by_cases hQ : Q = P
      · subst Q; simpa [stL', stM'] using hs.hvR_ne P ep' hne
      · simpa [Function.update_of_ne hQ] using hs.hvR_ne Q ep' hne,
    by
      have hvL : ((s₁L.record 2 P stL' recL false).st (Party.receiverOf t)).vR t =
          (esL.g.st (Party.receiverOf t)).vR t := by
        simp only [GameState.record, hs₁_stL]; by_cases hPs : Party.receiverOf t = P
        · rw [hPs, Function.update_self]
        · rw [Function.update_of_ne hPs]
      have hvM : ((s₁M.record 2 P stM' recM false).st (Party.receiverOf t)).vR t =
          (esM.g.st (Party.receiverOf t)).vR t := by
        simp only [GameState.record, hs₁_stM]; by_cases hPs : Party.receiverOf t = P
        · rw [hPs, Function.update_self]
        · rw [Function.update_of_ne hPs]
      rcases hs.hvR_star with ⟨h1, h2, h3⟩ | ⟨_, h2, h3, h4⟩
      · exact Or.inl ⟨hvL.trans h1, hvM.trans h2, h3⟩
      · exact Or.inr ⟨by rw [htcur_s], le_trans h2 (htcur_mono _), hvL.trans h3, hvM.trans h4⟩⟩

local notation "D2S" => Dir2Sync (Pt := Pt) (ℓ := ℓ) C encT idOf qep t k_fs
local notation "d2ASI" => ActiveSessInv C ℓ encT idOf

private theorem dir2_vRecv_step1 {phase1 : Bool} {ss0 rs0 esL esM tblM tblL}
    (hs : D2S phase1 ss0 rs0 esL esM tblM tblL)
    (P : Party) (c : Header Pt × Ct32) (hsends_f : P.sendsIn c.1.1 = false)
    (ht_le : c.1.1 ≤ (esL.g.st P).tcur + 1) :
    let hkL := d2HkL
    let hkM := fun la => d2HkM la
    (∃ s₁L? s₁M?, (vRecvStep1 hkL esL.g P (esL.g.st P) c).run esL.h = pure (s₁L?, esL.h) ∧
      (∀ la, (vRecvStep1 (hkM la) esM.g P (esM.g.st P) c).run esM.h = pure (s₁M?, esM.h)) ∧
      ((s₁L? = some none ∧ s₁M? = some none) ∨
       (∃ s₁L s₁M, s₁L? = some (some s₁L) ∧ s₁M? = some (some s₁M) ∧
         s₁L.vR c.1.1 = none ∧ s₁M.vR c.1.1 = none))) ∨
    (c.1.1 ≠ t ∧ ∃ γ' σ' rs,
      (vRecvStep1 hkL esL.g P (esL.g.st P) c).run esL.h = pure (some (some { esL.g.st P with
          tcur := max (esL.g.st P).tcur c.1.1, γ := γ', root := σ',
          vR := Function.update (esL.g.st P).vR c.1.1 (some (rs, none)) }), esL.h) ∧
      (∀ la, (vRecvStep1 (hkM la) esM.g P (esM.g.st P) c).run esM.h = pure (some (some
        { esM.g.st P with
          tcur := max (esM.g.st P).tcur c.1.1, γ := γ', root := σ',
          vR := Function.update (esM.g.st P).vR c.1.1 (some (.inl rs)) }), esM.h))) ∨
    (c.1.1 = t ∧ P = Party.receiverOf t ∧ t ≤ (esL.g.st (Party.senderOf t)).tcur ∧ t ≤ qep ∧
      ∃ γ' σ', (vRecvStep1 hkL esL.g P (esL.g.st P) c).run esL.h = pure (some (some
          { esL.g.st P with
            tcur := max (esL.g.st P).tcur t, γ := γ', root := σ',
            vR := Function.update (esL.g.st P).vR t (some (rs0, some 0)) }), esL.h) ∧
        (∀ la, (vRecvStep1 (hkM la) esM.g P (esM.g.st P) c).run esM.h = pure (some (some
          { esM.g.st P with
            tcur := max (esM.g.st P).tcur t, γ := γ', root := σ',
            vR := Function.update (esM.g.st P).vR t (some (.inr 0)) }), esM.h))) := by
  intro hkL hkM; rcases c with ⟨⟨ep0, Topt⟩, ct0⟩; dsimp only at hsends_f ht_le ⊢
  have htcur_eq := (hs.htcurM P).trans (hs.htcurL P).symm
  have hP_recv := party_eq_receiverOf_of_sendsIn_false P ep0 hsends_f
  by_cases heq : ep0 = (esL.g.st P).tcur + 1
  · have heqM : ep0 = (esM.g.st P).tcur + 1 := by rw [htcur_eq]; exact heq
    have hifL : ∀ {α} (x y : α), (if ep0 = (esL.g.st P).tcur + 1 then x else y) = x :=
      fun _ _ => by simp [heq]
    have hifM : ∀ {α} (x y : α), (if ep0 = (esM.g.st P).tcur + 1 then x else y) = x :=
      fun _ _ => by simp [heqM]
    have hmaxL : max (esL.g.st P).tcur ep0 = ep0 := Nat.max_eq_right (by omega)
    have hmaxM : max (esM.g.st P).tcur ep0 = ep0 := Nat.max_eq_right (by omega)
    rcases Topt with _ | Tn
    · exact Or.inl ⟨some none, some none, by unfold vRecvStep1; dsimp only; rw [hifL]; rfl,
        fun _ => by unfold vRecvStep1; dsimp only; rw [hifM]; rfl, Or.inl ⟨rfl, rfl⟩⟩
    · let rejGoal : Prop :=
        ∃ s₁L? s₁M?,
          (vRecvStep1 hkL esL.g P (esL.g.st P) (⟨ep0, some Tn⟩, ct0)).run esL.h = pure (s₁L?, esL.h) ∧
          (∀ la, (vRecvStep1 (hkM la) esM.g P (esM.g.st P) (⟨ep0, some Tn⟩, ct0)).run esM.h =
            pure (s₁M?, esM.h)) ∧
          ((s₁L? = some none ∧ s₁M? = some none) ∨
            ∃ s₁L s₁M, s₁L? = some (some s₁L) ∧ s₁M? = some (some s₁M) ∧
              s₁L.vR ep0 = none ∧ s₁M.vR ep0 = none)
      have hrej_cache : esL.h.cache ep0 = none → esM.h.cache ep0 = none → rejGoal := fun hcL hcM =>
        ⟨some none, some none,
          by unfold vRecvStep1; dsimp only; rw [hifL]; dsimp only [hkL, dir2HkL, hooksLocalFixed]
             simp only [StateT.run_bind, StateT.run_get, pure_bind, hcL]; rfl,
          fun _ => by unfold vRecvStep1; dsimp only; rw [hifM]
                      dsimp only [hkM, dir2HkM, hooksFSMulti]
                      simp only [StateT.run_bind, StateT.run_get, pure_bind, hcM]; rfl,
          Or.inl ⟨rfl, rfl⟩⟩
      have hrej_ne : ∀ {Tc σc kL kM iL iM}, Tc ≠ Tn →
          esL.h.cache ep0 = some (Tc, σc, kL, iL) → esM.h.cache ep0 = some (Tc, σc, kM, iM) →
          rejGoal :=
        fun {Tc _ _ _ _ _} hTc hcL hcM => by
          have hifTc : ∀ {α} (x y : α), (if Tc = Tn then x else y) = y := fun _ _ => by simp [hTc]
          exact ⟨some none, some none,
            by unfold vRecvStep1; dsimp only; rw [hifL]; dsimp only [hkL, dir2HkL, hooksLocalFixed]
               simp only [StateT.run_bind, StateT.run_get, pure_bind, hcL]; rw [hifTc]; rfl,
            fun _ => by unfold vRecvStep1; dsimp only; rw [hifM]
                        dsimp only [hkM, dir2HkM, hooksFSMulti]
                        simp only [StateT.run_bind, StateT.run_get, pure_bind, hcM]; rw [hifTc]; rfl,
            Or.inl ⟨rfl, rfl⟩⟩
      by_cases hct : ep0 = t
      · subst hct
        by_cases hsnd_le : ep0 ≤ (esL.g.st (Party.senderOf ep0)).tcur
        · obtain ⟨hqep, Tc, σc, km, hcL, hcM⟩ := hs.hsess_sent hsnd_le
          by_cases hTc : Tc = Tn
          · subst hTc
            have hrs0 : rs0 = (d2FS).initReceiver k_fs := by
              rcases hs.hvR_star with ⟨_, _, h3⟩ | ⟨_, h2, _, _⟩
              · exact h3
              · exfalso; rw [← hP_recv] at h2; omega
            refine Or.inr (Or.inr ⟨rfl, hP_recv, hsnd_le, hqep,
              ((dhScheme Dh).receive (esL.g.st P).γ Tc).1, σc, ?_, fun _ => ?_⟩)
            · unfold vRecvStep1; dsimp only; rw [hifL, hmaxL]
              dsimp only [hkL, dir2HkL, hooksLocalFixed]
              simp only [StateT.run_bind, StateT.run_get, pure_bind, hcL, ↓reduceIte,
                StateT.run_pure, ← hrs0]
            · unfold vRecvStep1; dsimp only; rw [hifM, hmaxM]
              dsimp only [hkM, dir2HkM, hooksFSMulti]
              simp only [StateT.run_bind, StateT.run_get, pure_bind, hcM, ↓reduceIte,
                StateT.run_pure, hs.hγ P]
          · exact Or.inl (hrej_ne hTc hcL hcM)
        · obtain ⟨_, _, hcL, hcM, _, _, _, _⟩ := hs.hsess_nil hsnd_le
          exact Or.inl (hrej_cache hcL hcM)
      · rcases hs.hcache_ne ep0 hct with ⟨hcL, hcM⟩ | ⟨Tc, σc, k, hcL, hcM⟩
        · exact Or.inl (hrej_cache hcL hcM)
        · by_cases hTc : Tc = Tn
          · subst hTc
            refine Or.inr (Or.inl ⟨hct, ((dhScheme Dh).receive (esL.g.st P).γ Tc).1, σc,
              (d2FS).initReceiver k, ?_, fun _ => ?_⟩)
            · unfold vRecvStep1; dsimp only; rw [hifL, hmaxL]
              dsimp only [hkL, dir2HkL, hooksLocalFixed]
              simp only [StateT.run_bind, StateT.run_get, pure_bind, hcL, ↓reduceIte, StateT.run_pure]
            · unfold vRecvStep1; dsimp only; rw [hifM, hmaxM]
              dsimp only [hkM, dir2HkM, hooksFSMulti]
              simp only [StateT.run_bind, StateT.run_get, pure_bind, hcM, ↓reduceIte,
                StateT.run_pure, hs.hγ P]
          · exact Or.inl (hrej_ne hTc hcL hcM)
  · have heqM : ep0 ≠ (esM.g.st P).tcur + 1 := by rw [htcur_eq]; exact heq
    have hmaxL : max (esL.g.st P).tcur ep0 = (esL.g.st P).tcur := Nat.max_eq_left (by omega)
    have hmaxM : max (esM.g.st P).tcur ep0 = (esM.g.st P).tcur := Nat.max_eq_left (by omega)
    by_cases hct : ep0 = t
    · subst hct
      rcases hs.hvR_star with ⟨hvL, hvM, _⟩ | ⟨hsnd_le, _, hvL, hvM⟩
      · exact Or.inl ⟨some (some (esL.g.st P)), some (some (esM.g.st P)), by simp [vRecvStep1, heq],
          fun _ => by simp [vRecvStep1, heqM],
          Or.inr ⟨esL.g.st P, esM.g.st P, rfl, rfl, hP_recv ▸ hvL, hP_recv ▸ hvM⟩⟩
      · obtain ⟨hqep, _⟩ := hs.hsess_sent hsnd_le
        have hupdL : Function.update (esL.g.st P).vR ep0 (some (rs0, some 0)) = (esL.g.st P).vR :=
          Function.update_eq_self_iff.mpr (hP_recv ▸ hvL).symm
        have hupdM : Function.update (esM.g.st P).vR ep0 (some (.inr 0)) = (esM.g.st P).vR :=
          Function.update_eq_self_iff.mpr (hP_recv ▸ hvM).symm
        refine Or.inr (Or.inr ⟨rfl, hP_recv, hsnd_le, hqep, (esL.g.st P).γ, (esL.g.st P).root,
          ?_, fun _ => ?_⟩)
        · unfold vRecvStep1; simp only [heq, ↓reduceIte, hmaxL, hupdL]; cases esL.g.st P; rfl
        · unfold vRecvStep1; simp only [heqM, ↓reduceIte, hmaxM, hupdM, ← hs.hγ P, ← hs.hroot P]
          cases esM.g.st P; rfl
    · rcases hs.hvR_ne P ep0 (fun h => hct (congrArg Prod.snd h)) with ⟨hvL, hvM⟩ | ⟨rs, hvL, hvM⟩
      · exact Or.inl ⟨some (some (esL.g.st P)), some (some (esM.g.st P)), by simp [vRecvStep1, heq],
          fun _ => by simp [vRecvStep1, heqM], Or.inr ⟨esL.g.st P, esM.g.st P, rfl, rfl, hvL, hvM⟩⟩
      · have hupdL : Function.update (esL.g.st P).vR ep0 (some (rs, none)) = (esL.g.st P).vR :=
          Function.update_eq_self_iff.mpr hvL.symm
        have hupdM : Function.update (esM.g.st P).vR ep0 (some (.inl rs)) = (esM.g.st P).vR :=
          Function.update_eq_self_iff.mpr hvM.symm
        refine Or.inr (Or.inl ⟨hct, (esL.g.st P).γ, (esL.g.st P).root, rs, ?_, fun _ => ?_⟩)
        · unfold vRecvStep1; simp only [heq, ↓reduceIte, hmaxL, hupdL]; cases esL.g.st P; rfl
        · unfold vRecvStep1; simp only [heqM, ↓reduceIte, hmaxM, hupdM, ← hs.hγ P, ← hs.hroot P]
          cases esM.g.st P; rfl

private theorem dir2_fsSend0_cases {phase1 : Bool} {ss0 rs0 esL esM tblM tblL} (hℓ : ℓ < 10 ^ 6)
    (hs : D2S phase1 ss0 rs0 esL esM tblM tblL) {s₁L : CtxL Pt ℓ} {s₁M : CtxM Pt ℓ}
    (P : Party) (hs₁_er : eraseSt s₁L = eraseSt s₁M)
    (hs₁_stL : s₁L.st = esL.g.st) (hs₁_stM : s₁M.st = esM.g.st)
    (hs₁_winL : s₁L.win = esL.g.win) (hs₁_winM : s₁M.win = esM.g.win) (hs₁_tr : s₁L.trans = esL.g.trans)
    (hs₁_other : ∀ Q, Q ≠ P → s₁L.epoch Q = esL.g.epoch Q ∧ s₁L.idx Q = esL.g.idx Q)
    (hep_ge : esL.g.epoch P ≤ s₁L.epoch P) (hP_sends : P = Party.senderOf t)
    (hep_eq_t : s₁L.epoch P = t) (ht_le_qep : t ≤ qep)
    (γ' : DDHSt Pt) (T' : Option Pt) (σ' : BitVec 256)
    (m : MsgPt ℓ) (hm : atomicShortPubB m.1 = true) (hL₁ : HSL Pt) (hM₁ : HSM Pt)
    (hh_book1 : hM₁.book = esM.h.book ∧ hM₁.lfWin = false)
    (hh_cache_t : ∃ Tc σc km, hL₁.cache t = some (Tc, σc, k_fs, some 0) ∧
      hM₁.cache t = some (Tc, σc, km, some 0))
    (hh_cache_ne : ∀ ep', ep' ≠ t → (hL₁.cache ep' = none ∧ hM₁.cache ep' = none) ∨
      ∃ Tc σc k, hL₁.cache ep' = some (Tc, σc, k, none) ∧ hM₁.cache ep' = some (Tc, σc, k, none))
    (hcnt_eq : ((esM.h.book 0).getD {}).fsCount = s₁L.idx P) :
    let o := (d2FS).send ss0 (t, T') m
    let stL' : VPL Pt :=
      { esL.g.st P with tcur := t, γ := γ', curCkaMsg := T', root := σ', vS := some (o.1, some 0) }
    let stM' : VPM Pt :=
      { esM.g.st P with tcur := t, γ := γ', curCkaMsg := T', root := σ', vS := some (.inr 0) }
    let recL : Record (MsgPt ℓ) (Header Pt × Ct32) := ⟨⟨P, s₁L.epoch P, s₁L.idx P + 1⟩, m, (t, T'), o.2⟩
    let recM : Record (MsgPt ℓ) (Header Pt × Ct32) := ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, (t, T'), o.2⟩
    (∃ hM' tblM' tblL', D2S phase1 o.1 rs0
        { esL with g := s₁L.record 2 P stL' recL false, h := hL₁ }
        { esM with g := s₁M.record 2 P stM' recM false, h := hM' } tblM' tblL' ∧
      (simulateQ (d2Imp false) (((d2HkM false).fsSend s₁M P t (.inr 0) (t, T') m none).run
          hM₁)).run (fun _ => false, tblM) = pure ((some (.inr 0, o.2), hM'), (fun _ => false, tblM')) ∧
      (phase1 = true → (simulateQ (d2Imp true)
          (((d2HkM true).fsSend s₁M P t (.inr 0) (t, T') m none).run
            hM₁)).run (fun _ => false, tblL) =
          pure ((some (.inr 0, o.2), hM'), (fun _ => false, tblL')))) ∨
    (∃ hM' tblM', D2S false o.1 rs0
        { esL with g := s₁L.record 2 P stL' recL false, h := hL₁ }
        { esM with g := s₁M.record 2 P stM' recM false, h := hM' } tblM' tblL ∧
      (simulateQ (d2Imp false) (((d2HkM false).fsSend s₁M P t (.inr 0) (t, T') m none).run
          hM₁)).run (fun _ => false, tblM) =
        pure ((some (.inr 0, o.2), hM'), (fun _ => false, tblM'))) := by
  intro o stL' stM' recL recM
  have hbk1 : (hM₁.book 0).getD {} = (esM.h.book 0).getD {} := by rw [hh_book1.1]
  have hshort := atomicShortPubB_imp_shortB hm
  have hlen := (hrt_and_len_check ℓ hℓ).2
  by_cases hcs : (!(s₁M.safeCh (2 + 0) P) && !((hM₁.book 0).getD {}).sCorr) = true
  · right
    have hinv2 : d2ASI false k_fs ss0 rs0 ((esM.h.book 0).getD {}) (tblM 0) (tblL 0) :=
      match phase1, hs.hinv with
      | false, h => h | true, h => activeSessInv_to_phase2 C ℓ encT idOf h
    obtain ⟨sM_c, hcorr_step, hinv_c⟩ := activeSessInv_corruptSender C ℓ encT idOf hinv2
    let bk_c : FSMultiBook Pt Ct32 := { (esM.h.book 0).getD {} with sCorr := true }
    let hM_c : HSM Pt := { hM₁ with book := Function.update hM₁.book 0 (some bk_c) }
    obtain ⟨sM', _, hM_tr, _, hinv_tmp⟩ :=
      activeSessInv_transmit C signalRoundTripShort_proto ℓ hlen encT idOf hinv_c (t, T') m hshort
    let bk' : FSMultiBook Pt Ct32 :=
      { bk_c with
        fsCount := bk_c.fsCount + 1,
        fsTrans := (bk_c.fsCount + 1, (t, T'), o.2) :: bk_c.fsTrans }
    have hinv' : d2ASI false k_fs o.1 rs0 bk' sM' (tblL 0) :=
      let ⟨stR, h⟩ := hinv_tmp; ⟨stR, { h with syncRML := fun hp => Bool.noConfusion hp }⟩
    let hM' : HSM Pt := { hM_c with book := Function.update hM_c.book 0 (some bk') }
    refine ⟨hM', Function.update (Function.update tblM 0 sM_c) 0 sM',
      dir2Sync_record_at_t hs P hs₁_er hs₁_stL hs₁_stM hs₁_winL hs₁_winM hs₁_tr hs₁_other hep_ge
        hP_sends hep_eq_t ht_le_qep γ' T' σ' m o.2 hL₁ hM' bk' (by simp [hM']) hh_book1.2
        hh_cache_t hh_cache_ne (by simpa [Function.update_self] using hinv') (fun _ => rfl)
        (by dsimp [bk', bk_c]; rw [hcnt_eq]) (by dsimp [bk', bk_c]; rw [hcnt_eq]), ?_⟩
    dsimp only [dir2HkM, hooksFSMulti]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hcs, ↓reduceIte, Bool.false_eq_true,
      simulateQ_bind]
    rw [liftFSMulti_corruptSender_eval C encT idOf 0 hM₁ tblM hcorr_step]
    simp only [pure_bind, StateT.run_bind, StateT.run_modify, Bool.false_eq_true, ↓reduceIte,
      Bool.not_true, simulateQ_bind, hbk1]
    change ((simulateQ (d2Imp false) ((liftFSMulti 0 _).run hM_c)).run
      (fun _ => false, Function.update tblM 0 sM_c) >>= _) = _
    rw [liftFSMulti_transmit_eval C encT idOf false 0 (t, T') m hM_c
      (Function.update tblM 0 sM_c) (by simpa [Function.update_self] using hM_tr)]
    simp [hM', hM_c, bk', bk_c, o]
  · left
    have hcs_f : (!(s₁M.safeCh (2 + 0) P) && !((hM₁.book 0).getD {}).sCorr) = false :=
      Bool.eq_false_iff.mpr hcs
    obtain ⟨sM', sL', hM_tr, hL_tr, hinv'⟩ :=
      activeSessInv_transmit C signalRoundTripShort_proto ℓ hlen encT idOf hs.hinv (t, T') m hshort
    let bk' : FSMultiBook Pt Ct32 :=
      { (esM.h.book 0).getD {} with
        fsCount := ((esM.h.book 0).getD {}).fsCount + 1,
        fsTrans := (((esM.h.book 0).getD {}).fsCount + 1, (t, T'), o.2) ::
          ((esM.h.book 0).getD {}).fsTrans }
    let hM' : HSM Pt := { hM₁ with book := Function.update hM₁.book 0 (some bk') }
    refine ⟨hM', Function.update tblM 0 sM', Function.update tblL 0 sL',
      dir2Sync_record_at_t hs P hs₁_er hs₁_stL hs₁_stM hs₁_winL hs₁_winM hs₁_tr hs₁_other hep_ge
        hP_sends hep_eq_t ht_le_qep γ' T' σ' m o.2 hL₁ hM' bk' (by simp [hM']) hh_book1.2
        hh_cache_t hh_cache_ne (by simpa [Function.update_self] using hinv')
        (fun hp => hs.hscorr2 hp) (by dsimp [bk']; rw [hcnt_eq]) (by dsimp [bk']; rw [hcnt_eq]),
      ?_, fun hp1 => ?_⟩
    · dsimp only [dir2HkM, hooksFSMulti]
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hcs_f, Bool.false_eq_true, ↓reduceIte,
        Bool.not_true, simulateQ_bind]
      rw [liftFSMulti_transmit_eval C encT idOf false 0 (t, T') m hM₁ tblM hM_tr]
      simp [hM', bk', hbk1, o]
    · dsimp only [dir2HkM, hooksFSMulti]
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hcs_f, Bool.false_eq_true, ↓reduceIte,
        Bool.not_true, simulateQ_bind]
      rw [liftFSMulti_transmit_eval C encT idOf true 0 (t, T') m hM₁ tblL (hL_tr hp1)]
      simp [hM', bk', hbk1, o]

private theorem hooksLocalFixed_fsRecv_eq {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (mo : Mode) (j : ℕ) (k_fs : K) (ctx : _)
    (P : Party) (ep : ℕ) (rsvR : RS × Option ℕ) (h : Header T) (e : E) (rec : _) :
    (hooksLocalFixed cka prng fs mo j k_fs).fsRecv ctx P ep rsvR h e rec = (do
      match fs.receive rsvR.1 h e with
      | none => return some none
      | some (rs', i, m) =>
        modify fun s => { s with lastIdx := rsvR.2 }
        return some (some ((rs', rsvR.2), i, m))) := rfl

private theorem hooksFSMulti_fsRecv_inl_eq {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka : ℕ) (mo : Mode) (gMain la : Bool)
    (ctx : _) (P : Party) (t0 : ℕ) (rs : RS) (h : Header T) (e : E) (rec : _) :
    (hooksFSMulti cka prng fs Δcka mo gMain la).fsRecv ctx P t0 (.inl rs) h e rec =
      pure (some ((fs.receive rs h e).map fun o => (.inl o.1, o.2.1, o.2.2))) := rfl

private theorem hooksFSMulti_fsRecv_inr_eq (mo : Mode) (la : Bool)
    (ctx : CtxM Pt ℓ) (P : Party) (t0 sIdx : ℕ) (h : Header Pt) (e : Ct32)
    (rec : Option (Record (MsgPt ℓ) (Header Pt × Ct32))) :
    (hooksFSMulti (dhScheme Dh) (d2PRNG) (d2FS) 0 mo false
        la).fsRecv ctx P t0 (.inr sIdx) h e rec = (do
      let s ← get
      let bk := (s.book sIdx).getD {}
      let matched := bk.fsTrans.find? (fun x => x.2 == (h, e))
      let ok ← if matched.isNone && !(healedBy ctx.tL 2 t0) && !bk.sCorr then
          if la then pure false
          else do
            match ← liftFSMulti sIdx (_root_.CryptoGames.FSAEAD.corruptSenderQuery
                (SenderState := SS256) (ReceiverState := RS256) (AssocData := Header Pt)
                (Message := MsgPt ℓ) (Ciphertext := Ct32)) with
            | none => pure false
            | some _ =>
              modify fun s => let b := (s.book sIdx).getD {}
                { s with book := Function.update s.book sIdx (some { b with sCorr := true }) }
              pure true
        else pure true
      if !ok then return none
      let res ← if matched.isSome then
          liftFSMulti sIdx (_root_.CryptoGames.FSAEAD.deliverQuery (SenderState := SS256)
            (ReceiverState := RS256) (Message := MsgPt ℓ) h e)
        else
          liftFSMulti sIdx (_root_.CryptoGames.FSAEAD.injectQuery (SenderState := SS256)
            (ReceiverState := RS256) (Message := MsgPt ℓ) h e)
      match res with
      | none => return none
      | some .rejected => return some none
      | some (.accepted i mo') =>
        let s1 ← get
        let bk1 := (s1.book sIdx).getD {}
        if la && matched.isNone && (!bk1.sCorr) && decide (bk1.fsCount < i) then
          modify fun s => { s with lfWin := true }; return none
        else
          let drop := (matched.map (·.1)).getD i
          modify fun s =>
            let b := (s.book sIdx).getD {}
            let b' : FSMultiBook Pt Ct32 :=
              { b with fsTrans := b.fsTrans.filter (·.1 != drop) }
            { s with book := Function.update s.book sIdx (some b') }
          match mo', rec with
          | some m, _ => return some (some (.inr sIdx, i, m))
          | none, some r => return some (some (.inr sIdx, i, r.msg))
          | none, none => return none) := by
  have hfind : ∀ (tr : List (ℕ × Header Pt × Ct32)),
      List.find? (fun x => @BEq.beq (Header Pt × Ct32)
        (@instBEqProd (Header Pt) Ct32 inferInstance (@instBEqOfDecidableEq Ct32 inferInstance))
        x.2 (h, e)) tr =
      List.find? (fun x => x.2 == (h, e)) tr := fun tr => by
    congr 1; funext x; change (x.2.1 == h && decide (x.2.2 = e)) = (x.2.1 == h && x.2.2 == e)
    congr 1; exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, ct_beq_iff_local])
  unfold hooksFSMulti; dsimp only; simp only [Nat.add_zero, hfind]; congr 1; funext s
  by_cases hc1 : ((List.find? (fun x => x.2 == (h, e)) ((s.book sIdx).getD {}).fsTrans).isNone &&
      !(healedBy ctx.tL 2 t0) && !((s.book sIdx).getD {}).sCorr) = true
  · simp only [hc1, ↓reduceIte]
    cases la with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; congr 1; funext u
      cases u with
      | none => rfl
      | some _ =>
        simp only [pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; congr 1; funext _
        by_cases hm :
            (List.find? (fun x => x.2 == (h, e)) ((s.book sIdx).getD {}).fsTrans).isSome = true <;>
          (simp only [hm, Bool.false_eq_true, ↓reduceIte]; congr 1; funext res;
           rcases res with _ | (_ | ⟨_, mo'⟩); rfl; rfl; cases mo' <;> cases rec <;> rfl)
  · simp only [hc1, ↓reduceIte, pure_bind, Bool.not_true, Bool.false_eq_true]
    by_cases hm :
        (List.find? (fun x => x.2 == (h, e)) ((s.book sIdx).getD {}).fsTrans).isSome = true <;>
      (simp only [hm, Bool.false_eq_true, ↓reduceIte]; congr 1; funext res;
       rcases res with _ | (_ | ⟨_, mo'⟩); rfl; rfl; cases mo' <;> cases rec <;> rfl)

private theorem dir2_deliverE {phase1 : Bool} {ss0 rs0 esL esM tblM tblL}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (hs : D2S phase1 ss0 rs0 esL esM tblM tblL) (P : Party) (c : Header Pt × Ct32) :
    ∃ u esL' esM' tblM' tblL' rs0', D2S phase1 ss0 rs0' esL' esM' tblM' tblL' ∧
      simulateQ lImpl ((deliverE (d2HkL) maxForwardJumps
        (moAuth ⟨false, some (l - 1), t⟩).cfg (P, c)).run esL) = pure (u, esL') ∧
      (simulateQ (d2Imp false) ((deliverE (d2HkM false) maxForwardJumps
          (⟨true, some (l - 1), t⟩ : Mode).cfg (P, c)).run esM)).run (fun _ => false, tblM) =
        pure ((u, esM'), (fun _ => false, tblM')) ∧
      (phase1 = true → (simulateQ (d2Imp true) ((deliverE (d2HkM true) maxForwardJumps
            (⟨true, some (l - 1), t⟩ : Mode).cfg (P, c)).run esM)).run (fun _ => false, tblL) =
          pure ((u, esM'), (fun _ => false, tblL'))) := by
  have hin_eq := eraseSt_inTransit hs.herase.symm P.other c
  have hchall : esM.g.chall = esL.g.chall := congrArg GameState.chall hs.herase.symm
  have hdelWinL : ((moAuth ⟨false, some (l - 1), t⟩).cfg (M := MsgPt ℓ)).deliverWin = false := rfl
  have hdelWinM : ((⟨true, some (l - 1), t⟩ : Mode).cfg (M := MsgPt ℓ)).deliverWin = false := rfl
  unfold deliverE
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hs.habL, hs.habM, hs.hwinL, hs.hwinM,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, hin_eq]
  cases hin : esL.g.inTransit P.other c with
  | none => exact ⟨none, esL, esM, tblM, tblL, rs0, hs, by simp, by simp, fun _ => by simp⟩
  | some r =>
    obtain ⟨hr_mem, hr_snd, hr_ct⟩ := inTransit_mem_trans hin
    have hr_wf := hs.htrans_wf r hr_mem
    have hPother_s : P.other = Party.senderOf c.1.1 := by rw [← hr_snd, hr_wf.2, ← hr_wf.1, hr_ct]
    have hsends_f := (sendsIn_false_iff_other_senderOf P c.1.1).mpr hPother_s
    have htcur_eq := (hs.htcurM P).trans (hs.htcurL P).symm
    by_cases hgt : (esL.g.st P).tcur + 1 < c.1.1
    · have hcL : ((esL.g.st P).id.sendsIn c.1.1 || decide ((esL.g.st P).tcur + 1 < c.1.1)) = true :=
        by simp [hs.hidL P, hsends_f, hgt]
      have hcM : ((esM.g.st P).id.sendsIn c.1.1 || decide ((esM.g.st P).tcur + 1 < c.1.1)) = true :=
        by simp [hs.hidM P, htcur_eq, hsends_f, hgt]
      exact ⟨some .rejected, esL, esM, tblM, tblL, rs0, hs, by simp [vRecv, hcL, hdelWinL],
        by simp [vRecv, hcM, hdelWinM], fun _ => by simp [vRecv, hcM, hdelWinM]⟩
    · have ht_le : c.1.1 ≤ (esL.g.st P).tcur + 1 := Nat.le_of_not_lt hgt
      have hcL : ((esL.g.st P).id.sendsIn c.1.1 || decide ((esL.g.st P).tcur + 1 < c.1.1)) = false :=
        by simp [hs.hidL P, hsends_f, hgt]
      have hcM : ((esM.g.st P).id.sendsIn c.1.1 || decide ((esM.g.st P).tcur + 1 < c.1.1)) = false :=
        by simp [hs.hidM P, htcur_eq, hsends_f, hgt]
      simp only [vRecv_eq_bind, hcL, hcM, Bool.false_eq_true, ↓reduceIte, liftH_run_eq,
        StateT.run_bind, pure_bind, simulateQ_bind, bind_assoc]
      rcases dir2_vRecv_step1 C Dh encPt encT idOf qep l t k_fs hs P c hsends_f ht_le with
        ⟨s₁L?, s₁M?, hst1L, hst1M, hnone_cases⟩ | ⟨hct_ne, γ', σ', rs, hst1L, hst1M⟩ |
        ⟨hct_t, hPr, hsnd_le, _, γ', σ', hst1L, hst1M⟩
      · rcases hnone_cases with ⟨rfl, rfl⟩ | ⟨s₁L, s₁M, rfl, rfl, hvL, hvM⟩
        · exact ⟨some .rejected, esL, esM, tblM, tblL, rs0, hs, by rw [hst1L]; simp [hdelWinL],
            by rw [hst1M false]; simp [hdelWinM], fun _ => by rw [hst1M true]; simp [hdelWinM]⟩
        · exact ⟨some .rejected, esL, esM, tblM, tblL, rs0, hs, by rw [hst1L]; simp [hvL, hdelWinL],
            by rw [hst1M false]; simp [hvM, hdelWinM],
            fun _ => by rw [hst1M true]; simp [hvM, hdelWinM]⟩
      · cases hrcv : (d2FS).receive rs c.1 c.2 with
        | none =>
          exact ⟨some .rejected, esL, esM, tblM, tblL, rs0, hs,
            by rw [hst1L]; simp [dir2HkL, hooksLocalFixed_fsRecv_eq, hrcv, hdelWinL],
            by rw [hst1M false]; simp [dir2HkM, hooksFSMulti_fsRecv_inl_eq, hrcv, hdelWinM],
            fun _ => by rw [hst1M true]; simp [dir2HkM, hooksFSMulti_fsRecv_inl_eq, hrcv, hdelWinM]⟩
        | some rim =>
          rcases rim with ⟨rs', i', m'⟩
          have hr_pos : (⟨P.other, c.1.1, r.pos.idx⟩ : Pos) = r.pos := by
            rcases hrp : r.pos with ⟨s0, e0, i0⟩; have h1 := hr_snd; have h2 := hr_wf.1
            rw [hrp] at h1 h2; dsimp at h1 h2 ⊢; rw [hr_ct] at h2; subst h1 h2; rfl
          have hs' := dir2Sync_accept_ne hs P c.1.1 r.pos.idx hsends_f ht_le
            (fun h => hct_ne (congrArg Prod.snd h)) γ' σ' rs' { esL.h with lastIdx := none } rfl rfl
          dsimp only at hs'; rw [hr_pos] at hs'
          refine ⟨some (.accepted c.1.1 i' (if esL.g.chall.contains r.pos then none else some m')),
            _, _, tblM, tblL, rs0, hs', ?_, ?_, fun _ => ?_⟩
          · rw [hst1L]
            simp only [Function.update_self, hrcv, StateT.run_bind, StateT.run_modify,
              StateT.run_pure, pure_bind, commitE, dir2HkL, hooksLocalFixed, liftH_run_eq,
              Function.update_idem, accept_update_self, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, simulateQ_pure, hdelWinL]
          all_goals
            (try rw [hst1M false]); (try rw [hst1M true])
            simp only [Function.update_self, hrcv, Option.map_some, StateT.run_bind,
              StateT.run_modify, StateT.run_pure, pure_bind, commitE, dir2HkM, hooksFSMulti,
              liftH_run_eq, Function.update_idem, accept_update_self, Bool.not_true, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, simulateQ_pure, hdelWinM, hchall]
      · obtain ⟨mEntry, hmatch, hm_idx, hr_ep, hr_s⟩ :=
          dir2_matched_of_inTransit_some hs (by rwa [← hct_t, ← hPother_s]) hct_t
        have hr_pos_t : (⟨Party.senderOf t, t, mEntry.1⟩ : Pos) = r.pos := by
          rcases hrp : r.pos with ⟨s0, e0, i0⟩; rw [hrp] at hm_idx hr_ep hr_s
          dsimp at hm_idx hr_ep hr_s ⊢; subst hm_idx hr_ep hr_s; rfl
        obtain ⟨p, hpub, hdel_cases⟩ := activeSessInv_deliver C hD signalRoundTripShort_proto ℓ
          (hrt_and_len_check ℓ hℓ).2 encT idOf hs.hinv c.1 c.2 hmatch
        cases hrcv : (d2FS).receive rs0 c.1 c.2 with
        | none =>
          rw [hrcv] at hdel_cases; obtain ⟨sM', sL', hM_del, hL_del, hinv'⟩ := hdel_cases
          refine ⟨some .rejected, esL, esM, Function.update tblM 0 sM', Function.update tblL 0 sL',
            rs0, { hs with hinv := by simpa [Function.update_self] using hinv' },
            by rw [hst1L]; simp [hct_t, dir2HkL, hooksLocalFixed_fsRecv_eq, hrcv, hdelWinL],
            ?_, fun hp1 => ?_⟩
          all_goals
            (try rw [hst1M false]); (try rw [hst1M true])
            simp only [hct_t, StateT.run_bind, StateT.run_get, pure_bind, Function.update_self,
              dir2HkM, hooksFSMulti_fsRecv_inr_eq, hmatch, Option.isNone_some, Bool.false_and,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, Option.isSome_some,
              simulateQ_pure, simulateQ_bind, bind_assoc]
            (try rw [liftFSMulti_deliver_some_eval C encT idOf false 0 c.1 c.2 p hpub esM.h tblM hM_del])
            (try rw [liftFSMulti_deliver_some_eval C encT idOf true 0 c.1 c.2 p hpub esM.h tblL (hL_del hp1)])
            simp only [Option.map_some, _root_.CryptoGames.FSAEAD.withPub, pure_bind,
              StateT.run_pure, simulateQ_pure, hdelWinM, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        | some rim =>
          rcases rim with ⟨rs', idxOut, pmOut⟩; rw [hrcv] at hdel_cases
          obtain ⟨hm_eq, sM', sL', hM_del, hL_del, hpm_fst, hinv'⟩ := hdel_cases
          have hwp : _root_.CryptoGames.FSAEAD.withPub p (.accepted idxOut (some pmOut.2)) =
              .accepted idxOut (some pmOut) := by
            rcases pmOut with ⟨p1, p2⟩; dsimp at hpm_fst; subst hpm_fst; rfl
          have hs' := dir2Sync_accept_at_t hs hsnd_le γ' σ' mEntry.1 hinv'
          dsimp only at hs'; rw [← hPr, hr_pos_t] at hs'
          refine ⟨some (.accepted t idxOut (if esL.g.chall.contains r.pos then none else some pmOut)),
            _, _, Function.update tblM 0 sM', Function.update tblL 0 sL', rs', hs',
            by rw [hst1L]; simp only [hct_t, Function.update_self, hrcv, StateT.run_bind,
                 StateT.run_modify, StateT.run_pure, pure_bind, commitE, dir2HkL, hooksLocalFixed,
                 liftH_run_eq, Function.update_idem, accept_update_self, Bool.false_and,
                 Bool.false_eq_true, ↓reduceIte, simulateQ_pure, hdelWinL],
            ?_, fun hp1 => ?_⟩
          all_goals
            (try rw [hst1M false]); (try rw [hst1M true])
            simp only [hct_t, StateT.run_bind, StateT.run_get, pure_bind, Function.update_self,
              dir2HkM, hooksFSMulti_fsRecv_inr_eq, hmatch, Option.isNone_some, Bool.false_and,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, Option.isSome_some,
              simulateQ_pure, simulateQ_bind, bind_assoc]
            (try rw [liftFSMulti_deliver_some_eval C encT idOf false 0 c.1 c.2 p hpub esM.h tblM hM_del])
            (try rw [liftFSMulti_deliver_some_eval C encT idOf true 0 c.1 c.2 p hpub esM.h tblL (hL_del hp1)])
            simp only [Option.map_some, hwp, StateT.run_bind, StateT.run_get, StateT.run_modify,
              StateT.run_pure, pure_bind, Bool.not_true, Bool.and_false, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, Option.getD_some, hm_eq, commitE, hooksFSMulti,
              liftH_run_eq, Function.update_idem, accept_update_self, simulateQ_pure, hdelWinM, hchall]

private theorem dir2HkL_startSend_none (ctx P ep γ σ) :
    (dir2HkL C Dh encPt encT idOf l t k_fs (ℓ := ℓ)).startSend ctx P ep γ σ none =
      (StateT.lift (sampleT (BitVec 256)) >>= fun c0 =>
        (dir2HkL C Dh encPt encT idOf l t k_fs (ℓ := ℓ)).startSend ctx P ep γ σ (some c0)) := by
  simp only [dir2HkL, hooksLocalFixed, pure_bind]

private theorem dir2HkL_startSend_some (ctx P ep γ σ c0) :
    (dir2HkL C Dh encPt encT idOf l t k_fs (ℓ := ℓ)).startSend ctx P ep γ σ (some c0) =
      (let c := (dhScheme Dh).send γ c0
       rootLFixed (d2PRNG) ⟨false, some (l - 1), t⟩ 0 k_fs ep c.2.2 σ >>= fun r =>
         regSessOf r.2.2 >>= fun idx? =>
           modify (fun s => { s with cache := Function.update s.cache ep (some (c.2.1, r.1, r.2.1, idx?)) }) >>= fun _ =>
             pure (some (c.1, c.2.1, r.1, ((d2FS).initSender r.2.1, idx?)))) := by
  simp only [dir2HkL, hooksLocalFixed, pure_bind]

private theorem dir2HkM_startSend_none (la ctx P ep γ σ) :
    (dir2HkM C Dh encPt encT idOf l t la (ℓ := ℓ)).startSend ctx P ep γ σ none =
      (StateT.lift (sampleT (BitVec 256)) >>= fun c0 =>
        (dir2HkM C Dh encPt encT idOf l t la (ℓ := ℓ)).startSend ctx P ep γ σ (some c0)) := by
  simp only [dir2HkM, hooksFSMulti, pure_bind]

private theorem dir2HkM_startSend_some (la ctx P ep γ σ c0) :
    (dir2HkM C Dh encPt encT idOf l t la (ℓ := ℓ)).startSend ctx P ep γ σ (some c0) =
      (let c := (dhScheme Dh).send γ c0
       rootFSMulti (d2PRNG) ⟨false, some (l - 1), t⟩ ep c.2.2 σ >>= fun r =>
         regSessOptMulti r.2.2 >>= fun optIdx =>
           modify (fun s => { s with cache := Function.update s.cache ep (some (c.2.1, r.1, r.2.1, optIdx)) }) >>= fun _ =>
             pure (some (c.1, c.2.1, r.1, match optIdx with
               | none => .inl ((d2FS).initSender r.2.1)
               | some sIdx => .inr sIdx))) := by
  simp only [dir2HkM, hooksFSMulti, pure_bind]; congr 1

private theorem dir2_transmitE {phase1 : Bool} {ss0 rs0 esL esM tblM tblL}
    (hℓ : ℓ < 10 ^ 6) (ht2 : 2 ≤ t) (hl : l = t - 1)
    (P : Party) (m : MsgPt ℓ) (rc : Option (BitVec 256)) (hm : atomicShortPubB m.1 = true)
    (cont : Option (Header Pt × Ct32) → CompDF Pt ℓ) (hs : D2S phase1 ss0 rs0 esL esM tblM tblL)
    (hnext : ∀ phase1' u esL' esM' tblM' tblL' ss0' rs0',
      D2S phase1' ss0' rs0' esL' esM' tblM' tblL' →
      LePhase phase1' (d2Loc (cont u) esL') (d2Mul false (cont u) esM' (fun _ => false, tblM'))
        (d2Mul true (cont u) esM' (fun _ => false, tblL'))) :
    LePhase phase1 (simulateQ lImpl ((transmitE (d2HkL) (2 + 0) qep
        (moAuth ⟨false, some (l - 1), t⟩).policy (P, m, rc)).run esL) >>=
        fun r => d2Loc (cont r.1) r.2)
      ((simulateQ (d2Imp false) ((transmitE (d2HkM false) 2 qep
          (⟨true, some (l - 1), t⟩ : Mode).policy (P, m, rc)).run esM)).run
        (fun _ => false, tblM) >>=
        fun r => d2Mul false (cont r.1.1) r.1.2 r.2)
      ((simulateQ (d2Imp true) ((transmitE (d2HkM true) 2 qep
          (⟨true, some (l - 1), t⟩ : Mode).policy (P, m, rc)).run esM)).run
        (fun _ => false, tblL) >>=
        fun r => d2Mul true (cont r.1.1) r.1.2 r.2) := by
  have hpol : (moAuth ⟨false, some (l - 1), t⟩).policy = (⟨true, some (l - 1), t⟩ : Mode).policy :=
    rfl
  rcases dir2_epMgmt_sync hs.herase qep P rc.isSome with
    ⟨hL_ep, hM_ep⟩ | ⟨s₁L, s₁M, hL_ep, hM_ep, hs₁_er, hs₁_stL, hs₁_stM, hs₁_winL, hs₁_winM,
      hs₁_tr, hs₁_other, hcases_ep⟩
  · unfold transmitE
    simp only [Nat.add_zero, hpol, StateT.run_bind, StateT.run_get, pure_bind, hs.habL, hs.habM,
      hs.hwinL, hs.hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hL_ep, hM_ep,
      StateT.run_pure, simulateQ_pure]
    exact hnext phase1 none esL esM tblM tblL ss0 rs0 hs
  · have hld_eq := eraseSt_leakDoom hs.herase.symm hs₁_er.symm (⟨true, some (l - 1), t⟩ : Mode).policy
    by_cases hld : (⟨true, some (l - 1), t⟩ : Mode).policy.leakDoom esL.g s₁L = true
    · unfold transmitE
      simp only [Nat.add_zero, hpol, StateT.run_bind, StateT.run_get, pure_bind, hs.habL, hs.habM,
        hs.hwinL, hs.hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hL_ep, hM_ep, hld,
        abortE, StateT.run_modify, StateT.run_pure, simulateQ_pure]
      exact lePhase_of_lhs_zero (evalDist_runLocAtFixedDFShiftedDir2Paper_eq_zero_of_dead
        (dhScheme Dh) (d2PRNG) (d2FS) 0 qep l
        ⟨false, some (l - 1), t⟩ 0 k_fs (cont none) _ (LHSDead.of_abort 0 _ 0 rfl))
    · have hld_f : (⟨true, some (l - 1), t⟩ : Mode).policy.leakDoom esL.g s₁L = false :=
        Bool.eq_false_iff.mpr hld
      rw [show (2 + 0 : ℕ) = 2 from rfl,
          transmitE_to_vSendStepTail _ 2 qep _ P m rc esL s₁L hs.habL hs.hwinL hL_ep
            (by rw [hpol]; exact hld_f),
          transmitE_to_vSendStepTail _ 2 qep _ P m rc esM s₁M hs.habM hs.hwinM hM_ep
            (by rw [hld_eq]; exact hld_f),
          transmitE_to_vSendStepTail _ 2 qep _ P m rc esM s₁M hs.habM hs.hwinM hM_ep
            (by rw [hld_eq]; exact hld_f),
          congrFun hs₁_stL P, congrFun hs₁_stM P]
      rcases hcases_ep with ⟨hsends_f, hep_eq, hidx_eq⟩ | ⟨hsends_t, hep_eq, hidx_eq, hqep_le⟩
      · have hP_sends : P = Party.senderOf (s₁L.epoch P) :=
          hep_eq.symm ▸ (sendsIn_of_not_sendsIn_succ P (esL.g.epoch P) hsends_f).2
        have htcur_s1L : (esL.g.st P).tcur = s₁L.epoch P := (hs.htcurL P).trans hep_eq.symm
        have htcur_s1M : (esM.g.st P).tcur = s₁L.epoch P := (hs.htcurM P).trans hep_eq.symm
        simp only [vSend, hs.hidL P, hs.hidM P, hs.htcurL P, hs.htcurM P, hsends_f,
          Bool.false_eq_true, ↓reduceIte, pure_bind]
        rcases hs.hvS_rel P with ⟨hvL, hvM, hnot_t, hcka⟩ | ⟨ss, hvL, hvM, hnot_t, hcka⟩ |
            ⟨ht_le, hPs, hcur_or, hvL, hvM, hcka⟩
        · have hep_ne_t : s₁L.epoch P ≠ t := fun h => hnot_t ⟨h ▸ hP_sends, htcur_s1L.trans h⟩
          have hs' := dir2Sync_record_ne hs P hs₁_er hs₁_stL hs₁_stM hs₁_winL hs₁_winM hs₁_tr
            hs₁_other (le_of_eq hep_eq.symm) (by omega) hP_sends hep_ne_t (esL.g.st P).γ
            (esL.g.st P).curCkaMsg (esL.g.st P).root none none (Or.inl ⟨rfl, rfl⟩) m default esL.h
            esM.h ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hs.hcache_ne
          dsimp only at hs'
          rw [show { esL.g.st P with
                tcur := s₁L.epoch P, γ := (esL.g.st P).γ, curCkaMsg := (esL.g.st P).curCkaMsg,
                root := (esL.g.st P).root, vS := none } = esL.g.st P by rw [← htcur_s1L, ← hvL],
              show { esM.g.st P with
                tcur := s₁L.epoch P, γ := (esL.g.st P).γ, curCkaMsg := (esL.g.st P).curCkaMsg,
                root := (esL.g.st P).root, vS := none } = esM.g.st P by
                  rw [← htcur_s1M, ← hs.hγ P, ← hcka, ← hs.hroot P, ← hvM]] at hs'
          simp only [hvL, hvM, ← hep_eq, hcka, vSendStepTail, StateT.run_bind, StateT.run_pure,
            pure_bind, StateT.run_modify, simulateQ_pure]
          exact hnext phase1 (some ((s₁L.epoch P, (esL.g.st P).curCkaMsg), default)) _ _ tblM tblL
            ss0 rs0 hs'
        · have hep_ne_t : s₁L.epoch P ≠ t := fun h => hnot_t ⟨h ▸ hP_sends, htcur_s1L.trans h⟩
          let o := (d2FS).send ss (s₁L.epoch P, (esL.g.st P).curCkaMsg) m
          have hs' := dir2Sync_record_ne hs P hs₁_er hs₁_stL hs₁_stM hs₁_winL hs₁_winM hs₁_tr
            hs₁_other (le_of_eq hep_eq.symm) (by omega) hP_sends hep_ne_t (esL.g.st P).γ
            (esL.g.st P).curCkaMsg (esL.g.st P).root (some (o.1, none)) (some (.inl o.1))
            (Or.inr ⟨o.1, rfl, rfl⟩) m o.2 esL.h esM.h ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hs.hcache_ne
          dsimp only at hs'; rw [hs.hidL P, hs.hidM P] at hs'
          simp only [hvL, hvM, ← hep_eq, hcka, hs.hγ P, hs.hroot P, dir2HkL, dir2HkM,
            hooksLocalFixed, hooksFSMulti, vSendStepTail, StateT.run_bind, StateT.run_pure,
            pure_bind, StateT.run_modify, simulateQ_pure]
          exact hnext phase1 (some ((s₁L.epoch P, (esL.g.st P).curCkaMsg), o.2)) _ _ tblM tblL
            ss0 rs0 hs'
        · have htcur_t : (esL.g.st P).tcur = t := hcur_or.resolve_right (by
            rw [htcur_s1L, hep_eq, (sendsIn_of_not_sendsIn_succ P (esL.g.epoch P) hsends_f).1]
            decide)
          have hep_t : s₁L.epoch P = t := htcur_s1L.symm.trans htcur_t
          obtain ⟨ht_qep, hcache_t⟩ := hs.hsess_sent ht_le
          have hcnt_eq : ((esM.h.book 0).getD {}).fsCount = s₁L.idx P := by
            rw [hs.hbk_count (hPs ▸ htcur_t), ← hPs, hidx_eq]
          let o := (d2FS).send ss0 (t, (esL.g.st P).curCkaMsg) m
          rcases dir2_fsSend0_cases C Dh encPt encT idOf qep l t k_fs hℓ hs P hs₁_er hs₁_stL hs₁_stM
            hs₁_winL hs₁_winM hs₁_tr hs₁_other (le_of_eq hep_eq.symm) hPs hep_t ht_qep
            (esL.g.st P).γ (esL.g.st P).curCkaMsg (esL.g.st P).root m hm esL.h esM.h ⟨rfl, hs.hlfM⟩
            hcache_t hs.hcache_ne hcnt_eq with
            ⟨hM', tblM', tblL', hs', hrunM, hrunL⟩ | ⟨hM', tblM', hs', hrunM⟩
          · dsimp only at hs'; rw [hs.hidL P, hs.hidM P, hep_t] at hs'
            cases phase1 <;> (
              dsimp only [LePhase]
              simp only [hvL, hvM, ← hep_eq, hep_t, hcka, hs.hγ P, hs.hroot P, dir2HkL,
                hooksLocalFixed, vSendStepTail, StateT.run_bind, StateT.run_pure, pure_bind,
                StateT.run_modify, simulateQ_pure, simulateQ_bind, bind_assoc]
              rw [hrunM]; (try rw [hrunL rfl])
              simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure]
              exact hnext _ (some ((t, (esL.g.st P).curCkaMsg), o.2)) _ _ tblM' tblL' o.1 rs0 hs')
          · dsimp only at hs'; rw [hs.hidL P, hs.hidM P, hep_t] at hs'
            refine lePhase_of_leOne ?_
            simp only [hvL, hvM, ← hep_eq, hep_t, hcka, hs.hγ P, hs.hroot P, dir2HkL,
              hooksLocalFixed, vSendStepTail, StateT.run_bind, StateT.run_pure, pure_bind,
              StateT.run_modify, simulateQ_pure, simulateQ_bind, bind_assoc]
            rw [hrunM]
            simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure]
            exact hnext false (some ((t, (esL.g.st P).curCkaMsg), o.2)) _ _ tblM' tblL o.1 rs0 hs'
      · have hP_sends : P = Party.senderOf (s₁L.epoch P) :=
          hep_eq.symm ▸ (sendsIn_iff_senderOf P _).mp hsends_t
        suffices hcoins : ∀ c0 : BitVec 256, LePhase phase1
              (simulateQ lImpl ((vSend (d2HkL) s₁L P (esL.g.st P)
                m none (some c0)).run esL.h >>= vSendStepTail 2 s₁L P m esL) >>=
                fun r => d2Loc (cont r.1) r.2)
              ((simulateQ (d2Imp false) ((vSend (d2HkM
                false) s₁M P (esM.g.st P) m none (some c0)).run esM.h >>=
                vSendStepTail 2 s₁M P m esM)).run (fun _ => false, tblM) >>=
                fun r => d2Mul false (cont r.1.1) r.1.2 r.2)
              ((simulateQ (d2Imp true) ((vSend (d2HkM
                true) s₁M P (esM.g.st P) m none (some c0)).run esM.h >>=
                vSendStepTail 2 s₁M P m esM)).run (fun _ => false, tblL) >>=
                fun r => d2Mul true (cont r.1.1) r.1.2 r.2) by
          rcases rc with _ | c0
          · simp only [vSend, hs.hidL P, hs.hidM P, hs.htcurL P, hs.htcurM P, hsends_t, ↓reduceIte,
              dir2HkL_startSend_none, dir2HkM_startSend_none, StateT.run_bind, bind_assoc,
              simulateQ_bind, simulateQ_lImpl_run_lift_sampleT, sim_lift_sampleT_dir2, pure_bind]
            exact lePhase_bind ($ᵗ (BitVec 256)) fun c0 _ => by
              simpa only [vSend, hs.hidL P, hs.hidM P, hs.htcurL P, hs.htcurM P, hsends_t,
                ↓reduceIte, StateT.run_bind, bind_assoc, simulateQ_bind, pure_bind] using hcoins c0
          · exact hcoins c0
        intro c0
        simp only [vSend, hs.hidL P, hs.hidM P, hs.htcurL P, hs.htcurM P, hsends_t, ↓reduceIte,
          hs.hγ P, hs.hroot P]
        let ep1 := esL.g.epoch P + 1; let ck := (dhScheme Dh).send (esL.g.st P).γ c0
        have htH : (⟨false, some (l - 1), t⟩ : Mode).tH = t := by
          simp [Mode.tH, _root_.CryptoGames.SM.Construction.healEpoch]; omega
        by_cases hep_t : ep1 = t
        · have hep_s1_t : s₁L.epoch P = t := hep_eq.trans hep_t
          have hP_sends_t : P = Party.senderOf t := hep_s1_t ▸ hP_sends
          obtain ⟨hsessL, hsessM, _, _, hbk0, _, hss0, _⟩ :=
            hs.hsess_nil (by rw [← hP_sends_t, hs.htcurL P]; omega)
          simp only [dir2HkL_startSend_some, dir2HkM_startSend_some, pure_bind]
          unfold rootLFixed rootFSMulti
          have htLis : (⟨false, some (l - 1), t⟩ : Mode).tL.isSome = true := rfl
          simp only [show esL.g.epoch P + 1 = t from hep_t, lt_irrefl, ↓reduceIte, htLis, htH,
            decide_true, Bool.true_and, StateT.run_bind, bind_assoc, simulateQ_bind,
            simulateQ_lImpl_run_lift_sampleT, sim_lift_sampleT_dir2, pure_bind]
          refine lePhase_bind ($ᵗ Pt) fun Ir _ => lePhase_bind ($ᵗ (BitVec 256)) fun kr _ => ?_
          let σ' := ((d2PRNG).up (esL.g.st P).root Ir).1
          have hdec_ir : decide (Ir ∉ ([] : List Pt)) = true := decide_eq_true List.not_mem_nil
          let hL₁ : HSL Pt :=
            { esL.h with
              sessions := [Ir],
              cache := Function.update esL.h.cache t (some (ck.2.1, σ', k_fs, some 0)) }
          let hM₁ : HSM Pt :=
            { esM.h with
              sessions := [Ir],
              cache := Function.update esM.h.cache t (some (ck.2.1, σ', kr, some 0)) }
          have hregL : (regSessOf (some Ir)).run esL.h =
              pure (some 0, { esL.h with sessions := [Ir] }) := by
            simp [regSessOf, _root_.CryptoGames.SM.Construction.AuthL11.regSess, hsessL]
          have hregM : ∀ {SS RS M'},
              (regSessOptMulti (SS := SS) (RS := RS) (M := M') (E := Ct32) (some Ir)).run esM.h =
              pure (some 0, { esM.h with sessions := [Ir] }) := fun {_ _ _} => by
            simp [regSessOptMulti, regSessMulti, hsessM]
          let o := (d2FS).send ss0 (t, some ck.2.1) m
          rcases dir2_fsSend0_cases C Dh encPt encT idOf qep l t k_fs hℓ hs P hs₁_er hs₁_stL hs₁_stM
            hs₁_winL hs₁_winM hs₁_tr hs₁_other (by omega) hP_sends_t hep_s1_t (hep_t ▸ hqep_le)
            ck.1 (some ck.2.1) σ' m hm hL₁ hM₁ ⟨rfl, hs.hlfM⟩
            ⟨ck.2.1, σ', kr, by simp [hL₁], by simp [hM₁]⟩
            (fun ep' hne => by simp only [hL₁, hM₁, Function.update_of_ne hne]; exact hs.hcache_ne ep' hne)
            (by rw [hbk0, hidx_eq]; rfl) with
            ⟨hM', tblM', tblL', hs', hrunM, hrunL⟩ | ⟨hM', tblM', hs', hrunM⟩
          · dsimp only at hs'; rw [hs.hidL P, hs.hidM P] at hs'
            cases phase1 <;> (
              dsimp only [LePhase]
              simp only [StateT.run_get, StateT.run_pure, pure_bind, hsessL, hdec_ir,
                List.length_nil, beq_self_eq_true, Bool.and_self, ↓reduceIte, hregL, hregM,
                StateT.run_modify, dir2HkL, hooksLocalFixed, ← hss0, vSendStepTail, StateT.run_bind,
                simulateQ_pure]
              rw [hrunM]; (try rw [hrunL rfl])
              simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure]
              exact hnext _ (some ((t, some ck.2.1), o.2)) _ _ tblM' tblL' o.1 rs0 hs')
          · dsimp only at hs'; rw [hs.hidL P, hs.hidM P] at hs'
            refine lePhase_of_leOne ?_
            simp only [StateT.run_get, StateT.run_pure, pure_bind, hsessL, hdec_ir,
              List.length_nil, beq_self_eq_true, Bool.and_self, ↓reduceIte, hregL, hregM,
              StateT.run_modify, dir2HkL, hooksLocalFixed, ← hss0, vSendStepTail, StateT.run_bind,
              simulateQ_pure]
            rw [hrunM]
            simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure]
            exact hnext false (some ((t, some ck.2.1), o.2)) _ _ tblM' tblL o.1 rs0 hs'
        · let p := (d2PRNG).up (esL.g.st P).root ck.2.2
          have hrootL : (rootLFixed (d2PRNG) ⟨false, some (l - 1), t⟩ 0 k_fs ep1 ck.2.2
              (esL.g.st P).root).run esL.h = pure ((p.1, p.2, none), esL.h) := by
            unfold rootLFixed; rw [htH]; by_cases hlt : t < ep1 <;> simp [hlt, hep_t, p]
          have hrootM : ∀ {SS RS M'},
              (rootFSMulti (SS := SS) (RS := RS) (T := Pt) (M := M') (E := Ct32) (d2PRNG)
                ⟨false, some (l - 1), t⟩ ep1 ck.2.2 (esL.g.st P).root).run esM.h =
              pure ((p.1, p.2, none), esM.h) := fun {_ _ _} => by
            unfold rootFSMulti; rw [htH]; by_cases hlt : t < ep1 <;> simp [hlt, hep_t, p]
          let hL' : HSL Pt :=
            { esL.h with cache := Function.update esL.h.cache ep1 (some (ck.2.1, p.1, p.2, none)) }
          let hM' : HSM Pt :=
            { esM.h with cache := Function.update esM.h.cache ep1 (some (ck.2.1, p.1, p.2, none)) }
          let o := (d2FS).send ((d2FS).initSender p.2) (ep1, some ck.2.1) m
          have hs' := dir2Sync_record_ne hs P hs₁_er hs₁_stL hs₁_stM hs₁_winL hs₁_winM hs₁_tr
            hs₁_other (by omega) (by omega) hP_sends (hep_eq ▸ hep_t) ck.1 (some ck.2.1) p.1
            (some (o.1, none)) (some (.inl o.1)) (Or.inr ⟨o.1, rfl, rfl⟩) m o.2 hL' hM'
            ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
            ⟨by simp [hL', Function.update_of_ne (Ne.symm hep_t)],
             by simp [hM', Function.update_of_ne (Ne.symm hep_t)]⟩
            (fun ep' hne => by
              dsimp [hL', hM']; by_cases h' : ep' = ep1
              · subst h'; exact Or.inr ⟨ck.2.1, p.1, p.2, by simp, by simp⟩
              · simp only [Function.update_of_ne h']; exact hs.hcache_ne ep' hne)
          dsimp only [ep1, ck] at hrootL hrootM; dsimp only [ep1] at hs'
          rw [hep_eq, hs.hidL P, hs.hidM P] at hs'
          simp only [bind_assoc, StateT.run_bind,
            pure_bind, hrootL, hrootM, regSessOf, regSessOptMulti, StateT.run_modify,
            StateT.run_pure, dir2HkL, dir2HkM, hooksLocalFixed, hooksFSMulti, vSendStepTail,
            simulateQ_pure, hep_eq]
          exact hnext phase1 (some ((ep1, some ck.2.1), o.2)) _ _ tblM tblL ss0 rs0 hs'

private theorem dir2_injectTail_phase2 {ss0 rs0 esL esM tblM tblL}
    (P : Party) (c : Header Pt × Ct32) (cont : Option (RecvResult (MsgPt ℓ)) → CompDF Pt ℓ)
    (hs : D2S false ss0 rs0 esL esM tblM tblL)
    (hct_t : c.1.1 = t) (hPr : P = Party.receiverOf t) (hPo : P.other = Party.senderOf t)
    (hsnd_le : t ≤ (esL.g.st (Party.senderOf t)).tcur) (ht_qep : t ≤ qep)
    (hmatch : ((esM.h.book 0).getD {}).fsTrans.find? (fun x => x.2 == (c.1, c.2)) = none)
    (γ' : DDHSt Pt) (σ' : BitVec 256) (hnext : ∀ u esL' esM' tblM' tblL' ss0' rs0',
      D2S false ss0' rs0' esL' esM' tblM' tblL' →
      LeOne (d2Loc (cont u) esL') (d2Mul false (cont u) esM' (fun _ => false, tblM'))) :
    let s₁L : VPL Pt :=
      { esL.g.st P with
        tcur := max (esL.g.st P).tcur t, γ := γ', root := σ',
        vR := Function.update (esL.g.st P).vR t (some (rs0, some 0)) }
    let s₁M : VPM Pt :=
      { esM.g.st P with
        tcur := max (esM.g.st P).tcur t, γ := γ', root := σ',
        vR := Function.update (esM.g.st P).vR t (some (.inr 0)) }
    LeOne (simulateQ lImpl (injectTailB1 qep ⟨true, some (l - 1), t⟩ (d2HkL) P c s₁L
          esL) >>= fun r => d2Loc (cont r.1) r.2)
      ((simulateQ (d2Imp false) (injectTailB1 qep ⟨true, some (l - 1), t⟩ (d2HkM false) P c s₁M
          esM)).run (fun _ => false, tblM) >>=
        fun r => d2Mul false (cont r.1.1) r.1.2 r.2) := by
  intro s₁L s₁M
  have htL : esM.g.tL = esL.g.tL := congrArg GameState.tL hs.herase.symm
  have hqep_f : ¬ (qep + 1 < t) := by omega
  have hinjFull : ((⟨true, some (l - 1), t⟩ : Mode).cfg (M := MsgPt ℓ)).injectFull t = true := by
    simp [Mode.cfg, Config.auth]
  have herase_win : eraseSt { esL.g with win := true } = eraseSt { esM.g with win := true } := by
    change { eraseSt esL.g with win := true } = { eraseSt esM.g with win := true }; rw [hs.herase]
  have hscorr : ((esM.h.book 0).getD {}).sCorr = true := hs.hscorr2 rfl
  simp only [injectTailB1, run_liftH_bind, vRecvTail, hct_t, s₁L, s₁M, Function.update_self,
    dir2HkL, dir2HkM, hooksLocalFixed_fsRecv_eq, hooksFSMulti_fsRecv_inr_eq, htL]
  simp only [StateT.run_bind, StateT.run_get, pure_bind,
    show ((esM.h.book 0).getD {}).fsTrans.find? (fun x => x.2 == (c.1, c.2)) = none from hmatch,
    Option.isNone_none, Option.isSome_none, Bool.true_and, hscorr, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, simulateQ_bind, bind_assoc]
  cases hpub : lPubOf protoSignalCodec c.2.2 with
  | none =>
    have hrcv : (d2FS).receive rs0 c.1 c.2 = none := by
      rw [lFS_receive_eq, hpub]
    rw [liftFSMulti_inject_none_eval C encT idOf false 0 c.1 c.2 hpub esM.h tblM]
    simp only [hrcv, StateT.run_pure, pure_bind, simulateQ_pure]
    exact hnext (some .rejected) esL esM tblM tblL ss0 rs0 hs
  | some p =>
    have hinj := activeSessInv_inject_phase2 C ℓ encT idOf hs.hinv (hs.hscorr2 rfl) c.1 c.2 hmatch
      p hpub
    cases hrcv : (d2FS).receive rs0 c.1 c.2 with
    | none =>
      rw [hrcv] at hinj; obtain ⟨sM', hinj_step, hinv'⟩ := hinj
      rw [liftFSMulti_inject_some_eval C encT idOf false 0 c.1 c.2 p hpub esM.h tblM hinj_step]
      simp only [Option.map_some, _root_.CryptoGames.FSAEAD.withPub, StateT.run_pure, pure_bind,
        simulateQ_pure]
      exact hnext (some .rejected) esL esM (Function.update tblM 0 sM') tblL ss0 rs0
        { hs with hinv := by simpa [Function.update_self] using hinv' }
    | some rim =>
      rcases rim with ⟨rs', idxOut, pmOut⟩; rw [hrcv] at hinj
      obtain ⟨sM', hinj_step, hpm_fst, hinv'⟩ := hinj
      have hwp : _root_.CryptoGames.FSAEAD.withPub p (.accepted idxOut (some pmOut.2)) =
          .accepted idxOut (some pmOut) := by
        rcases pmOut with ⟨p1, p2⟩; dsimp at hpm_fst; subst hpm_fst; rfl
      rw [liftFSMulti_inject_some_eval C encT idOf false 0 c.1 c.2 p hpub esM.h tblM hinj_step]
      simp only [Option.map_some, hwp, StateT.run_bind, StateT.run_get, StateT.run_modify,
        StateT.run_pure, pure_bind, Bool.false_and, Bool.false_eq_true, Option.map_none,
        Option.getD_none, simulateQ_pure, hqep_f, ↓reduceIte]
      rw [_root_.CryptoGames.SM.Construction.DeliverForge.eraseSt_trivB1_l11 hs.herase.symm t
        ⟨P.other, t, idxOut⟩]
      cases htriv : trivB1 t esL.g ⟨P.other, t, idxOut⟩ with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hinjFull]
        exact both_win_leOne C Dh encPt encT idOf qep l t k_fs (cont (some .rejected)) _ _
          (fun _ => false, Function.update tblM 0 sM') hs.habL hs.habM rfl rfl herase_win
      | true =>
        have hs' := dir2Sync_accept_at_t hs hsnd_le γ' σ' idxOut (sL' := tblL 0) hinv'
        dsimp only at hs'; rw [← hPo, ← hPr] at hs'
        simp only [↓reduceIte, commitE, hooksLocalFixed, hooksFSMulti, StateT.run_bind, liftH_run_eq,
          StateT.run_pure, pure_bind, StateT.run_modify, Function.update_idem, accept_update_self,
          simulateQ_pure]
        exact hnext (some (.accepted t idxOut (some pmOut))) _ _ (Function.update tblM 0 sM')
          (Function.update tblL 0 (tblL 0)) ss0 rs' hs'

private theorem dir2_injectTail {phase1 : Bool} {ss0 rs0 esL esM tblM tblL}
    (P : Party) (c : Header Pt × Ct32) (cont : Option (RecvResult (MsgPt ℓ)) → CompDF Pt ℓ)
    (hs : D2S phase1 ss0 rs0 esL esM tblM tblL)
    (hin : esL.g.inTransit P.other c = none) (hsends_f : P.sendsIn c.1.1 = false)
    (ht_le : c.1.1 ≤ (esL.g.st P).tcur + 1)
    (hnext : ∀ phase1' u esL' esM' tblM' tblL' ss0' rs0',
      D2S phase1' ss0' rs0' esL' esM' tblM' tblL' →
      LePhase phase1' (d2Loc (cont u) esL') (d2Mul false (cont u) esM' (fun _ => false, tblM'))
        (d2Mul true (cont u) esM' (fun _ => false, tblL'))) :
    LePhase phase1 (simulateQ lImpl ((vRecvStep1 (d2HkL) esL.g P (esL.g.st P)
        c).run esL.h >>= recvStep1Tail qep ⟨true, some (l - 1), t⟩
        (d2HkL) P c esL) >>=
        fun r => d2Loc (cont r.1) r.2)
      ((simulateQ (d2Imp false) ((vRecvStep1 (d2HkM false) esM.g P (esM.g.st P) c).run esM.h >>=
          recvStep1Tail qep ⟨true, some (l - 1), t⟩ (d2HkM false) P c
            esM)).run (fun _ => false, tblM) >>=
        fun r => d2Mul false (cont r.1.1) r.1.2 r.2)
      ((simulateQ (d2Imp true) ((vRecvStep1 (d2HkM true) esM.g P (esM.g.st P) c).run esM.h >>=
          recvStep1Tail qep ⟨true, some (l - 1), t⟩ (d2HkM true) P c
            esM)).run (fun _ => false, tblL) >>=
        fun r => d2Mul true (cont r.1.1) r.1.2 r.2) := by
  have htL : esM.g.tL = esL.g.tL := congrArg GameState.tL hs.herase.symm
  rcases dir2_vRecv_step1 C Dh encPt encT idOf qep l t k_fs hs P c hsends_f ht_le with
    ⟨s₁L?, s₁M?, hst1L, hst1M, hnone_cases⟩ | ⟨hct_ne, γ', σ', rs, hst1L, hst1M⟩ |
    ⟨hct_t, hPr, hsnd_le, ht_qep, γ', σ', hst1L, hst1M⟩
  · rcases hnone_cases with ⟨rfl, rfl⟩ | ⟨s₁L, s₁M, rfl, rfl, hvL, hvM⟩
    · rw [hst1L, hst1M false, hst1M true]
      simp only [pure_bind, recvStep1Tail, simulateQ_pure, StateT.run_pure]
      exact hnext phase1 (some .rejected) esL esM tblM tblL ss0 rs0 hs
    · rw [hst1L, hst1M false, hst1M true]
      simp only [pure_bind, recvStep1Tail, injectTailB1, run_liftH_bind, vRecvTail, hvL, hvM,
        StateT.run_pure, simulateQ_pure]
      exact hnext phase1 (some .rejected) esL esM tblM tblL ss0 rs0 hs
  · rw [hst1L, hst1M false, hst1M true]
    simp only [pure_bind, recvStep1Tail, injectTailB1, run_liftH_bind, vRecvTail,
      Function.update_self, dir2HkL, dir2HkM, hooksLocalFixed_fsRecv_eq, hooksFSMulti_fsRecv_inl_eq]
    cases hrcv : (d2FS).receive rs c.1 c.2 with
    | none =>
      simp only [Option.map_none, StateT.run_pure, pure_bind, simulateQ_pure]
      exact hnext phase1 (some .rejected) esL esM tblM tblL ss0 rs0 hs
    | some rim =>
      rcases rim with ⟨rs', i', m'⟩
      have hs_non : D2S phase1 ss0 rs0
          { esL with h := { esL.h with lastIdx := none } } esM tblM tblL := { hs with }
      simp only [Option.map_some, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
      by_cases hqep : qep + 1 < c.1.1
      · simp only [hqep, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind]
        exact hnext phase1 (some .rejected) _ esM tblM tblL ss0 rs0 hs_non
      · simp only [hqep, ↓reduceIte]
        rw [_root_.CryptoGames.SM.Construction.DeliverForge.eraseSt_trivB1_l11 hs.herase.symm t
          ⟨P.other, c.1.1, i'⟩]
        cases htriv : trivB1 t esL.g ⟨P.other, c.1.1, i'⟩ with
        | false =>
          have hinjF : ((⟨true, some (l - 1), t⟩ : Mode).cfg (M := MsgPt ℓ)).injectFull c.1.1 =
              false := by simp [Mode.cfg, Config.auth, beq_eq_false_iff_ne.mpr hct_ne]
          simp only [Bool.false_eq_true, ↓reduceIte, hinjF, StateT.run_pure, simulateQ_pure,
            pure_bind]
          exact hnext phase1 (some .rejected) _ esM tblM tblL ss0 rs0 hs_non
        | true =>
          have hs' := dir2Sync_accept_ne hs_non P c.1.1 i' hsends_f ht_le
            (fun h => hct_ne (congrArg Prod.snd h)) γ' σ' rs' { esL.h with lastIdx := none } rfl rfl
          dsimp only at hs'
          simp only [↓reduceIte, commitE, hooksLocalFixed, hooksFSMulti, StateT.run_bind,
            liftH_run_eq, StateT.run_pure, pure_bind, StateT.run_modify, Function.update_idem,
            accept_update_self, simulateQ_pure]
          exact hnext phase1 (some (.accepted c.1.1 i' (some m'))) _ _ tblM tblL ss0 rs0 hs'
  · rw [hst1L, hst1M false, hst1M true]
    have hPo := (sendsIn_false_iff_other_senderOf P t).mp (hct_t ▸ hsends_f)
    let bk := (esM.h.book 0).getD {}
    have hmatch : bk.fsTrans.find? (fun x => x.2 == (c.1, c.2)) = none :=
      dir2_matched_of_inTransit_none hs (hPo ▸ hin)
    have hqep_f : ¬ (qep + 1 < t) := by omega
    have hinjFull : ((⟨true, some (l - 1), t⟩ : Mode).cfg (M := MsgPt ℓ)).injectFull t = true := by
      simp [Mode.cfg, Config.auth]
    have herase_win : eraseSt { esL.g with win := true } = eraseSt { esM.g with win := true } := by
      change { eraseSt esL.g with win := true } = { eraseSt esM.g with win := true }; rw [hs.herase]
    simp only [pure_bind, recvStep1Tail, injectTailB1, run_liftH_bind, vRecvTail, hct_t,
      Function.update_self, dir2HkL, dir2HkM, hooksLocalFixed_fsRecv_eq, hooksFSMulti_fsRecv_inr_eq,
      htL]
    by_cases hneed_corr : (!(healedBy esL.g.tL 2 t) && !bk.sCorr) = true
    · refine lePhase_of_leOne ?_
      have hinv2 : d2ASI false k_fs ss0 rs0 bk (tblM 0) (tblL 0) :=
        match phase1, hs.hinv with
        | false, h => h | true, h => activeSessInv_to_phase2 C ℓ encT idOf h
      obtain ⟨sM_c, hcorr_step, hinv_c⟩ := activeSessInv_corruptSender C ℓ encT idOf hinv2
      let bk_c : FSMultiBook Pt Ct32 := { bk with sCorr := true }
      let hM_c : HSM Pt := { esM.h with book := Function.update esM.h.book 0 (some bk_c) }
      have hs_c : D2S false ss0 rs0 esL
          { esM with h := hM_c } (Function.update tblM 0 sM_c) tblL :=
        { hs with
          hinv := by simpa [hM_c, Function.update_self] using hinv_c
          hscorr2 := fun _ => by simp [hM_c, bk_c]
          hbk_trans := by simpa [hM_c, bk_c] using hs.hbk_trans
          hbk_count := fun ht => by simpa [hM_c, bk_c] using hs.hbk_count ht
          hsess_nil := fun hnot => absurd hsnd_le hnot }
      have h2 := dir2_injectTail_phase2 C Dh encPt encT idOf qep l t k_fs P c cont hs_c hct_t hPr
        hPo hsnd_le ht_qep (by simpa [hM_c, bk_c] using hmatch) γ' σ'
        (fun u _ _ _ _ _ _ hs' => hnext false u _ _ _ _ _ _ hs')
      dsimp only at h2
      simp only [injectTailB1, run_liftH_bind, vRecvTail, hct_t, Function.update_self,
        dir2HkL, dir2HkM, hooksLocalFixed_fsRecv_eq, hooksFSMulti_fsRecv_inr_eq, htL] at h2
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hM_c, bk_c, bk, Function.update_self,
        Option.getD_some,
        show ((esM.h.book 0).getD {}).fsTrans.find? (fun x => x.2 == (c.1, c.2)) = none from hmatch,
        Option.isNone_none, Option.isSome_none, Bool.true_and, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, simulateQ_bind, bind_assoc] at h2
      simp only [StateT.run_bind, StateT.run_get, pure_bind,
        show ((esM.h.book 0).getD {}).fsTrans.find? (fun x => x.2 == (c.1, c.2)) = none from hmatch,
        Option.isNone_none, Option.isSome_none, Bool.true_and,
        show (!healedBy esL.g.tL 2 t && !((esM.h.book 0).getD {}).sCorr) = true from hneed_corr,
        Bool.false_eq_true, ↓reduceIte, simulateQ_bind, bind_assoc]
      rw [liftFSMulti_corruptSender_eval C encT idOf 0 esM.h tblM hcorr_step]
      simpa only [StateT.run_bind, pure_bind, StateT.run_modify, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, simulateQ_bind, bind_assoc] using h2
    · have hneed_f : (!healedBy esL.g.tL 2 t && !((esM.h.book 0).getD {}).sCorr) = false :=
        Bool.eq_false_iff.mpr hneed_corr
      simp only [StateT.run_bind, StateT.run_get, pure_bind,
        show ((esM.h.book 0).getD {}).fsTrans.find? (fun x => x.2 == (c.1, c.2)) = none from hmatch,
        Option.isNone_none, Option.isSome_none, Bool.true_and, hneed_f, Bool.false_eq_true,
        ↓reduceIte, Bool.not_true, simulateQ_bind, bind_assoc]
      cases phase1 with
      | false =>
        dsimp only [LePhase]
        have h2 := dir2_injectTail_phase2 C Dh encPt encT idOf qep l t k_fs P c cont hs hct_t hPr
          hPo hsnd_le ht_qep hmatch γ' σ' (fun u _ _ _ _ _ _ hs' => hnext false u _ _ _ _ _ _ hs')
        dsimp only at h2
        simp only [injectTailB1, run_liftH_bind, vRecvTail, hct_t, Function.update_self,
          dir2HkL, dir2HkM, hooksLocalFixed_fsRecv_eq, hooksFSMulti_fsRecv_inr_eq, htL] at h2
        simpa only [StateT.run_bind, StateT.run_get, pure_bind,
          show ((esM.h.book 0).getD {}).fsTrans.find? (fun x => x.2 == (c.1, c.2)) = none from hmatch,
          Option.isNone_none, Option.isSome_none, Bool.true_and, hs.hscorr2 rfl, Bool.not_true,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, bind_assoc] using h2
      | true =>
        dsimp only [LePhase]
        cases hpub : lPubOf protoSignalCodec c.2.2 with
        | none =>
          have hrcv : (d2FS).receive rs0 c.1 c.2 = none := by
            rw [lFS_receive_eq, hpub]
          rw [liftFSMulti_inject_none_eval C encT idOf false 0 c.1 c.2 hpub esM.h tblM,
              liftFSMulti_inject_none_eval C encT idOf true 0 c.1 c.2 hpub esM.h tblL]
          simp only [hrcv, Option.map_none, StateT.run_pure, pure_bind, simulateQ_pure]
          exact hnext true (some .rejected) esL esM tblM tblL ss0 rs0 hs
        | some p =>
          rcases activeSessInv_inject_phase1 C ℓ encT idOf hs.hinv c.1 c.2 hmatch p hpub with
            ⟨_, sL', hscorr_f, hcnt_lt, hL_inj⟩ | hinj_cases
          · rw [liftFSMulti_inject_some_eval C encT idOf true 0 c.1 c.2 p hpub esM.h tblL hL_inj]
            have hscorr_f' : ((esM.h.book 0).getD {}).sCorr = false := hscorr_f
            simp only [Option.map_some, _root_.CryptoGames.FSAEAD.withPub, StateT.run_bind,
              StateT.run_get, pure_bind, Bool.true_and, hscorr_f', Bool.not_false,
              decide_eq_true hcnt_lt, ↓reduceIte, StateT.run_modify, StateT.run_pure, abortE,
              simulateQ_pure]
            exact leAdd_of_la_one (evalDist_runMulti0_true_eq_one_of_lfWin C Dh encPt encT idOf qep
              l t (cont none) { esM with h := { esM.h with lfWin := true }, abort := true }
              (fun _ => false, Function.update tblL 0 sL') rfl rfl)
          · cases hrcv : (d2FS).receive rs0 c.1 c.2 with
            | none =>
              rw [hrcv] at hinj_cases; obtain ⟨sM', sL', hM_inj, hL_inj, hinv'⟩ := hinj_cases
              rw [liftFSMulti_inject_some_eval C encT idOf false 0 c.1 c.2 p hpub esM.h tblM hM_inj,
                  liftFSMulti_inject_some_eval C encT idOf true 0 c.1 c.2 p hpub esM.h tblL hL_inj]
              simp only [Option.map_some, _root_.CryptoGames.FSAEAD.withPub, StateT.run_pure,
                pure_bind, simulateQ_pure]
              exact hnext true (some .rejected) esL esM (Function.update tblM 0 sM')
                (Function.update tblL 0 sL') ss0 rs0
                { hs with hinv := by simpa [Function.update_self] using hinv' }
            | some rim =>
              rcases rim with ⟨rs', idxOut, pmOut⟩; rw [hrcv] at hinj_cases
              obtain ⟨sM', sL', hM_inj, hL_inj, hle_cnt, hpm_fst, hinv'⟩ := hinj_cases
              have hwp : _root_.CryptoGames.FSAEAD.withPub p (.accepted idxOut (some pmOut.2)) =
                  .accepted idxOut (some pmOut) := by
                rcases pmOut with ⟨p1, p2⟩; dsimp at hpm_fst; subst hpm_fst; rfl
              have hlf_not : ((!((esM.h.book 0).getD {}).sCorr) &&
                  decide (((esM.h.book 0).getD {}).fsCount < idxOut)) = false := by
                cases hsc : ((esM.h.book 0).getD {}).sCorr
                · simp [Nat.not_lt.mpr (hle_cnt hsc)]
                · simp
              rw [liftFSMulti_inject_some_eval C encT idOf false 0 c.1 c.2 p hpub esM.h tblM hM_inj,
                  liftFSMulti_inject_some_eval C encT idOf true 0 c.1 c.2 p hpub esM.h tblL hL_inj]
              simp only [Option.map_some, hwp, StateT.run_bind, StateT.run_get, StateT.run_modify,
                StateT.run_pure, pure_bind, Bool.false_and, Bool.false_eq_true, hlf_not, ↓reduceIte,
                Option.map_none, Option.getD_none, simulateQ_pure, hqep_f]
              rw [_root_.CryptoGames.SM.Construction.DeliverForge.eraseSt_trivB1_l11 hs.herase.symm t
                ⟨P.other, t, idxOut⟩]
              cases htriv : trivB1 t esL.g ⟨P.other, t, idxOut⟩ with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, hinjFull]
                exact leAdd_of_le_main (both_win_leOne C Dh encPt encT idOf qep l t k_fs
                  (cont (some .rejected)) _ _ (fun _ => false, Function.update tblM 0 sM') hs.habL
                  hs.habM rfl rfl herase_win)
              | true =>
                have hs' := dir2Sync_accept_at_t hs hsnd_le γ' σ' idxOut hinv'
                dsimp only at hs'; rw [← hPo, ← hPr] at hs'
                simp only [↓reduceIte, commitE, hooksLocalFixed, hooksFSMulti, StateT.run_bind,
                  liftH_run_eq, StateT.run_pure, pure_bind, StateT.run_modify, Function.update_idem,
                  accept_update_self, simulateQ_pure]
                exact hnext true (some (.accepted t idxOut (some pmOut))) _ _
                  (Function.update tblM 0 sM') (Function.update tblL 0 sL') ss0 rs' hs'

private theorem dir2_injectE {phase1 : Bool} {ss0 rs0 esL esM tblM tblL}
    (P : Party) (c : Header Pt × Ct32) (cont : Option (RecvResult (MsgPt ℓ)) → CompDF Pt ℓ)
    (hs : D2S phase1 ss0 rs0 esL esM tblM tblL)
    (hnext : ∀ phase1' u esL' esM' tblM' tblL' ss0' rs0',
      D2S phase1' ss0' rs0' esL' esM' tblM' tblL' →
      LePhase phase1' (d2Loc (cont u) esL') (d2Mul false (cont u) esM' (fun _ => false, tblM'))
        (d2Mul true (cont u) esM' (fun _ => false, tblL'))) :
    LePhase phase1 (simulateQ lImpl ((injectEB1 (d2HkL) qep t
        (⟨true, some (l - 1), t⟩ : Mode).cfg (P, c)).run esL) >>=
        fun r => d2Loc (cont r.1) r.2)
      ((simulateQ (d2Imp false) ((injectEB1 (d2HkM false)
        qep t (⟨true, some (l - 1), t⟩ : Mode).cfg (P, c)).run esM)).run (fun _ => false, tblM) >>=
        fun r => d2Mul false (cont r.1.1) r.1.2 r.2)
      ((simulateQ (d2Imp true) ((injectEB1 (d2HkM true)
        qep t (⟨true, some (l - 1), t⟩ : Mode).cfg (P, c)).run esM)).run (fun _ => false, tblL) >>=
        fun r => d2Mul true (cont r.1.1) r.1.2 r.2) := by
  have hin_eq := eraseSt_inTransit hs.herase.symm P.other c
  have htL : esM.g.tL = esL.g.tL := congrArg GameState.tL hs.herase.symm
  have hep : esM.g.epoch = esL.g.epoch := congrArg GameState.epoch hs.herase.symm
  have hsafe_eq : esM.g.safeInj 2 = esL.g.safeInj 2 := by simp only [GameState.safeInj, htL, hep]
  cases hin : esL.g.inTransit P.other c with
  | some r =>
    unfold injectEB1
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hin_eq, hin, Option.isSome_some,
      Bool.or_true, Bool.true_or, ↓reduceIte, StateT.run_pure, simulateQ_pure]
    exact hnext phase1 none esL esM tblM tblL ss0 rs0 hs
  | none =>
    cases hsafe : esL.g.safeInj 2 with
    | false =>
      unfold injectEB1
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hsafe_eq, hsafe, Bool.not_false,
        Bool.or_true, ↓reduceIte, StateT.run_pure, simulateQ_pure]
      exact hnext phase1 none esL esM tblM tblL ss0 rs0 hs
    | true =>
      have htcur_eq := (hs.htcurM P).trans (hs.htcurL P).symm
      cases hsends : P.sendsIn c.1.1 with
      | true =>
        unfold injectEB1
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hs.habL, hs.habM, hs.hwinL, hs.hwinM,
          hin_eq, hin, Option.isSome_none, hsafe_eq, hsafe, Bool.not_true, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte, vRecv, hs.hidL P, hs.hidM P, hsends, Bool.true_or,
          liftH_run_eq, StateT.run_pure, simulateQ_pure, estate_eta_false esL hs.habL,
          estate_eta_false esM hs.habM]
        exact hnext phase1 (some .rejected) esL esM tblM tblL ss0 rs0 hs
      | false =>
        by_cases hgt : (esL.g.st P).tcur + 1 < c.1.1
        · have hdL : decide ((esL.g.st P).tcur + 1 < c.1.1) = true := decide_eq_true hgt
          have hdM : decide ((esM.g.st P).tcur + 1 < c.1.1) = true := by rw [htcur_eq]; exact hdL
          unfold injectEB1
          simp only [StateT.run_bind, StateT.run_get, pure_bind, hs.habL, hs.habM, hs.hwinL,
            hs.hwinM, hin_eq, hin, Option.isSome_none, hsafe_eq, hsafe, Bool.not_true, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, vRecv, hdL, hdM, Bool.or_true, liftH_run_eq,
            StateT.run_pure, simulateQ_pure, estate_eta_false esL hs.habL,
            estate_eta_false esM hs.habM]
          exact hnext phase1 (some .rejected) esL esM tblM tblL ss0 rs0 hs
        · have hcL : ((esL.g.st P).id.sendsIn c.1.1 ||
              decide ((esL.g.st P).tcur + 1 < c.1.1)) = false := by simp [hs.hidL P, hsends, hgt]
          have hcM : ((esM.g.st P).id.sendsIn c.1.1 ||
              decide ((esM.g.st P).tcur + 1 < c.1.1)) = false := by
            simp [hs.hidM P, htcur_eq, hsends, hgt]
          rw [injectEB1_to_tail _ qep ⟨true, some (l - 1), t⟩ P c esL hs.habL hs.hwinL hin hsafe
                hcL,
              injectEB1_to_tail _ qep ⟨true, some (l - 1), t⟩ P c esM hs.habM hs.hwinM
                (hin_eq.trans hin) (hsafe_eq.trans hsafe) hcM,
              injectEB1_to_tail _ qep ⟨true, some (l - 1), t⟩ P c esM hs.habM hs.hwinM
                (hin_eq.trans hin) (hsafe_eq.trans hsafe) hcM]
          exact dir2_injectTail C Dh encPt encT idOf qep l t k_fs P c cont hs hin hsends
            (Nat.le_of_not_lt hgt) hnext

private theorem dir2_deliverForgeE {phase1 : Bool} {ss0 rs0 esL esM tblM tblL}
    (P : Party) (c c' : Header Pt × Ct32) (cont : Option (RecvResult (MsgPt ℓ)) → CompDF Pt ℓ)
    (hs : D2S phase1 ss0 rs0 esL esM tblM tblL)
    (hnext : ∀ phase1' u esL' esM' tblM' tblL' ss0' rs0',
      D2S phase1' ss0' rs0' esL' esM' tblM' tblL' →
      LePhase phase1' (d2Loc (cont u) esL') (d2Mul false (cont u) esM' (fun _ => false, tblM'))
        (d2Mul true (cont u) esM' (fun _ => false, tblL'))) :
    LePhase phase1 (simulateQ lImpl ((deliverForgeEB1 (d2HkL) qep t
        (⟨true, some (l - 1), t⟩ : Mode).cfg (P, c, c')).run esL) >>=
        fun r => d2Loc (cont r.1) r.2)
      ((simulateQ (d2Imp false) ((deliverForgeEB1 (d2HkM
        false) qep t (⟨true, some (l - 1), t⟩ : Mode).cfg (P, c, c')).run esM)).run
        (fun _ => false, tblM) >>=
        fun r => d2Mul false (cont r.1.1) r.1.2 r.2)
      ((simulateQ (d2Imp true) ((deliverForgeEB1 (d2HkM
        true) qep t (⟨true, some (l - 1), t⟩ : Mode).cfg (P, c, c')).run esM)).run
        (fun _ => false, tblL) >>=
        fun r => d2Mul true (cont r.1.1) r.1.2 r.2) := by
  have hin_eq := eraseSt_inTransit hs.herase.symm P.other c
  cases hin : esL.g.inTransit P.other c with
  | none =>
    unfold deliverForgeEB1
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hs.habL, hs.habM, hs.hwinL, hs.hwinM,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte, hin_eq, hin, StateT.run_pure, simulateQ_pure]
    exact hnext phase1 none esL esM tblM tblL ss0 rs0 hs
  | some r =>
    have hin'_eq := eraseSt_inTransit hs.herase.symm P.other c'
    have hcomp_eq : esM.g.comp = esL.g.comp := congrArg GameState.comp hs.herase.symm
    cases hin' : esL.g.inTransit P.other c' with
    | some r' =>
      unfold deliverForgeEB1
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hs.habL, hs.habM, hs.hwinL, hs.hwinM,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte, hin_eq, hin, hin'_eq, hin', Option.isSome_some,
        Bool.true_or, StateT.run_pure, simulateQ_pure]
      exact hnext phase1 none esL esM tblM tblL ss0 rs0 hs
    | none =>
      cases hguard : (esL.g.comp.contains r.pos || (c.1 != c'.1)) with
      | true =>
        have hgL : ((esL.g.inTransit P.other c').isSome || esL.g.comp.contains r.pos ||
            (c.1 != c'.1)) = true := by rw [hin', Option.isSome_none, Bool.false_or]; exact hguard
        have hgM : ((esM.g.inTransit P.other c').isSome || esM.g.comp.contains r.pos ||
            (c.1 != c'.1)) = true := by
          rw [hin'_eq, hin', hcomp_eq, Option.isSome_none, Bool.false_or]; exact hguard
        unfold deliverForgeEB1
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hs.habL, hs.habM, hs.hwinL, hs.hwinM,
          Bool.or_self, Bool.false_eq_true, ↓reduceIte, hin_eq, hin, hgL, hgM, StateT.run_pure,
          simulateQ_pure]
        exact hnext phase1 none esL esM tblM tblL ss0 rs0 hs
      | false =>
        have hc_hdr : c.1 = c'.1 := by simpa [bne_iff_ne] using (Bool.or_eq_false_iff.mp hguard).2
        obtain ⟨hr_mem, hr_snd, hr_ct⟩ := inTransit_mem_trans hin
        have hr_wf := hs.htrans_wf r hr_mem
        have hr_ep : r.pos.epoch = c'.1.1 := by rw [← hc_hdr, ← hr_ct, hr_wf.1]
        have hsends_f := (sendsIn_false_iff_other_senderOf P c'.1.1).mpr
          (by rw [← hr_ep, ← hr_snd, hr_wf.2])
        have htcur_eq := (hs.htcurM P).trans (hs.htcurL P).symm
        by_cases hgt : (esL.g.st P).tcur + 1 < c'.1.1
        · have hgL : ((esL.g.inTransit P.other c').isSome || esL.g.comp.contains r.pos ||
              (c.1 != c'.1)) = false := by rw [hin', Option.isSome_none, Bool.false_or]; exact hguard
          have hgM : ((esM.g.inTransit P.other c').isSome || esM.g.comp.contains r.pos ||
              (c.1 != c'.1)) = false := by
            rw [hin'_eq, hin', hcomp_eq, Option.isSome_none, Bool.false_or]; exact hguard
          have hdL : decide ((esL.g.st P).tcur + 1 < c'.1.1) = true := decide_eq_true hgt
          have hdM : decide ((esM.g.st P).tcur + 1 < c'.1.1) = true := by rw [htcur_eq]; exact hdL
          unfold deliverForgeEB1
          simp only [StateT.run_bind, StateT.run_get, pure_bind, hs.habL, hs.habM, hs.hwinL,
            hs.hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hin_eq, hin, hgL, hgM, vRecv,
            hdL, hdM, Bool.or_true, liftH_run_eq, StateT.run_pure, simulateQ_pure,
            estate_eta_false esL hs.habL, estate_eta_false esM hs.habM]
          exact hnext phase1 (some .rejected) esL esM tblM tblL ss0 rs0 hs
        · have hcL : ((esL.g.st P).id.sendsIn c'.1.1 ||
              decide ((esL.g.st P).tcur + 1 < c'.1.1)) = false := by simp [hs.hidL P, hsends_f, hgt]
          have hcM : ((esM.g.st P).id.sendsIn c'.1.1 ||
              decide ((esM.g.st P).tcur + 1 < c'.1.1)) = false := by
            simp [hs.hidM P, htcur_eq, hsends_f, hgt]
          have hguardM : (esM.g.comp.contains r.pos || (c.1 != c'.1)) = false := by
            rw [hcomp_eq]; exact hguard
          rw [deliverForgeEB1_to_tail _ qep ⟨true, some (l - 1), t⟩ P c c' r esL hs.habL hs.hwinL
                hin hin' hguard hr_ep hcL,
              deliverForgeEB1_to_tail _ qep ⟨true, some (l - 1), t⟩ P c c' r esM hs.habM hs.hwinM
                (hin_eq.trans hin) (hin'_eq.trans hin') hguardM hr_ep hcM,
              deliverForgeEB1_to_tail _ qep ⟨true, some (l - 1), t⟩ P c c' r esM hs.habM hs.hwinM
                (hin_eq.trans hin) (hin'_eq.trans hin') hguardM hr_ep hcM]
          exact dir2_injectTail C Dh encPt encT idOf qep l t k_fs P c' cont hs hin' hsends_f
            (Nat.le_of_not_lt hgt) hnext

private theorem dir2_run {phase1 : Bool} {ss0 rs0 esL esM tblM tblL}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6) (ht2 : 2 ≤ t) (hl : l = t - 1)
    (oa : CompDF Pt ℓ) (hsh : SendMsgsOkDF (fun m : MsgPt ℓ => atomicShortPubB m.1) oa)
    (hs : D2S phase1 ss0 rs0 esL esM tblM tblL) :
    LePhase phase1 (d2Loc oa esL) (d2Mul false oa esM (fun _ => false, tblM))
      (d2Mul true oa esM (fun _ => false, tblL)) := by
  induction oa using OracleComp.inductionOn generalizing phase1 esL esM tblM tblL ss0 rs0 with
  | pure a =>
    dsimp only [dir2RunLoc]; rw [runLocAtFixedDFShiftedDir2Paper_pure, runMulti0_pure, runMulti0_pure]
    exact lePhase_of_lhs_zero (by simp [authOut, hs.hwinL])
  | query_bind q cont ih =>
    have ⟨hok_send, hsh'⟩ := sendMsgsOkDF_query_bind (fun m : MsgPt ℓ => atomicShortPubB m.1) q cont hsh
    dsimp only [dir2RunLoc]
    rw [runLocAtFixedDFShiftedDir2Paper_query_bind,
        runMulti0_query_bind C Dh encPt encT idOf qep l t false q cont esM (fun _ => false, tblM),
        runMulti0_query_bind C Dh encPt encT idOf qep l t true q cont esM (fun _ => false, tblL)]
    unfold stepLFixedDFShiftedDir2Paper
    rcases q with n | (((((⟨P, m, rc⟩ | ⟨P, m₀, m₁, rc⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
    · have hL : (implEDFShiftedB1 l (d2HkL) (2 + 0) qep
          (d2FS).maxSkip (⟨false, some (l - 1), t⟩ : Mode).tStar
          (moAuth ⟨false, some (l - 1), t⟩).cfg (moAuth ⟨false, some (l - 1), t⟩).policy
          (.inl n)).run esL =
        (liftM (OracleSpec.query
          (spec := unifSpec + _root_.CryptoGames.SM.Construction.AuthL11.nilSpec) (.inl n)) >>=
          fun u => pure (u, esL)) := by simp [implEDFShiftedB1, QueryImpl.add_apply_inl, coinsE]
      have hM : ∀ la, (implEDFShiftedPaperGen true l (d2HkM la) 2 qep
          maxForwardJumps t (⟨true, some (l - 1), t⟩ : Mode).cfg
          (⟨true, some (l - 1), t⟩ : Mode).policy (.inl n)).run esM =
        (liftM (OracleSpec.query
          (spec := unifSpec + FSMultiSpec SS256 RS256 Pt (MsgPt ℓ) Ct32) (.inl n)) >>=
          fun u => pure (u, esM)) := fun _ => by
        simp [implEDFShiftedPaperGen, QueryImpl.add_apply_inl, coinsE]
      rw [hL, hM false, hM true, simulateQ_query_bind, simulateQ_query_bind, simulateQ_query_bind]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift, lImpl,
        QueryImpl.add_apply_inl, QueryImpl.ofLift_apply, simulateQ_pure, StateT.run_bind,
        StateT.run_pure, pubFsMultiImpl_inl_run, bind_assoc, pure_bind]
      exact lePhase_bind (liftM (OracleSpec.query (spec := unifSpec) n)) fun u _ => ih u (hsh' u) hs
    · dsimp only [SMSpecDF, _root_.CryptoGames.SM.Construction.DeliverForge.specDF,
        _root_.CryptoGames.SM.specDF, _root_.CryptoGames.SM.spec, Sum.elim_inl, Sum.elim_inr]
        at cont hsh' ih ⊢
      simp only [implEDFShiftedB1, implEDFShiftedPaperGen, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr]
      exact dir2_transmitE C Dh encPt encT idOf qep l t k_fs hℓ ht2 hl P m rc
        (hok_send P m rc rfl) cont hs (fun _ u _ _ _ _ _ _ hs' => ih u (hsh' u) hs')
    · simp only [implEDFShiftedB1, implEDFShiftedPaperGen, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr]
      have hmo : moAuth ⟨false, some (l - 1), t⟩ = (⟨true, some (l - 1), t⟩ : Mode) := rfl
      rw [hmo, Nat.add_zero, challE_auth_run_gen, challE_auth_run_gen, challE_auth_run_gen]
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact ih none (hsh' none) hs
    · simp only [implEDFShiftedB1, implEDFShiftedPaperGen, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr]
      obtain ⟨u, esL', esM', tblM', tblL', rs0', hs', hL, hM, hLa⟩ :=
        dir2_deliverE C Dh encPt encT idOf qep l t k_fs hD hℓ hs P c
      have hmax : (d2FS).maxSkip = maxForwardJumps := rfl
      rw [hmax, hL, hM, pure_bind, pure_bind]
      cases phase1 with
      | false =>
        have hih := ih u (hsh' u) hs'
        simp only [LePhase, Bool.false_eq_true, ↓reduceIte] at hih ⊢
        exact hih
      | true => rw [hLa rfl, pure_bind]; exact ih u (hsh' u) hs'
    · dsimp only [SMSpecDF, _root_.CryptoGames.SM.Construction.DeliverForge.specDF,
        _root_.CryptoGames.SM.specDF, _root_.CryptoGames.SM.spec, Sum.elim_inl, Sum.elim_inr]
        at cont hsh' ih ⊢
      simp only [implEDFShiftedB1, implEDFShiftedPaperGen, injectEGen, ↓reduceIte,
        QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
      exact dir2_injectE C Dh encPt encT idOf qep l t k_fs P c cont hs
        (fun _ u _ _ _ _ _ _ hs' => ih u (hsh' u) hs')
    · simp only [implEDFShiftedB1, implEDFShiftedPaperGen, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr]
      have hmo : (moAuth ⟨false, some (l - 1), t⟩).policy =
          (⟨true, some (l - 1), t⟩ : Mode).policy := rfl
      rw [hmo]
      rcases dir2_corrE_cases C Dh encPt encT idOf qep l t k_fs ht2 hl hs P with
        ⟨esL', hab', hL⟩ | ⟨u, esL', esM', hs', hL, hM⟩ | ⟨u, esL', esM', tblM', hs', hL, hM⟩
      · rw [hL, pure_bind]
        exact lePhase_of_lhs_zero (evalDist_runLocAtFixedDFShiftedDir2Paper_eq_zero_of_dead
          (dhScheme Dh) (d2PRNG) (d2FS) 0 qep l
          ⟨false, some (l - 1), t⟩ 0 k_fs (cont none) esL' (LHSDead.of_abort 0 _ 0 hab'))
      · rw [hL, hM false (fun _ => false, tblM), hM true (fun _ => false, tblL), pure_bind,
          pure_bind, pure_bind]
        exact ih u (hsh' u) hs'
      · rw [hL, hM, pure_bind, pure_bind]
        exact lePhase_of_leOne (ih u (hsh' u) hs')
    · dsimp only [SMSpecDF, _root_.CryptoGames.SM.Construction.DeliverForge.specDF,
        _root_.CryptoGames.SM.specDF, _root_.CryptoGames.SM.spec, Sum.elim_inl, Sum.elim_inr]
        at cont hsh' ih ⊢
      simp only [implEDFShiftedB1, implEDFShiftedPaperGen, deliverForgeEGen, ↓reduceIte,
        QueryImpl.add_apply_inr]
      exact dir2_deliverForgeE C Dh encPt encT idOf qep l t k_fs P c c' cont hs
        (fun _ u _ _ _ _ _ _ hs' => ih u (hsh' u) hs')

end Dir2PrivateHelpers

section LibsignalBridges

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt)

/-- `B1` (`localAuthDFShiftedDir2Paper`) post-PRNG local game bounded by the two-mode
(`la = false` + `la = true`) `multiSessRealWinProb` of `redFSAuthDFShiftedDir2PaperMulti`. -/
theorem localAuthDFShiftedDir2Paper_le_multiSessRealWinProb (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (idOf : Party → IdentityKey) (lam : Pt) (hℓ : ℓ < 10 ^ 6)
    (q qep l t : ℕ) (ht2 : 2 ≤ t) (hl : l = t - 1)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q)
    (hsh : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) :
    let Adv := fun la =>
      multiSessPubToAD protoSignalCodec
        (redFSAuthDFShiftedDir2PaperMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam qep l t la A)
    𝒟[localAuthDFShiftedDir2Paper (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 0 qep l (some (l - 1)) t A] {true} ≤
      multiSessRealWinProb C ℓ encT idOf Adv false +
        multiSessRealWinProb C ℓ encT idOf Adv true := by
  intro Adv
  have _ := And.intro hinj hdum
  let cka := dhScheme Dh
  let prng := CryptoGames.Ratchet.rootPRNG C.F encPt
  let fs := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
  let red := fun la => redFSAuthDFShiftedDir2PaperMulti cka prng fs lam qep l t la A
  have hoff_adv : ∀ la, (Adv la).IsQueryBoundP (fun x => sessOffRange 1 x = true) 0 := fun la =>
    multiSessPubToAD_offRange protoSignalCodec (red la) 1
      (redFSAuthDFShiftedDir2PaperMulti_offRange_one cka prng fs lam ht2 la A)
  refine le_multiSessRealWinProb_of_perKey C ℓ encT idOf Adv _
    (fun ks => localAuthAtFixedDFShiftedDir2Paper cka prng fs lam 0 qep 0 l (ks 0)
      (some (l - 1)) t A) 1 0 ?_ hoff_adv fun ks bs => ?_
  · refine (localAuthDFShiftedDir2Paper_le_at_zero cka prng fs lam q qep l t ht2 A hq).trans ?_
    refine (localAuthAtDFShiftedDir2Paper_le_localAuthAtFixedDFShiftedDir2Paper cka prng fs lam 0
      qep 0 l (some (l - 1)) t A).trans ?_
    simp only [sampleVec, pure_bind]; exact le_rfl
  · rw [simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl _ (red false),
        simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl _ (red true)]
    exact dir2Sync_init C Dh encPt encT idOf qep l t (ks 0) lam ht2 (bs 0)
      (fun i => _root_.CryptoGames.FSAEAD.Thm5.hInit (bs i) (.seed (ks i))) rfl A
      fun _ _ _ _ hs => dir2_run C Dh encPt encT idOf qep l t (ks 0) hD hℓ ht2 hl A hsh hs

end LibsignalBridges

end

end Computational.Proofs.E2E.SessionAuthMultiReal
