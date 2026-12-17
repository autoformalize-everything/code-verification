/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeBase -- proof-setup: allow-public-import
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedInr
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopSlot
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.Fig8SchemeBridge
import Computational.Proofs.E2E.SessionAuthBridge
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11Aux
import Computational.Proofs.CryptoGames.FSAEAD.Theorem5Start
import Computational.Proofs.CryptoGames.FSAEAD.Theorem5Out
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.IndexRestrictions
import Computational.Proofs.ReductionDsl.FsAtomicBoundsBase
import Computational.Proofs.ReductionDsl.SM.Theorem1

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHop

open scoped ENNReal
open OracleSpec OracleComp
open _root_.CryptoGames.LibsignalSM.Proofs.IndexRestrictions (stateT_lift_run query_eq_liftM)
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState ReceiveResult withPub
  corruptSenderQuery deliverQuery injectQuery)
open _root_.CryptoGames.FSAEAD.Thm5 (HSt hp hInit transmitHWith corruptSenderH deliverH injectH
  DG SpecialOps)
open _root_.CryptoGames.SM (Pos GameState Record RecvResult
  healedBy ltOpt maxOpt lastLeakGuessAdmissible)
open _root_.CryptoGames.SM.Construction (PartyState Header SchemeAdversary healEpoch
  FSMultiSpec FSMultiBook mkParties realParty sampleT)
open _root_.CryptoGames.SM.Engine (Hooks HM EState VP Ctx vSend vSendStep1 vSend_eq_bind
  vRecv vRecvStep1 vRecv_eq_bind liftH abortE commitE deliverE injectE)
open _root_.CryptoGames.SM.Construction.AuthL11 (
  eraseSt eraseSt_epoch eraseSt_idx eraseSt_tL eraseSt_trans eraseSt_chall
  eraseSt_win eraseSt_leaks eraseSt_corrs
  eraseSt_safeCh eraseSt_safeInj eraseSt_trivial eraseSt_corrAllowed
  eraseSt_afterCorr eraseSt_record eraseSt_accept sendsIn_other eq_senderOf_of_sendsIn)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32
  dummyKey lChainPRG lAeadR lIdeal lFS lPubOf)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalRoundTripShort
  maxForwardJumps rustLenBound)
open _root_.CryptoVerification.E2E.Signed.SessionFS (fsImpl)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession.Fig8SchemeBridge (badSendMsg_query_bind_step)
open _root_.ReductionDsl (isGameQuery)
open Computational.Proofs.E2E.SessionAuthBridge (multiSessPubToAD)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB atomicShortPubB_imp_shortB)
open Computational.Proofs.SessionCostedFig8.TopAssembly (multiSessRealWinProb)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (postLeak bucketAuthCfg
  hooksLocalBucketAuthMain localAuthBucketMainPar)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeBase (redFSAuthMultiBucketShallow)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedInr (beq_hdr_fig8e
  run_lift_transmit run_lift_inject_none run_lift_inject_some fsRecv_inr_slot
  eager_pubFsMultiImpl_le_multiSessRealWinProb vSendTail vSend_eq_bind_tail
  run_liftH_eq eraseSt_win_true deliverE_run_step1 injectE_run_step1)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthShallowBase (FSMultiBucketAuthState
  liftFSMultiBucket lookupMultiBucketF regSessMultiBucket regSessOptMultiBucket
  validGuessBucketParAuth rootFSMultiBucketAuth hooksFSMultiBucketAuth
  initFSMultiBucketAuth implFSMultiBucketAuth redFSAuthMultiBucket)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow (sIdxMain mSessMain
  healedBy_imp_healEpoch_le sIdxMain_lt_mSessMain sIdxMain_inj healedBy_of_not_postLeak
  receiverOf_eq_of_sender_par ltOpt_of_healedBy_le lFS_receive_eq
  pubFsMultiImpl_corruptSender_run
  LeAdd LeOne leAdd_of_le_main leAdd_of_la_one leOne_of_lhs_zero
  leAdd_bind leAdd_bind_dummy_loc leOne_bind
  sampleVec pubFsMultiImpl pubFsMultiImpl_inl_run)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt (mainParOut
  halted_leOne lfWin_aborted_eq_one cLoc_zero_of_receiver_corr
  SessHSt ActiveSessInv activeSessInv_init
  activeSessInv_corruptSender activeSessInv_transmit activeSessInv_deliver
  activeSessInv_inject_phase2 activeSessInv_inject_phase1)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopSlot (LocalMainSlotState
  sim_sampleT_inl sampleOrSlot lookupLocalSlotF
  rootLocalSlot rootLocalMainSlot hooksLocalSlot hooksLocalMainSlot initLocalSlot
  implLocalSlot implLocalMainSlot localAuthBucketSlot
  localAuthBucketMainSlot keySlotFixedImpl localAuthBucketMainPar_eq_eager_ks
  sim_sampleT_fixed ltOpt_mono_right postLeak_afterCorr
  slot_eq_loc_of_postLeak_or_halted)

/-! ## 0. Shared Types, Coupling Invariant, and Pure Helpers -/

private abbrev Pl (ℓ : ℕ) := LibsignalMsgPublicPart × Plain ℓ
private abbrev Ct := ℕ × LibsignalCiphertextWithSalt32
private abbrev RSnd := RatchetSenderState (BitVec 256)
private abbrev RRcv := RatchetReceiverState (BitVec 256) (BitVec 256)
private abbrev LocVP (Pt : Type) := VP (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) RSnd RRcv
private abbrev SideVP (Pt : Type) :=
  VP (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (RSnd ⊕ ℕ) (RRcv ⊕ ℕ)
private abbrev LocCtx (Pt : Type) (ℓ : ℕ) :=
  Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) RSnd RRcv (Pl ℓ) Ct
private abbrev SideCtx (Pt : Type) (ℓ : ℕ) :=
  Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (RSnd ⊕ ℕ) (RRcv ⊕ ℕ) (Pl ℓ) Ct
private abbrev LocHSt (Pt : Type) := LocalMainSlotState Pt (BitVec 256) (BitVec 256) Pt
private abbrev MultiHSt (Pt : Type) := FSMultiBucketAuthState Pt (BitVec 256) (BitVec 256) Pt Ct
private abbrev ActMap := ℕ → Option (RSnd × RRcv)
private abbrev PubSt (Pt : Type) (ℓ : ℕ) := (ℕ → Bool) × (ℕ → SessHSt Pt ℓ)
private abbrev locFS {Pt : Type} (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) :=
  lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
private abbrev LocESt (Pt : Type) (ℓ : ℕ) := EState (LocVP Pt) (Pl ℓ) (Header Pt × Ct) (LocHSt Pt)
private abbrev SideESt (Pt : Type) (ℓ : ℕ) := EState (SideVP Pt) (Pl ℓ) (Header Pt × Ct) (MultiHSt Pt)
private abbrev Fig8Dom (Pt : Type) (ℓ : ℕ) :=
  unifSpec + _root_.CryptoGames.SM.spec (Fig8St Pt) (Pl ℓ) (BitVec 256) (Fig8C Pt)
private abbrev Fig8Adv (Pt : Type) (ℓ : ℕ) := OracleComp (Fig8Dom Pt ℓ) Bool
private abbrev pubImpl {Pt : Type} [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (ℓ : ℕ) (la : Bool) :=
  pubFsMultiImpl (fsImpl (lIdeal C protoSignalCodec ℓ encT)
    (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la))

private def LePhase (phase1 : Bool) (a b c : ProbComp Bool) : Prop :=
  if phase1 then LeAdd a b c else LeOne a b

private theorem lePhase_of_leOne {phase1 : Bool} {a b c : ProbComp Bool} (h : LeOne a b) :
    LePhase phase1 a b c := by
  cases phase1 with | false => exact h | true => exact leAdd_of_le_main h

private theorem lePhase_of_lhs_zero {phase1 : Bool} {a b c : ProbComp Bool} (h : 𝒟[a] {true} = 0) :
    LePhase phase1 a b c :=
  lePhase_of_leOne (leOne_of_lhs_zero h)

private theorem lePhase_bind {phase1 : Bool} {α : Type} (m : ProbComp α)
    {f g h : α → ProbComp Bool} (hstep : ∀ x ∈ support m, LePhase phase1 (f x) (g x) (h x)) :
    LePhase phase1 (m >>= f) (m >>= g) (m >>= h) := by
  cases phase1 with
  | false => exact leOne_bind m hstep
  | true => exact leAdd_bind m hstep

private theorem sim_sampleT_pubFs_run {Pt : Type} {ℓ : ℕ} {α : Type} [SampleableType α]
    (impl : QueryImpl (_root_.CryptoVerification.E2E.Signed.SessionFS.fsSpec (BitVec 256)
      (BitVec 256) (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32)
      (StateT (SessHSt Pt ℓ) ProbComp)) (st : PubSt Pt ℓ) :
    (simulateQ (pubFsMultiImpl impl) (sampleT (tspec := FSMultiSpec RSnd RRcv Pt (Pl ℓ) Ct) α)).run st =
      (($ᵗ α : ProbComp α) >>= fun a => pure (a, st)) :=
  sim_sampleT_inl (pubFsMultiImpl impl) (pubFsMultiImpl_inl_run impl) st

private structure CoupledInv {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ q qep : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256) (bs : ℕ → Bool) (phase1 : Bool) (rem : ℕ)
    (actEp : ActMap) (esLoc : LocESt Pt ℓ) (esM : SideESt Pt ℓ)
    (tblM tblL : ℕ → SessHSt Pt ℓ) : Prop where
  habort_loc : esLoc.abort = false
  habort_M : esM.abort = false
  hwin_loc : esLoc.g.win = false
  herase : eraseSt esM.g = eraseSt esLoc.g
  hep_le : ∀ Q, esLoc.g.epoch Q ≤ esLoc.g.epoch Q.other + 1
  hep_sends : ∀ Q, esLoc.g.epoch Q.other < esLoc.g.epoch Q → Q.sendsIn (esLoc.g.epoch Q) = true
  hphase1 : phase1 = true → postLeak tL esLoc.g = false ∧ esM.h.lfWin = false
  hphase2 : phase1 = false → ∃ cur, esLoc.g.tL = some cur ∧ ltOpt tL cur = true ∧
    ∀ t0, actEp t0 ≠ none → t0 ≤ cur
  hparty : ∀ P, (esLoc.g.st P).id = P ∧ (esM.g.st P).id = P ∧
    (esLoc.g.st P).tcur = esLoc.g.epoch P ∧ (esM.g.st P).tcur = (esLoc.g.st P).tcur ∧
    (esM.g.st P).γ = (esLoc.g.st P).γ ∧ (esM.g.st P).curCkaMsg = (esLoc.g.st P).curCkaMsg ∧
    (esM.g.st P).root = (esLoc.g.st P).root
  htcur_le : ∀ P, (esLoc.g.st P).tcur + rem ≤ q
  hvR_gt : ∀ P t, (esLoc.g.st P).tcur < t → (esLoc.g.st P).vR t = none ∧ (esM.g.st P).vR t = none
  hvS : ∀ P, match (esLoc.g.st P).vS with
    | none => (esM.g.st P).vS = none ∧ P.sendsIn (esLoc.g.st P).tcur = false
    | some ss => ∃ ts, ts ≤ (esLoc.g.st P).tcur ∧ P.sendsIn ts = true ∧
      (P.sendsIn (esLoc.g.st P).tcur = true → ts = (esLoc.g.st P).tcur) ∧
      match actEp ts with
      | none => (esM.g.st P).vS = some (.inl ss)
      | some (ssA, _) => ss = ssA ∧ (esM.g.st P).vS = some (.inr (sIdxMain q tL ts))
  hvR : ∀ P t, match (esLoc.g.st P).vR t with
    | none => (esM.g.st P).vR t = none
    | some rs => P.sendsIn t = false ∧ t ≤ (esLoc.g.st P).tcur ∧ match actEp t with
      | none => (esM.g.st P).vR t = some (.inl rs)
      | some (_, rsA) => rs = rsA ∧ (esM.g.st P).vR t = some (.inr (sIdxMain q tL t))
  hcache : ∀ t, (esLoc.h.loc.cache t = none ∧ esM.h.cache t = none) ∨
    (1 ≤ t ∧ t ≤ (esLoc.g.st (Party.senderOf t)).tcur ∧ ∃ Tc σc kVal,
      esLoc.h.loc.cache t = some (Tc, σc, kVal) ∧
      match actEp t with
      | none => esM.h.cache t = some (Tc, σc, kVal, none)
      | some (_, rsA) => kVal = ks (sIdxMain q tL t) ∧
          (∃ kM, esM.h.cache t = some (Tc, σc, kM, some (sIdxMain q tL t))) ∧
          ((esLoc.g.st (Party.receiverOf t)).vR t = none →
            rsA = (locFS C ℓ encT idOf).initReceiver kVal))
  hfuture : ∀ t, (esLoc.g.st (Party.senderOf t)).tcur < t →
    actEp t = none ∧ esLoc.h.loc.cache t = none ∧ esM.h.cache t = none ∧
    esLoc.h.loc.fTable t = [] ∧ esM.h.fTable t = [] ∧ esM.h.sessions t = []
  hact : ∀ t0 ssLoc rsLoc, actEp t0 = some (ssLoc, rsLoc) →
    healEpoch tL ≤ t0 ∧ t0 ≤ qep + 1 ∧ validGuessBucketParAuth 1 tL par t0 = true ∧
    t0 ≤ (esLoc.g.st (Party.senderOf t0)).tcur ∧
    let sIdx := sIdxMain q tL t0; let bk := (esM.h.book sIdx).getD {}
    ActiveSessInv C ℓ encT idOf phase1 (ks sIdx) ssLoc rsLoc bk (tblM sIdx) (tblL sIdx) ∧
    ((esLoc.g.st (Party.senderOf t0)).tcur = t0 → esLoc.g.idx (Party.senderOf t0) = bk.fsCount) ∧
    bk.fsTrans = (esLoc.g.trans.filter (fun r => r.pos.epoch == t0)).map
      (fun r => (r.pos.idx, r.ct.1, r.ct.2))
  hunalloc : ∀ sIdx, sIdx < mSessMain q qep tL →
    (∀ t0, healEpoch tL ≤ t0 → sIdxMain q tL t0 = sIdx → actEp t0 = none) →
    esLoc.h.usedSlot sIdx = false ∧ esM.h.book sIdx = none ∧
    tblM sIdx = hInit (bs sIdx) (.seed (ks sIdx)) ∧
    (phase1 = true → tblL sIdx = hInit (bs sIdx) (.seed (ks sIdx)))
  htrans : ∀ r ∈ esLoc.g.trans, r.pos.epoch = r.ct.1.1 ∧
    r.pos.sender = Party.senderOf r.pos.epoch ∧ r.pos.epoch ≤ (esLoc.g.st r.pos.sender).tcur

private theorem sim_slot_pos_run {T Sig I : Type} (ks : ℕ → BitVec 256) (M_sess : ℕ)
    (useSlot : Bool) (sIdx : ℕ) (st : LocalMainSlotState T Sig (BitVec 256) I)
    (hc : (useSlot && decide (sIdx < M_sess) && !st.usedSlot sIdx) = true) :
    simulateQ (keySlotFixedImpl ks) ((sampleOrSlot M_sess useSlot sIdx).run st) =
      pure (ks sIdx, { st with usedSlot := Function.update st.usedSlot sIdx true }) := by
  unfold sampleOrSlot
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hc, ↓reduceIte,
    StateT.run_modify, query_eq_liftM, keySlotFixedImpl]; rfl

private theorem sim_slot_neg_run {T Sig I : Type} (ks : ℕ → BitVec 256) (M_sess : ℕ)
    (useSlot : Bool) (sIdx : ℕ) (st : LocalMainSlotState T Sig (BitVec 256) I)
    (hc : (useSlot && decide (sIdx < M_sess) && !st.usedSlot sIdx) = false) :
    simulateQ (keySlotFixedImpl ks) ((sampleOrSlot M_sess useSlot sIdx).run st) =
      (($ᵗ (BitVec 256) : ProbComp _) >>= fun k => pure (k, st)) := by
  simp only [sampleOrSlot, StateT.run_bind, StateT.run_get, pure_bind, hc, Bool.false_eq_true,
    ↓reduceIte, stateT_lift_run, simulateQ_bind, simulateQ_pure, sim_sampleT_fixed]

private theorem sendsIn_consec_false (P : Party) (t : ℕ) (h : P.sendsIn (t + 1) = true) :
    P.sendsIn t = false := by cases P <;> cases t <;> simp [Party.sendsIn] at h ⊢ <;> omega

private theorem sendsIn_of_succ_false (P : Party) (t : ℕ) (h : P.sendsIn (t + 1) = false) :
    P.sendsIn t = true := by cases P <;> cases t <;> simp [Party.sendsIn] at h ⊢ <;> omega

private theorem maxOpt_ge_right (o : Option ℕ) (x : ℕ) : x ≤ maxOpt o x := by rcases o with _ | y <;> simp [maxOpt]

private theorem other_eq_of_ne {P Q : Party} (h : Q ≠ P) : Q.other = P := by
  cases P <;> cases Q <;> simp_all

private theorem other_eq_senderOf {P : Party} {t : ℕ} (h : P.sendsIn t = false) :
    P.other = Party.senderOf t := by
  cases hPo : P.other.sendsIn t
  · rw [sendsIn_other, h] at hPo; cases hPo
  · exact eq_senderOf_of_sendsIn hPo

private theorem receiverOf_eq_of_not_sendsIn {P : Party} {t : ℕ} (h : P.sendsIn t = false) :
    Party.receiverOf t = P := by
  simp [Party.receiverOf, ← other_eq_senderOf h]

private theorem hdrCt_beq_iff {Pt : Type} [DecidableEq Pt] (a b : Header Pt × Ct) :
    (a == b) = true ↔ a = b := by
  rw [← beq_hdr_fig8e]
  rcases a with ⟨⟨_, _ | _⟩, _, _⟩ <;> rcases b with ⟨⟨_, _ | _⟩, _, _⟩ <;>
    simp [BEq.beq, instBEqOption.beq, Prod.ext_iff]

private theorem find_filter_map_trans {Pt M : Type} [DecidableEq Pt]
    (L : List (Record M (Header Pt × Ct))) (P : Party) (c : Header Pt × Ct)
    (hP : P.other = Party.senderOf c.1.1)
    (htr : ∀ r ∈ L, r.pos.epoch = r.ct.1.1 ∧ r.pos.sender = Party.senderOf r.pos.epoch) :
    ((L.filter (fun r => r.pos.epoch == c.1.1)).map (fun r => (r.pos.idx, r.ct.1, r.ct.2))).find?
      (fun x => x.2 == c) =
    (L.find? (fun r => r.pos.sender == P.other && decide (r.ct = c))).map
      (fun r => (r.pos.idx, r.ct.1, r.ct.2)) := by
  induction L with
  | nil => rfl
  | cons r rs ih =>
    rcases htr r List.mem_cons_self with ⟨hep, hsend⟩
    have ih' := ih fun r' hr' => htr r' (List.mem_cons_of_mem _ hr')
    by_cases hct : r.ct = c
    · subst hct
      have h3 : ((r.ct.1, r.ct.2) == r.ct) = true := (hdrCt_beq_iff _ _).mpr rfl
      simp only [List.filter_cons, List.map_cons, List.find?_cons, hep, hsend, ← hP, h3,
        beq_self_eq_true, decide_true, Bool.and_true, ↓reduceIte, Option.map_some]
    · by_cases he : (r.pos.epoch == c.1.1) = true
      · have hne2 : ((r.ct.1, r.ct.2) == c) = false :=
          Bool.eq_false_iff.mpr fun hb => hct ((hdrCt_beq_iff _ _).mp hb)
        simp [he, hct, hne2, ih']
      · simp only [Bool.not_eq_true] at he; simp [he, hct, ih']

private theorem hfilt_ne {Msg C : Type} (trans : List (Record Msg C)) (P : Party) (ep idx t0 : ℕ)
    (hne : ep ≠ t0) :
    ((trans.filter (fun r' => r'.pos != ⟨P.other, ep, idx⟩)).filter (fun r' => r'.pos.epoch == t0)) =
      trans.filter (fun r' => r'.pos.epoch == t0) := by
  rw [List.filter_comm]; apply List.filter_eq_self.mpr
  intro r' hr'; rw [List.mem_filter, beq_iff_eq] at hr'
  simp only [bne_iff_ne, ne_eq]; intro hp; rw [hp] at hr'; exact hne hr'.2

private theorem hfilt_accept {Msg T C2 : Type} (trans : List (Record Msg (Header T × C2)))
    (P : Party) (ep idx : ℕ) (hP_other : P.other = Party.senderOf ep)
    (htrans : ∀ r' ∈ trans, r'.pos.sender = Party.senderOf r'.pos.epoch)
    {fsTrans : List (ℕ × Header T × C2)}
    (htr_bk : fsTrans = (trans.filter (fun r' => r'.pos.epoch == ep)).map
      (fun r' => (r'.pos.idx, r'.ct.1, r'.ct.2))) :
    (((trans.filter (fun r' => r'.pos != ⟨P.other, ep, idx⟩)).filter
      (fun r' => r'.pos.epoch == ep)).map (fun r' => (r'.pos.idx, r'.ct.1, r'.ct.2))) =
      fsTrans.filter (·.1 != idx) := by
  rw [htr_bk, List.filter_map, List.filter_comm]; congr 1; apply List.filter_congr
  intro r' hr'; rw [List.mem_filter, beq_iff_eq] at hr'
  have hsend' := htrans r' hr'.1; rw [hr'.2, ← hP_other] at hsend'
  rcases r' with ⟨⟨_, _, _⟩, _, _⟩; rcases hr' with ⟨_, rfl⟩
  dsimp only [Function.comp_def] at hsend' ⊢; subst hsend'; rw [Bool.eq_iff_iff]; simp [bne_iff_ne]

section HopSplit

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → List (BitVec 8)}
  {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {ℓ q qep : ℕ}
  {tL : Option ℕ} {par : Bool} {ks : ℕ → BitVec 256} {bs : ℕ → Bool}
  {phase1 : Bool} {rem rem' : ℕ} {actEp : ActMap}
  {esLoc : LocESt Pt ℓ} {esM : SideESt Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}

local notation "fsN" => locFS C ℓ encT idOf
local notation "aeN" => lAeadR C protoSignalCodec ℓ encT idOf
local notation "GN" => lChainPRG C.F
local notation "idN" => lIdeal C protoSignalCodec ℓ encT
local notation "noSpec" => (none : Option (SpecialOps _ _ _ ProbComp))
local notation "hkLocN" =>
  hooksLocalMainSlot (dhScheme Dh) (rootPRNG C.F encPt) fsN 1 q qep (mSessMain q qep tL) tL par
local notation "hkMN" =>
  hooksFSMultiBucketAuth (q + 1) (dhScheme Dh) (rootPRNG C.F encPt) fsN 1 qep true tL par
local notation "pubIN" => pubImpl C encT idOf ℓ
local notation "CInv" => CoupledInv C ℓ q qep encT idOf tL par ks bs

private def runLocCont (oa : Fig8Adv Pt ℓ) (esLoc : LocESt Pt ℓ) (winEp : Option ℕ) : ProbComp Bool :=
  simulateQ (keySlotFixedImpl ks) (do
    let (_, es, we) ← (simulateQ (implLocalMainSlot hkLocN 1 qep (fsN).maxSkip tL) oa).run (esLoc, winEp)
    return mainParOut 3 tL par es we)

private def runSideContSt (la : Bool) (oa : Fig8Adv Pt ℓ)
    (esS : SideESt Pt ℓ) (winEp : Option ℕ) (stP : PubSt Pt ℓ) : ProbComp Bool :=
  Prod.fst <$> (simulateQ (pubIN la) (do
    let (_, es, we) ← (simulateQ (implFSMultiBucketAuth (hkMN la) 1 qep (fsN).maxSkip true tL) oa).run (esS, winEp)
    if la then return es.h.lfWin else return mainParOut 3 tL par es we)).run stP

private def runSideCont (la : Bool) (oa : Fig8Adv Pt ℓ)
    (esS : SideESt Pt ℓ) (winEp : Option ℕ) (tbl : ℕ → SessHSt Pt ℓ) : ProbComp Bool :=
  runSideContSt (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf)
    (ℓ := ℓ) (q := q) (qep := qep) (tL := tL) (par := par) la oa esS winEp (fun _ => false, tbl)

private theorem runSideContSt_eq (la : Bool) (oa : Fig8Adv Pt ℓ)
    (esS : SideESt Pt ℓ) (winEp : Option ℕ) (tbl : ℕ → SessHSt Pt ℓ) :
    runSideContSt (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf)
      (ℓ := ℓ) (q := q) (qep := qep) (tL := tL) (par := par) la oa esS winEp (fun _ => false, tbl) =
    runSideCont (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf)
      (ℓ := ℓ) (q := q) (qep := qep) (tL := tL) (par := par) la oa esS winEp tbl := rfl

local notation "rLoc" => runLocCont (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
  (idOf := idOf) (ℓ := ℓ) (q := q) (qep := qep) (tL := tL) (par := par) (ks := ks)
local notation "rSide" => runSideCont (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
  (idOf := idOf) (ℓ := ℓ) (q := q) (qep := qep) (tL := tL) (par := par)
local notation "rSideSt" => runSideContSt (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
  (idOf := idOf) (ℓ := ℓ) (q := q) (qep := qep) (tL := tL) (par := par)

private theorem activeSessInv_to_phase2 {k : BitVec 256} {ssLoc : RSnd}
    {rsLoc : RRcv} {bk : FSMultiBook Pt Ct} {sM sL sL' : SessHSt Pt ℓ}
    (hinv : ActiveSessInv C ℓ encT idOf phase1 k ssLoc rsLoc bk sM sL) :
    ActiveSessInv C ℓ encT idOf false k ssLoc rsLoc bk sM sL' :=
  let ⟨stR, h⟩ := hinv; ⟨stR, { h with syncRML := fun hp1 => Bool.noConfusion hp1 }⟩

private theorem CoupledInv.mono_rem (hinv : CInv phase1 rem actEp esLoc esM tblM tblL)
    (hrem : rem' ≤ rem) : CInv phase1 rem' actEp esLoc esM tblM tblL :=
  { hinv with htcur_le := fun P => (Nat.add_le_add_left hrem _).trans (hinv.htcur_le P) }

private theorem CoupledInv.hparty_id (h : CInv phase1 rem actEp esLoc esM tblM tblL) (P : Party) :
    (esLoc.g.st P).id = P ∧ (esM.g.st P).id = P := ⟨(h.hparty P).1, (h.hparty P).2.1⟩

private theorem CoupledInv.hparty_tcur (h : CInv phase1 rem actEp esLoc esM tblM tblL) (P : Party) :
    (esLoc.g.st P).tcur = esLoc.g.epoch P ∧ (esM.g.st P).tcur = (esLoc.g.st P).tcur :=
  ⟨(h.hparty P).2.2.1, (h.hparty P).2.2.2.1⟩

private theorem CoupledInv.hparty_base (h : CInv phase1 rem actEp esLoc esM tblM tblL) (P : Party) :
    (esM.g.st P).γ = (esLoc.g.st P).γ ∧ (esM.g.st P).curCkaMsg = (esLoc.g.st P).curCkaMsg ∧
    (esM.g.st P).root = (esLoc.g.st P).root := (h.hparty P).2.2.2.2

private theorem runLocCont_step (i : (Fig8Dom Pt ℓ).Domain)
    (k : (Fig8Dom Pt ℓ).Range i → Fig8Adv Pt ℓ) (esLoc : LocESt Pt ℓ) (winEp : Option ℕ) :
    rLoc (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) i) >>= k) esLoc winEp =
      (do let p ← simulateQ (keySlotFixedImpl ks)
            ((implLocalMainSlot hkLocN 1 qep (fsN).maxSkip tL i).run (esLoc, winEp))
          rLoc (k p.1) p.2.1 p.2.2) := by
  unfold runLocCont; rw [simulateQ_query_bind]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, monadLift_self]
  rw [StateT.run_bind, bind_assoc, simulateQ_bind]

private theorem rLoc_step_pure {i : (Fig8Dom Pt ℓ).Domain}
    {k : (Fig8Dom Pt ℓ).Range i → Fig8Adv Pt ℓ} {esLoc esLoc' : LocESt Pt ℓ}
    {we we' : Option ℕ} {out : (Fig8Dom Pt ℓ).Range i}
    (hstep : (implLocalMainSlot hkLocN 1 qep (fsN).maxSkip tL i).run (esLoc, we) =
      pure (out, (esLoc', we'))) :
    rLoc (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) i) >>= k) esLoc we =
      rLoc (k out) esLoc' we' := by
  rw [runLocCont_step, hstep, simulateQ_pure, pure_bind]

private theorem runSideCont_step (la : Bool) (i : (Fig8Dom Pt ℓ).Domain)
    (k : (Fig8Dom Pt ℓ).Range i → Fig8Adv Pt ℓ) (esS : SideESt Pt ℓ)
    (winEp : Option ℕ) (tbl : ℕ → SessHSt Pt ℓ) :
    rSide la (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) i) >>= k) esS winEp tbl =
      Prod.fst <$> (do
        let p ← (simulateQ (pubIN la)
          ((implFSMultiBucketAuth (hkMN la) 1 qep (fsN).maxSkip true tL i).run
            (esS, winEp))).run (fun _ => false, tbl)
        (simulateQ (pubIN la) (do
          let (_, es, we) ←
            (simulateQ (implFSMultiBucketAuth (hkMN la) 1 qep (fsN).maxSkip true tL) (k p.1.1)).run p.1.2
          if la then return es.h.lfWin else return mainParOut 3 tL par es we)).run p.2) := by
  unfold runSideCont runSideContSt; rw [simulateQ_query_bind]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, monadLift_self]
  rw [StateT.run_bind, bind_assoc, simulateQ_bind, StateT.run_bind]

private theorem rSide_step_pure {la : Bool} {i : (Fig8Dom Pt ℓ).Domain}
    {k : (Fig8Dom Pt ℓ).Range i → Fig8Adv Pt ℓ} {esS esS' : SideESt Pt ℓ}
    {we we' : Option ℕ} {tbl tbl' : ℕ → SessHSt Pt ℓ} {out : (Fig8Dom Pt ℓ).Range i}
    (hstep : (simulateQ (pubIN la) ((implFSMultiBucketAuth (hkMN la) 1 qep (fsN).maxSkip true tL i).run
      (esS, we))).run (fun _ => false, tbl) = pure ((out, (esS', we')), (fun _ => false, tbl'))) :
    rSide la (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) i) >>= k) esS we tbl =
      rSide la (k out) esS' we' tbl' := by
  rw [runSideCont_step, hstep, pure_bind]; rfl

private theorem lfWin_exit_leAdd {cLoc cM : ProbComp Bool} (oa : Fig8Adv Pt ℓ)
    (esL : SideESt Pt ℓ) (winEpL : Option ℕ) (tblL : ℕ → SessHSt Pt ℓ)
    (habort : esL.abort = true) (hlf : esL.h.lfWin = true) :
    LeAdd cLoc cM (rSide true oa esL winEpL tblL) := by
  refine leAdd_of_la_one ?_; unfold runSideCont runSideContSt; simp only [↓reduceIte]
  exact lfWin_aborted_eq_one (hkMN true) 1 qep maxForwardJumps true tL (pubIN true)
    (fun n s => pubFsMultiImpl_inl_run _ n s) oa esL winEpL (fun _ => false, tblL) habort hlf

private theorem halted_exit_leOne (oa : Fig8Adv Pt ℓ) (esLoc : LocESt Pt ℓ) (esM : SideESt Pt ℓ)
    (winEp : Option ℕ) (tblM : ℕ → SessHSt Pt ℓ) (hhalt : (esLoc.abort || esLoc.g.win) = true)
    (habort : esM.abort = esLoc.abort) (herase : eraseSt esM.g = eraseSt esLoc.g) :
    LeOne (rLoc oa esLoc winEp) (rSide false oa esM winEp tblM) := by
  unfold runLocCont runSideCont
  have heq := slot_eq_loc_of_postLeak_or_halted (dhScheme Dh) (rootPRNG C.F encPt) fsN 1 q qep
    (mSessMain q qep tL) tL par ks oa esLoc.g esLoc.h esLoc.abort winEp (Or.inl hhalt)
  change LeOne _ _
  rw [show ({ g := esLoc.g, h := esLoc.h, abort := esLoc.abort } : LocESt Pt ℓ) = esLoc from rfl] at heq
  rw [heq]
  exact halted_leOne (hooksLocalBucketAuthMain (dhScheme Dh) (rootPRNG C.F encPt) fsN 1 qep tL)
    (hkMN false) 1 qep (fsN).maxSkip true tL par (pubIN false) (fun n s => pubFsMultiImpl_inl_run _ n s)
    oa { g := esLoc.g, h := esLoc.h.loc, abort := esLoc.abort } esM winEp (fun _ => false, tblM)
    hhalt habort (eraseSt_win herase) (eraseSt_leaks herase) (eraseSt_corrs herase)

private theorem sIdx_ne_of_act (hinv : CInv phase1 rem actEp esLoc esM tblM tblL)
    {t1 t2 : ℕ} {p1 p2 : RSnd × RRcv} (h1 : actEp t1 = some p1) (h2 : actEp t2 = some p2)
    (hne : t1 ≠ t2) : sIdxMain q tL t1 ≠ sIdxMain q tL t2 := fun heq =>
  hne (sIdxMain_inj q tL (hinv.hact t1 p1.1 p1.2 h1).1 (hinv.hact t2 p2.1 p2.2 h2).1 heq)

private theorem sIdx_ne_of_hun {t0 sIdx : ℕ} (hhe : healEpoch tL ≤ t0) (hne : actEp t0 ≠ none)
    (hun : ∀ t, healEpoch tL ≤ t → sIdxMain q tL t = sIdx → actEp t = none) :
    sIdx ≠ sIdxMain q tL t0 := fun heq => hne (hun t0 hhe heq.symm)

private theorem activeSessInv_transport {k : BitVec 256}
    {ss : RSnd} {rs : RRcv} {bk bk' : FSMultiBook Pt Ct} {sM sM' sL sL' : SessHSt Pt ℓ}
    (h : ActiveSessInv C ℓ encT idOf phase1 k ss rs bk sM sL)
    (hb : bk' = bk) (hm : sM' = sM) (hl : phase1 = true → sL' = sL) :
    ActiveSessInv C ℓ encT idOf phase1 k ss rs bk' sM' sL' := by
  subst hb hm; cases phase1 with
  | false => exact activeSessInv_to_phase2 h
  | true => rw [hl rfl]; exact h

private theorem fsTrans_find_eq (hinv : CInv phase1 rem actEp esLoc esM tblM tblL)
    {P : Party} {c : Fig8C Pt} {ssA : RSnd} {rsLoc : RRcv}
    (hs : P.sendsIn c.1.1 = false) (ha : actEp c.1.1 = some (ssA, rsLoc)) :
    ((esM.h.book (sIdxMain q tL c.1.1)).getD {}).fsTrans.find? (fun x => x.2 == c) =
      (esLoc.g.inTransit P.other c).map (fun r => (r.pos.idx, r.ct.1, r.ct.2)) := by
  rw [(hinv.hact c.1.1 ssA rsLoc ha).2.2.2.2.2.2,
    find_filter_map_trans esLoc.g.trans P c (other_eq_senderOf hs)
      (fun r hr => ⟨(hinv.htrans r hr).1, (hinv.htrans r hr).2.1⟩)]
  rfl

private theorem liftFS_corruptSender_run (sIdx : ℕ) (h : MultiHSt Pt) (tbl : ℕ → SessHSt Pt ℓ)
    {u : Option RSnd} {s' : SessHSt Pt ℓ}
    (hstep : (corruptSenderH GN (hp 0 0 false) () : StateT (SessHSt Pt ℓ) ProbComp _).run
      (tbl sIdx) = pure (u, s')) :
    (simulateQ (pubIN false) ((liftFSMultiBucket sIdx (corruptSenderQuery
      (SenderState := RSnd) (ReceiverState := RRcv) (AssocData := Header Pt) (Message := Pl ℓ)
      (Ciphertext := Ct))).run h)).run (fun _ => false, tbl) =
      pure ((u, h), (fun _ => false, Function.update tbl sIdx s')) := by
  unfold liftFSMultiBucket corruptSenderQuery
  simp only [StateT.run_lift, query_eq_liftM, simulateQ_bind, simulateQ_query, simulateQ_pure,
    OracleQuery.input_query, OracleQuery.cont_query, StateT.run_bind, StateT.run_pure]
  erw [id_map, simulateQ_query, id_map,
    pubFsMultiImpl_corruptSender_run C ℓ encT idOf sIdx tbl hstep, pure_bind]

/-! ## 1. Root Coupling & Transmit Coupling -/

private def RootPost (t0 : ℕ) (stLoc stLoc' : LocHSt Pt) (stM stM' : MultiHSt Pt)
    (kLoc kM : BitVec 256) (optIdx : Option ℕ) : Prop :=
  stLoc'.loc.cache = stLoc.loc.cache ∧ stM'.cache = stM.cache ∧ stM'.book = stM.book ∧
  stM'.lfWin = stM.lfWin ∧
  (∀ t, t ≠ t0 → stLoc'.loc.fTable t = stLoc.loc.fTable t ∧
    stM'.fTable t = stM.fTable t ∧ stM'.sessions t = stM.sessions t) ∧
  ((optIdx = none ∧ kM = kLoc ∧ stLoc'.usedSlot = stLoc.usedSlot) ∨
   (optIdx = some (sIdxMain q tL t0) ∧ healEpoch tL ≤ t0 ∧ t0 ≤ qep + 1 ∧
     validGuessBucketParAuth 1 tL par t0 = true ∧ kLoc = ks (sIdxMain q tL t0) ∧
     stLoc'.usedSlot = Function.update stLoc.usedSlot (sIdxMain q tL t0) true))

local notation "RootP" => RootPost (q := q) (qep := qep) (tL := tL) (par := par) (ks := ks)

private theorem root_coupled_leAdd (t0 : ℕ) (ik0 : Pt) (σ0 : BitVec 256)
    (stLoc : LocHSt Pt) (stM : MultiHSt Pt) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (contLoc : BitVec 256 → BitVec 256 → LocHSt Pt → ProbComp Bool)
    (contM contL : BitVec 256 → BitVec 256 → Option ℕ → MultiHSt Pt → PubSt Pt ℓ → ProbComp Bool)
    (hfLoc : stLoc.loc.fTable t0 = []) (hfM : stM.fTable t0 = []) (hsesM : stM.sessions t0 = [])
    (hun : validGuessBucketParAuth 1 tL par t0 = true → t0 ≤ qep + 1 →
      stLoc.usedSlot (sIdxMain q tL t0) = false)
    (hpost : ∀ σ' kLoc kM optIdx stLoc' stM' stPM' stPL',
      stPM' = (fun _ => false, tblM) → stPL' = (fun _ => false, tblL) →
      RootP t0 stLoc stLoc' stM stM' kLoc kM optIdx →
      LeAdd (contLoc σ' kLoc stLoc') (contM σ' kM optIdx stM' stPM')
        (contL σ' kM optIdx stM' stPL')) :
    LeAdd
      (do let p ← simulateQ (keySlotFixedImpl ks)
            ((rootLocalMainSlot (rootPRNG C.F encPt) 1 q qep
              (mSessMain q qep tL) tL par t0 false ik0 σ0).run stLoc)
          contLoc p.1.1 p.1.2 p.2)
      (do let p ← (simulateQ (pubIN false)
            ((rootFSMultiBucketAuth (T := Pt) (SS := RSnd) (RS := RRcv)
              (M := Pl ℓ) (E := Ct) (rootPRNG C.F encPt) 1 qep tL par t0 false ik0 σ0).run
              stM)).run (fun _ => false, tblM)
          let (optIdx, s2) := regSessOptMultiBucket (q + 1) true tL t0 p.1.1.2.2 p.1.2
          contM p.1.1.1 p.1.1.2.1 optIdx s2 p.2)
      (do let p ← (simulateQ (pubIN true)
            ((rootFSMultiBucketAuth (T := Pt) (SS := RSnd) (RS := RRcv)
              (M := Pl ℓ) (E := Ct) (rootPRNG C.F encPt) 1 qep tL par t0 false ik0 σ0).run
              stM)).run (fun _ => false, tblL)
          let (optIdx, s2) := regSessOptMultiBucket (q + 1) true tL t0 p.1.1.2.2 p.1.2
          contL p.1.1.1 p.1.1.2.1 optIdx s2 p.2) := by
  have hnoop : ∀ σ' k',
      LeAdd (contLoc σ' k' stLoc) (contM σ' k' none stM (fun _ => false, tblM))
        (contL σ' k' none stM (fun _ => false, tblL)) := fun σ' k' =>
    hpost σ' k' k' none stLoc stM _ _ rfl rfl
      ⟨rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
  dsimp only [rootLocalMainSlot, rootLocalSlot, rootFSMultiBucketAuth]
  by_cases hgt : qep + 1 < t0
  · simp only [Bool.false_or, hgt, decide_true, ↓reduceIte, StateT.run_pure, pure_bind,
      simulateQ_pure, regSessOptMultiBucket]
    exact hnoop _ _
  · have hle : t0 ≤ qep + 1 := by omega
    simp only [Bool.false_or, hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hbeq_eq : (tL.isSome && (t0 == healEpoch tL)) = (tL.isSome && decide (t0 = healEpoch tL)) :=
      Bool.eq_iff_iff.mpr (by simp)
    by_cases hvg : validGuessBucketParAuth 1 tL par t0 = true
    · have hhe := healedBy_imp_healEpoch_le tL t0
        (by simp [validGuessBucketParAuth, lastLeakGuessAdmissible] at hvg; exact hvg.1)
      have hnotlt : ¬ (t0 < healEpoch tL) := by omega
      have hc_pos : (true && decide (sIdxMain q tL t0 < mSessMain q qep tL) &&
          !stLoc.usedSlot (sIdxMain q tL t0)) = true := by
        simp [sIdxMain_lt_mSessMain q qep tL par t0 (by simp [hgt]) hvg, hun hvg hle]
      simp only [hvg, ↓reduceIte, hbeq_eq]
      by_cases heqH : (tL.isSome && decide (t0 = healEpoch tL)) = true
      · simp only [heqH, ↓reduceIte, StateT.run_bind, stateT_lift_run, simulateQ_bind,
          bind_assoc, sim_sampleT_fixed, sim_sampleT_pubFs_run, pure_bind, StateT.run_pure,
          simulateQ_pure, sim_slot_pos_run ks _ true _ stLoc hc_pos, regSessOptMultiBucket,
          regSessMultiBucket, hsesM, List.not_mem_nil, List.length_nil, List.nil_append, Nat.add_zero]
        exact leAdd_bind ($ᵗ Pt) fun _ _ => leAdd_bind_dummy_loc ($ᵗ (BitVec 256)) fun _ _ =>
          hpost _ _ _ (some (sIdxMain q tL t0)) _ _ _ _ rfl rfl
            ⟨rfl, rfl, rfl, rfl, fun t hne => ⟨rfl, rfl, by simp [hne]⟩, Or.inr ⟨rfl, hhe, hle, hvg, rfl, rfl⟩⟩
      · simp only [Bool.not_eq_true] at heqH
        simp only [heqH, Bool.false_eq_true, ↓reduceIte, hnotlt, decide_false, Bool.not_false,
          lookupLocalSlotF, lookupMultiBucketF, StateT.run_bind, StateT.run_get, pure_bind,
          hfLoc, hfM, List.lookup_nil, simulateQ_bind, bind_assoc,
          sim_slot_pos_run ks _ true _ stLoc hc_pos, StateT.run_modify, StateT.run_pure,
          simulateQ_pure, stateT_lift_run, sim_sampleT_pubFs_run, regSessOptMultiBucket,
          regSessMultiBucket, hsesM, List.not_mem_nil, List.length_nil, List.nil_append, Nat.add_zero]
        exact leAdd_bind_dummy_loc ($ᵗ (BitVec 256)) fun _ _ =>
          hpost _ _ _ (some (sIdxMain q tL t0)) _ _ _ _ rfl rfl
            ⟨rfl, rfl, rfl, rfl, fun t hne => by simp [hne], Or.inr ⟨rfl, hhe, hle, hvg, rfl, rfl⟩⟩
    · simp only [Bool.not_eq_true] at hvg
      have hc_neg : (false && decide (sIdxMain q tL t0 < mSessMain q qep tL) &&
          !stLoc.usedSlot (sIdxMain q tL t0)) = false := rfl
      simp only [hvg, Bool.false_eq_true, ↓reduceIte, hbeq_eq]
      by_cases heqH : (tL.isSome && decide (t0 = healEpoch tL)) = true
      · simp only [heqH, ↓reduceIte, StateT.run_bind, stateT_lift_run, simulateQ_bind,
          bind_assoc, sim_sampleT_fixed, sim_sampleT_pubFs_run, pure_bind,
          sim_slot_neg_run ks _ false _ stLoc hc_neg, StateT.run_pure, simulateQ_pure,
          regSessOptMultiBucket]
        exact leAdd_bind ($ᵗ Pt) fun _ _ => leAdd_bind ($ᵗ (BitVec 256)) fun _ _ => hnoop _ _
      · simp only [Bool.not_eq_true] at heqH
        simp only [heqH, Bool.false_eq_true, ↓reduceIte]
        by_cases hltH : t0 < healEpoch tL
        · simp only [hltH, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            StateT.run_pure, pure_bind, simulateQ_pure, regSessOptMultiBucket]
          exact hnoop _ _
        · simp only [hltH, decide_false, Bool.not_false, ↓reduceIte, lookupLocalSlotF,
            lookupMultiBucketF, StateT.run_bind, StateT.run_get, pure_bind, hfLoc, hfM,
            List.lookup_nil, simulateQ_bind, bind_assoc,
            sim_slot_neg_run ks _ false _ stLoc hc_neg, StateT.run_modify, StateT.run_pure,
            simulateQ_pure, stateT_lift_run, sim_sampleT_pubFs_run, regSessOptMultiBucket]
          exact leAdd_bind ($ᵗ (BitVec 256)) fun _ _ =>
            hpost _ _ _ none _ _ _ _ rfl rfl
              ⟨rfl, rfl, rfl, rfl, fun t hne => ⟨by simp [hne], by simp [hne], rfl⟩,
                Or.inl ⟨rfl, rfl, rfl⟩⟩

private theorem fsSend_record_coupled (hrt : SignalRoundTripShort protoSignalCodec)
    (hℓ : ℓ + 16 < rustLenBound) (P : Party) (m : Pl ℓ) (hshort : m.1.shortB = true)
    (s₁Loc : LocCtx Pt ℓ) (s₁M : SideCtx Pt ℓ) (vp1Loc : LocVP Pt) (vp1M : SideVP Pt)
    (hLoc1 : LocHSt Pt) (hM1 : MultiHSt Pt) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (herase1 : eraseSt s₁M = eraseSt s₁Loc) (hsends_cur : P.sendsIn (s₁Loc.epoch P) = true)
    (hinv1 : CInv phase1 rem' actEp
      { g := { s₁Loc with st := Function.update s₁Loc.st P vp1Loc }, h := hLoc1, abort := false }
      { g := { s₁M with st := Function.update s₁M.st P vp1M }, h := hM1, abort := false }
      tblM tblL) :
    ∃ vp2Loc vp2M ct hLoc2 hM2 actEp' tblM' tblL',
      simulateQ (keySlotFixedImpl ks) ((vSendTail hkLocN s₁Loc P m vp1Loc).run hLoc1) =
        pure (some (vp2Loc, ct), hLoc2) ∧
      (simulateQ (pubIN false) ((vSendTail (hkMN false) s₁M P m vp1M).run hM1)).run
        (fun _ => false, tblM) = pure ((some (vp2M, ct), hM2), (fun _ => false, tblM')) ∧
      (phase1 = true →
        (simulateQ (pubIN true) ((vSendTail (hkMN true) s₁M P m vp1M).run hM1)).run
          (fun _ => false, tblL) = pure ((some (vp2M, ct), hM2), (fun _ => false, tblL'))) ∧
      let recE : Record (Pl ℓ) (Header Pt × Ct) := ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, ct⟩
      CInv phase1 rem' actEp' { g := s₁Loc.record 3 P vp2Loc recE false, h := hLoc2, abort := false }
        { g := s₁M.record 3 P vp2M recE false, h := hM2, abort := false } tblM' tblL' := by
  let esLoc1 : LocESt Pt ℓ :=
    { g := { s₁Loc with st := Function.update s₁Loc.st P vp1Loc }, h := hLoc1, abort := false }
  let esM1 : SideESt Pt ℓ :=
    { g := { s₁M with st := Function.update s₁M.st P vp1M }, h := hM1, abort := false }
  rcases (by simpa [esLoc1, esM1] using hinv1.hparty P) with ⟨hidL, hidM, htcurL, htcurM, hγ, hcur, hroot⟩
  have hsender_ep : Party.senderOf (s₁Loc.epoch P) = P := (eq_senderOf_of_sendsIn hsends_cur).symm
  have hvSP := hinv1.hvS P; dsimp only [esLoc1, esM1] at hvSP; simp only [Function.update_self] at hvSP
  cases hvL : vp1Loc.vS with
  | none => rw [hvL, htcurL, hsends_cur] at hvSP; exact Bool.noConfusion hvSP.2
  | some ss1 =>
    rw [hvL] at hvSP; rcases hvSP with ⟨ts, _, _, hts_eq, hvM_match⟩
    have hts : ts = s₁Loc.epoch P := by rw [← htcurL]; exact hts_eq (by rw [htcurL]; exact hsends_cur)
    subst hts
    let hdr : Header Pt := (vp1Loc.tcur, vp1Loc.curCkaMsg); let o := (fsN).send ss1 hdr m
    let vp2Loc : LocVP Pt := { vp1Loc with vS := some o.1 }; let ct : Header Pt × Ct := (hdr, o.2)
    let recE : Record (Pl ℓ) (Header Pt × Ct) := ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, ct⟩
    have hst_tcur : ∀ Q, ((s₁Loc.record 3 P vp2Loc recE false).st Q).tcur = (esLoc1.g.st Q).tcur :=
      fun Q => by by_cases hQ : Q = P <;> simp [GameState.record, esLoc1, vp2Loc, hQ]
    have hstL_vR : ∀ Q, ((s₁Loc.record 3 P vp2Loc recE false).st Q).vR = (esLoc1.g.st Q).vR :=
      fun Q => by by_cases hQ : Q = P <;> simp [GameState.record, esLoc1, vp2Loc, hQ]
    have hMkRec : ∀ {vSM' : RSnd ⊕ ℕ} {book' : ℕ → Option (FSMultiBook Pt Ct)} {actEp' : ActMap}
        {tblM' tblL' : ℕ → SessHSt Pt ℓ},
        let vp2M : SideVP Pt := { vp1M with vS := some vSM' }
        let hM2 : MultiHSt Pt := { hM1 with book := book' }
        (∀ t, t ≠ s₁Loc.epoch P → actEp' t = actEp t) →
        ((actEp (s₁Loc.epoch P) = none ∧ actEp' (s₁Loc.epoch P) = none ∧ vSM' = .inl o.1) ∨
         (∃ rsA, actEp (s₁Loc.epoch P) = some (ss1, rsA) ∧
           actEp' (s₁Loc.epoch P) = some (o.1, rsA) ∧ vSM' = .inr (sIdxMain q tL (s₁Loc.epoch P)))) →
        (∀ t0 ss0 rs0, actEp' t0 = some (ss0, rs0) →
          let sIdx := sIdxMain q tL t0; let bk := (book' sIdx).getD {}
          ActiveSessInv C ℓ encT idOf phase1 (ks sIdx) ss0 rs0 bk (tblM' sIdx) (tblL' sIdx) ∧
          (((s₁Loc.record 3 P vp2Loc recE false).st (Party.senderOf t0)).tcur = t0 →
            (s₁Loc.record 3 P vp2Loc recE false).idx (Party.senderOf t0) = bk.fsCount) ∧
          bk.fsTrans = ((s₁Loc.record 3 P vp2Loc recE false).trans.filter
            (fun r => r.pos.epoch == t0)).map (fun r => (r.pos.idx, r.ct.1, r.ct.2))) →
        (∀ sIdx', sIdx' < mSessMain q qep tL →
          (∀ t0, healEpoch tL ≤ t0 → sIdxMain q tL t0 = sIdx' → actEp' t0 = none) →
          book' sIdx' = hM1.book sIdx' ∧ tblM' sIdx' = tblM sIdx' ∧
          (phase1 = true → tblL' sIdx' = tblL sIdx')) →
        CInv phase1 rem' actEp' { g := s₁Loc.record 3 P vp2Loc recE false, h := hLoc1, abort := false }
          { g := s₁M.record 3 P vp2M recE false, h := hM2, abort := false } tblM' tblL' := by
      intro vSM' book' actEp' tblM' tblL' vp2M hM2 haNe hcase hAct' hUn'
      have haIff : ∀ t0, actEp' t0 = none ↔ actEp t0 = none := fun t0 => by
        by_cases ht : t0 = s₁Loc.epoch P
        · subst ht; rcases hcase with ⟨h1, h2, _⟩ | ⟨_, h1, h2, _⟩ <;> simp [h1, h2]
        · rw [haNe t0 ht]
      have hstM_vR : ∀ Q, ((s₁M.record 3 P vp2M recE false).st Q).vR = (esM1.g.st Q).vR :=
        fun Q => by by_cases hQ : Q = P <;> simp [GameState.record, esM1, vp2M, hQ]
      exact { hinv1 with
        herase := eraseSt_record herase1 3 P vp2M vp2Loc recE false
        hphase2 := fun hp2 => let ⟨cur, hc, hlt, hle⟩ := hinv1.hphase2 hp2
          ⟨cur, hc, hlt, fun t0 ha0 => hle t0 fun h0 => ha0 ((haIff t0).mpr h0)⟩
        hparty := fun Q => by
          by_cases hQ : Q = P
          · subst Q; simp [GameState.record, vp2Loc, vp2M, hidL, hidM, htcurL, htcurM, hγ, hcur, hroot]
          · simpa [GameState.record, esLoc1, esM1, hQ] using hinv1.hparty Q
        htcur_le := fun Q => by rw [hst_tcur]; exact hinv1.htcur_le Q
        hvR_gt := fun Q t ht => by
          rw [hst_tcur] at ht; rw [hstL_vR, hstM_vR]; exact hinv1.hvR_gt Q t ht
        hvS := fun Q => by
          by_cases hQ : Q = P
          · subst Q; simp only [GameState.record, Function.update_self, vp2Loc, vp2M]
            refine ⟨s₁Loc.epoch P, by rw [htcurL], hsends_cur, fun _ => htcurL.symm, ?_⟩
            rcases hcase with ⟨_, h2, hv⟩ | ⟨_, _, h2, hv⟩ <;> simp [h2, hv]
          · have hvQ := hinv1.hvS Q; dsimp only [esLoc1, esM1] at hvQ
            simp only [GameState.record, Function.update_of_ne hQ] at hvQ ⊢
            cases hvQL : (s₁Loc.st Q).vS with
            | none => simpa [hvQL] using hvQ
            | some _ =>
              rw [hvQL] at hvQ; rcases hvQ with ⟨tsQ, hleQ, hsendsQ, heqQ, hmQ⟩
              have hne_ts : tsQ ≠ s₁Loc.epoch P := fun h => by
                subst h; exact hQ ((eq_senderOf_of_sendsIn hsendsQ).trans hsender_ep)
              exact ⟨tsQ, hleQ, hsendsQ, heqQ, by simpa [haNe tsQ hne_ts] using hmQ⟩
        hvR := fun Q t => by
          rw [hstL_vR, hstM_vR, hst_tcur]; have hvRt := hinv1.hvR Q t; dsimp only [esLoc1, esM1] at hvRt ⊢
          cases hvRL : (Function.update s₁Loc.st P vp1Loc Q).vR t with
          | none => simpa [hvRL] using hvRt
          | some _ =>
            rw [hvRL] at hvRt; refine ⟨hvRt.1, hvRt.2.1, ?_⟩
            by_cases ht : t = s₁Loc.epoch P
            · subst ht; rcases hcase with ⟨h1, h2, _⟩ | ⟨_, h1, h2, _⟩ <;> simpa [h1, h2] using hvRt.2.2
            · simpa [haNe t ht] using hvRt.2.2
        hcache := fun t => by
          rcases hinv1.hcache t with ⟨hc1, hc2⟩ | ⟨h1, h2, Tc, σc, kVal, hcL, hm⟩
          · exact Or.inl ⟨hc1, hc2⟩
          · refine Or.inr ⟨h1, by rw [hst_tcur]; exact h2, Tc, σc, kVal, hcL, ?_⟩
            have hact_eq : (actEp' t = none ∧ actEp t = none) ∨
                ∃ ssA ssB rsA, actEp t = some (ssA, rsA) ∧ actEp' t = some (ssB, rsA) := by
              by_cases ht : t = s₁Loc.epoch P
              · subst ht; rcases hcase with ⟨h1', h2', _⟩ | ⟨rsA, h1', h2', _⟩
                · exact Or.inl ⟨h2', h1'⟩
                · exact Or.inr ⟨ss1, o.1, rsA, h1', h2'⟩
              · rw [haNe t ht]; cases actEp t with
                | none => exact Or.inl ⟨rfl, rfl⟩ | some p => exact Or.inr ⟨p.1, p.1, p.2, rfl, rfl⟩
            rcases hact_eq with ⟨h2', h1'⟩ | ⟨_, _, _, h1', h2'⟩
            · simpa [h1', h2'] using hm
            · rw [h1'] at hm; rw [h2']; exact ⟨hm.1, hm.2.1, fun hv => hm.2.2 (by rwa [hstL_vR] at hv)⟩
        hfuture := fun t ht => by
          rw [hst_tcur] at ht; rcases hinv1.hfuture t ht with ⟨h1, h2, h3, h4, h5, h6⟩
          exact ⟨(haIff t).mpr h1, h2, h3, h4, h5, h6⟩
        hact := fun t0 ss0 rs0 ha0 => by
          have ha_old : ∃ ss1', actEp t0 = some (ss1', rs0) := by
            by_cases ht : t0 = s₁Loc.epoch P
            · subst ht; rcases hcase with ⟨_, h2, _⟩ | ⟨_, h1, h2, _⟩ <;> [simp [h2] at ha0; (rw [h2] at ha0; cases ha0; exact ⟨ss1, h1⟩)]
            · rw [haNe t0 ht] at ha0; exact ⟨ss0, ha0⟩
          rcases ha_old with ⟨ss1', ha1⟩
          rcases hinv1.hact t0 ss1' rs0 ha1 with ⟨h1, h2, h3, h4, _, _, _⟩
          rcases hAct' t0 ss0 rs0 ha0 with ⟨h5, h6, h7⟩
          exact ⟨h1, h2, h3, by rw [hst_tcur]; exact h4, h5, h6, h7⟩
        hunalloc := fun sIdx' hlt' hun' =>
          let ⟨u1, u2, u3, u4⟩ := hinv1.hunalloc sIdx' hlt' (fun t0 hh0 hs0 => (haIff t0).mp (hun' t0 hh0 hs0))
          let ⟨bE, tME, tLE⟩ := hUn' sIdx' hlt' hun'
          ⟨u1, bE.trans u2, tME.trans u3, fun hp1 => (tLE hp1).trans (u4 hp1)⟩
        htrans := fun r hr => by
          dsimp only [GameState.record] at hr; rw [List.mem_cons] at hr; rcases hr with rfl | hr
          · exact ⟨htcurL.symm, hsender_ep.symm, by rw [hst_tcur]; simp [recE, esLoc1, htcurL]⟩
          · rcases hinv1.htrans r hr with ⟨t1, t2, t3⟩; exact ⟨t1, t2, by rw [hst_tcur]; exact t3⟩ }
    have hActOther : ∀ {book' : ℕ → Option (FSMultiBook Pt Ct)} {tblM' tblL' : ℕ → SessHSt Pt ℓ} {t0 ss0 rs0},
        t0 ≠ s₁Loc.epoch P → actEp t0 = some (ss0, rs0) →
        book' (sIdxMain q tL t0) = hM1.book (sIdxMain q tL t0) →
        tblM' (sIdxMain q tL t0) = tblM (sIdxMain q tL t0) →
        (phase1 = true → tblL' (sIdxMain q tL t0) = tblL (sIdxMain q tL t0)) →
        let sIdx := sIdxMain q tL t0; let bk := (book' sIdx).getD {}
        ActiveSessInv C ℓ encT idOf phase1 (ks sIdx) ss0 rs0 bk (tblM' sIdx) (tblL' sIdx) ∧
        (((s₁Loc.record 3 P vp2Loc recE false).st (Party.senderOf t0)).tcur = t0 →
          (s₁Loc.record 3 P vp2Loc recE false).idx (Party.senderOf t0) = bk.fsCount) ∧
        bk.fsTrans = ((s₁Loc.record 3 P vp2Loc recE false).trans.filter
          (fun r => r.pos.epoch == t0)).map (fun r => (r.pos.idx, r.ct.1, r.ct.2)) :=
      fun {_ _ _ t0 ss0 rs0} hne ha0 hbE htmE htlE => by
        rcases hinv1.hact t0 ss0 rs0 ha0 with ⟨_, _, _, _, h5, h6, h7⟩
        refine ⟨activeSessInv_transport h5 (by rw [hbE]) htmE htlE, fun heq => by
            rw [hst_tcur] at heq
            have hne_P : Party.senderOf t0 ≠ P := fun hp =>
              hne ((htcurL.symm.trans (by simpa [esLoc1, hp] using heq)).symm)
            rw [hbE]; simpa [esLoc1, GameState.record, Function.update_of_ne hne_P] using h6 heq,
          by rw [hbE]; simp [GameState.record, beq_false_of_ne (Ne.symm hne), recE, h7]⟩
    cases ha : actEp (s₁Loc.epoch P) with
    | none =>
      rw [ha] at hvM_match
      refine ⟨vp2Loc, { vp1M with vS := some (.inl o.1) }, ct, hLoc1, hM1, actEp, tblM, tblL,
        by simp [vSendTail, hvL, hooksLocalMainSlot, hooksLocalSlot, hdr, o, vp2Loc, ct],
        by simp [vSendTail, hvM_match, hooksFSMultiBucketAuth, htcurM, hcur, hdr, o, ct],
        fun _ => by simp [vSendTail, hvM_match, hooksFSMultiBucketAuth, htcurM, hcur, hdr, o, ct],
        hMkRec (book' := hM1.book) (fun _ _ => rfl) (Or.inl ⟨ha, ha, rfl⟩)
          (fun t0 ss0 rs0 ha0 => hActOther (fun h => by subst h; rw [ha] at ha0; cases ha0)
            ha0 rfl rfl (fun _ => rfl))
          (fun _ _ _ => ⟨rfl, rfl, fun _ => rfl⟩)⟩
    | some pairA =>
      rcases pairA with ⟨ssA, rsA⟩; rw [ha] at hvM_match; rcases hvM_match with ⟨rfl, hvM_match⟩
      rcases hinv1.hact (s₁Loc.epoch P) ss1 rsA ha with ⟨hhe_ep, _, hvg_ep, _, hact_inv, hidx_eq, htr_eq⟩
      let sIdx := sIdxMain q tL (s₁Loc.epoch P); let bk := (hM1.book sIdx).getD {}
      let vp2M : SideVP Pt := { vp1M with vS := some (.inr sIdx) }
      let actEp' := Function.update actEp (s₁Loc.epoch P) (some (o.1, rsA))
      have hidx_cur : s₁Loc.idx P = bk.fsCount := by
        simpa [esLoc1, hsender_ep] using hidx_eq (by simp [hsender_ep, htcurL])
      have hLoc_tail : simulateQ (keySlotFixedImpl ks) ((vSendTail hkLocN s₁Loc P m vp1Loc).run hLoc1) =
          pure (some (vp2Loc, ct), hLoc1) := by
        simp [vSendTail, hvL, hooksLocalMainSlot, hooksLocalSlot, hdr, o, vp2Loc, ct]
      have hRecAct : ∀ {sCorr' : Bool} {sM' : SessHSt Pt ℓ} {tblL' : ℕ → SessHSt Pt ℓ},
          let bk_fin : FSMultiBook Pt Ct :=
            { bk with sCorr := sCorr', fsCount := bk.fsCount + 1,
                      fsTrans := (bk.fsCount + 1, hdr, o.2) :: bk.fsTrans }
          ActiveSessInv C ℓ encT idOf phase1 (ks sIdx) o.1 rsA bk_fin sM' (tblL' sIdx) →
          (phase1 = true → ∀ sIdx', sIdx' ≠ sIdx → tblL' sIdx' = tblL sIdx') →
          CInv phase1 rem' actEp' { g := s₁Loc.record 3 P vp2Loc recE false, h := hLoc1, abort := false }
            { g := s₁M.record 3 P vp2M recE false,
              h := { hM1 with book := Function.update hM1.book sIdx (some bk_fin) }, abort := false }
            (Function.update tblM sIdx sM') tblL' := fun {sCorr' sM' tblL'} hact_f htblL_ne =>
        let bk_fin : FSMultiBook Pt Ct :=
          { bk with sCorr := sCorr', fsCount := bk.fsCount + 1,
                    fsTrans := (bk.fsCount + 1, hdr, o.2) :: bk.fsTrans }
        hMkRec (book' := Function.update hM1.book sIdx (some bk_fin))
          (fun t ht => by simp [actEp', ht]) (Or.inr ⟨rsA, ha, by simp [actEp'], rfl⟩)
          (fun t0 ss0 rs0 ha0 => by
            by_cases ht0 : t0 = s₁Loc.epoch P
            · subst ht0; simp only [actEp', Function.update_self, Option.some.injEq, Prod.mk.injEq] at ha0
              rcases ha0 with ⟨rfl, rfl⟩
              refine ⟨by simpa [sIdx, bk_fin] using hact_f,
                fun _ => by simp [GameState.record, hsender_ep, hidx_cur, sIdx, bk_fin, recE], ?_⟩
              simp only [GameState.record, sIdx, Function.update_self, Option.getD_some, bk_fin,
                List.filter_cons, recE, beq_self_eq_true, ↓reduceIte, List.map_cons, hidx_cur]
              exact congrArg (_ :: ·) htr_eq
            · simp only [actEp', Function.update_of_ne ht0] at ha0
              have hne := sIdx_ne_of_act hinv1 ha0 ha ht0
              exact hActOther ht0 ha0 (by simp [sIdx, hne]) (by simp [sIdx, hne]) (fun hp1 => htblL_ne hp1 _ hne))
          (fun sIdx' _ hun' => by
            have hne := sIdx_ne_of_hun hhe_ep (by simp [actEp']) hun'
            exact ⟨by simp [sIdx, hne], by simp [sIdx, hne], fun hp1 => htblL_ne hp1 sIdx' hne⟩)
      by_cases hdo_corr : (!(s₁M.safeCh 3 P) && !bk.sCorr) = true
      · have hp1_false : phase1 = false := by
          cases phase1 with | false => rfl | true =>
            have hsafeM : s₁M.safeCh 3 P = true := (eraseSt_safeCh herase1 3 P).trans
              (healedBy_of_not_postLeak tL s₁Loc (s₁Loc.epoch P) (hinv1.hphase1 rfl).1
                ((Bool.and_eq_true _ _).mp hvg_ep).1)
            simp [hsafeM] at hdo_corr
        subst hp1_false
        rcases activeSessInv_corruptSender C ℓ encT idOf hact_inv with ⟨sM_c, hcs_run, hact_c⟩
        let hM_c := { hM1 with book := Function.update hM1.book sIdx (some { bk with sCorr := true }) }
        let tblM_c := Function.update tblM sIdx sM_c
        rcases activeSessInv_transmit C hrt ℓ hℓ encT idOf (by simpa [hM_c, tblM_c] using hact_c)
          hdr m hshort with ⟨sM', _, htrM_run, _, hact_fin⟩
        let bk_fin : FSMultiBook Pt Ct :=
          { bk with sCorr := true, fsCount := bk.fsCount + 1, fsTrans := (bk.fsCount + 1, hdr, o.2) :: bk.fsTrans }
        refine ⟨vp2Loc, vp2M, ct, hLoc1, { hM1 with book := Function.update hM1.book sIdx (some bk_fin) },
          actEp', Function.update tblM sIdx sM', tblL, hLoc_tail, ?_, fun h => Bool.noConfusion h,
          hRecAct (sCorr' := true) (sM' := sM') (tblL' := tblL)
            (activeSessInv_to_phase2 (by simpa [bk_fin, bk, sIdx, hM_c, tblM_c] using hact_fin))
            (fun h => Bool.noConfusion h)⟩
        simp only [vSendTail, hvM_match, hooksFSMultiBucketAuth, htcurM, hcur, StateT.run_bind,
          StateT.run_get, pure_bind, (show 2 + 1 = 3 from rfl), bk, sIdx] at hdo_corr ⊢
        simp only [hdo_corr, ↓reduceIte, StateT.run_bind, simulateQ_bind, bind_assoc]
        rw [liftFS_corruptSender_run sIdx hM1 tblM hcs_run]
        simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, bind_assoc]
        rw [run_lift_transmit C encT idOf false sIdx hdr m hM_c tblM_c (by simpa [tblM_c] using htrM_run)]
        simp [pure_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, htcurM, hcur,
          hM_c, tblM_c, bk_fin, bk, sIdx, vp2M, ct, hdr, o, Function.update_idem]
      · simp only [Bool.not_eq_true] at hdo_corr
        rcases activeSessInv_transmit C hrt ℓ hℓ encT idOf hact_inv hdr m hshort with
          ⟨sM', sL', htrM_run, htrL_run, hact_fin⟩
        let bk_fin : FSMultiBook Pt Ct :=
          { bk with fsCount := bk.fsCount + 1, fsTrans := (bk.fsCount + 1, hdr, o.2) :: bk.fsTrans }
        let tblL' := if phase1 then Function.update tblL sIdx sL' else tblL
        have hM_tx : ∀ la tbl s',
            (transmitHWith idN aeN GN (hp 0 0 la) (DG GN) noSpec ((hdr, m.1), m.2)).run (tbl sIdx) =
              pure (some o.2, s') →
            (simulateQ (pubIN la) ((vSendTail (hkMN la) s₁M P m vp1M).run hM1)).run (fun _ => false, tbl) =
              pure ((some (vp2M, ct), { hM1 with book := Function.update hM1.book sIdx (some bk_fin) }),
                (fun _ => false, Function.update tbl sIdx s')) := fun la tbl s' htrS => by
          simp only [vSendTail, hvM_match, hooksFSMultiBucketAuth, htcurM, hcur, StateT.run_bind,
            StateT.run_get, pure_bind, (show 2 + 1 = 3 from rfl), bk, sIdx] at hdo_corr ⊢
          simp only [hdo_corr, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind,
            Bool.not_true, StateT.run_bind, simulateQ_bind, bind_assoc]
          rw [run_lift_transmit C encT idOf la sIdx hdr m hM1 tbl htrS]
          simp [pure_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, htcurM, hcur,
            bk_fin, bk, sIdx, vp2M, ct, hdr, o]
        refine ⟨vp2Loc, vp2M, ct, hLoc1, { hM1 with book := Function.update hM1.book sIdx (some bk_fin) },
          actEp', Function.update tblM sIdx sM', tblL', hLoc_tail, hM_tx false tblM sM' htrM_run,
          fun hp1 => by simpa [tblL', hp1] using hM_tx true tblL sL' (htrL_run hp1),
          hRecAct (sCorr' := bk.sCorr) (sM' := sM') (tblL' := tblL')
            (activeSessInv_transport hact_fin rfl rfl (fun hp1 => by simp [tblL', hp1]))
            (fun hp1 sIdx' hne => by simp [tblL', hp1, hne])⟩

private theorem epoch_other_eq_of_sendsIn_succ (hinv : CInv phase1 rem actEp esLoc esM tblM tblL)
    {P : Party} (hsends : P.sendsIn (esLoc.g.epoch P + 1) = true) :
    esLoc.g.epoch P.other = esLoc.g.epoch P := by
  have hns := sendsIn_consec_false P _ hsends
  have hge : esLoc.g.epoch P ≤ esLoc.g.epoch P.other := by
    by_contra hlt; rw [hinv.hep_sends P (by omega)] at hns; cases hns
  have hle : esLoc.g.epoch P.other ≤ esLoc.g.epoch P + 1 := by simpa using hinv.hep_le P.other
  by_contra hne
  have heq1 : esLoc.g.epoch P.other = esLoc.g.epoch P + 1 := by omega
  have hso := hinv.hep_sends P.other
    (by have ho : P.other.other = P := by cases P <;> rfl
        rw [ho, heq1]; omega)
  rw [heq1, sendsIn_other] at hso; simp [hsends] at hso

private theorem epMgmt_new_some {gL : LocCtx Pt ℓ} {gM : SideCtx Pt ℓ}
    (herase : eraseSt gM = eraseSt gL) {P : Party} {bad : Bool}
    (hs : P.sendsIn (gL.epoch P + 1) = true) (hq : ¬ qep < gL.epoch P + 1) :
    ∃ s₁L s₁M, gL.epMgmt 3 qep P bad = some s₁L ∧ gM.epMgmt 3 qep P bad = some s₁M ∧
      eraseSt s₁M = eraseSt s₁L ∧ s₁L.st = gL.st ∧ s₁M.st = gM.st ∧
      s₁L.epoch = Function.update gL.epoch P (gL.epoch P + 1) ∧
      s₁L.idx = Function.update gL.idx P 0 ∧ s₁L.trans = gL.trans ∧ s₁L.win = gL.win ∧
      s₁L.tL = (if bad && !(gL.safeCh 3 P) then some (maxOpt gL.tL (gL.epoch P + 1)) else gL.tL) ∧
      s₁M.tL = s₁L.tL := by
  have hep := eraseSt_epoch herase; have hsc := eraseSt_safeCh herase 3 P
  let s0L := if bad && !(gL.safeCh 3 P) then gL.leak (gL.epoch P + 1) else gL
  let s0M := if bad && !(gM.safeCh 3 P) then gM.leak (gM.epoch P + 1) else gM
  let s₁L := { s0L with epoch := Function.update s0L.epoch P (s0L.epoch P + 1), idx := Function.update s0L.idx P 0 }
  let s₁M := { s0M with epoch := Function.update s0M.epoch P (s0M.epoch P + 1), idx := Function.update s0M.idx P 0 }
  refine ⟨s₁L, s₁M, by simp [GameState.epMgmt, hs, hq, s₁L, s0L],
    by simp [GameState.epMgmt, hep, hs, hq, s₁M, s0M], ?_⟩
  dsimp only [s₁L, s₁M, s0L, s0M]; rw [hsc, hep]
  cases (bad && !(gL.safeCh 3 P)) <;>
    refine ⟨by cases gM; cases gL; dsimp only [eraseSt, GameState.leak] at herase ⊢; injection herase; subst_vars; rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [GameState.leak, eraseSt_tL herase]⟩

private theorem midInv_step {phase1' : Bool}
    (hinv : CInv phase1 (rem' + 1) actEp esLoc esM tblM tblL) {P : Party} (coins : BitVec 256)
    (hs_next : P.sendsIn (esLoc.g.epoch P + 1) = true) {s₁Loc : LocCtx Pt ℓ} {s₁M : SideCtx Pt ℓ}
    (herase1 : eraseSt s₁M = eraseSt s₁Loc) (hstL : s₁Loc.st = esLoc.g.st)
    (hstM : s₁M.st = esM.g.st)
    (hep1 : s₁Loc.epoch = Function.update esLoc.g.epoch P (esLoc.g.epoch P + 1))
    (hidx1 : s₁Loc.idx = Function.update esLoc.g.idx P 0) (htr1 : s₁Loc.trans = esLoc.g.trans)
    (hwin1 : s₁Loc.win = esLoc.g.win) {σ' kLoc kM : BitVec 256} {optIdx : Option ℕ}
    {stLoc' : LocHSt Pt} {stM' : MultiHSt Pt}
    (hcase :
      (phase1' = false ∧ postLeak tL s₁Loc = true ∧ stLoc' = esLoc.h ∧ stM' = esM.h ∧
        optIdx = none ∧ kLoc = kM ∧
        ∃ bad : Bool, s₁Loc.tL =
          if bad && !(esLoc.g.safeCh 3 P) then some (maxOpt esLoc.g.tL (esLoc.g.epoch P + 1))
          else esLoc.g.tL) ∨
      (phase1 = true ∧ phase1' = true ∧ postLeak tL s₁Loc = false ∧
        RootP (esLoc.g.epoch P + 1) esLoc.h stLoc' esM.h stM' kLoc kM optIdx)) :
    let t0 := esLoc.g.epoch P + 1; let cOut := (dhScheme Dh).send (esLoc.g.st P).γ coins
    let ssv : RSnd ⊕ ℕ := match optIdx with
      | none => .inl ((fsN).initSender kM) | some sIdx => .inr sIdx
    let vp1Loc : LocVP Pt :=
      { esLoc.g.st P with
        tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1,
        root := σ', vS := some ((fsN).initSender kLoc) }
    let vp1M : SideVP Pt :=
      { esM.g.st P with
        tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1, root := σ', vS := some ssv }
    let hLoc1 : LocHSt Pt := { stLoc' with loc := { stLoc'.loc with
      cache := Function.update stLoc'.loc.cache t0 (some (cOut.2.1, σ', kLoc)) } }
    let hM1 : MultiHSt Pt := { stM' with
      cache := Function.update stM'.cache t0 (some (cOut.2.1, σ', kM, optIdx)) }
    ∃ actEp1, CInv phase1' rem' actEp1
      { g := { s₁Loc with st := Function.update s₁Loc.st P vp1Loc }, h := hLoc1, abort := false }
      { g := { s₁M with st := Function.update s₁M.st P vp1M }, h := hM1, abort := false }
      tblM tblL := by
  intro t0 cOut ssv vp1Loc vp1M hLoc1 hM1
  have hep_other := epoch_other_eq_of_sendsIn_succ hinv hs_next
  have hep_all : ∀ Q, esLoc.g.epoch Q = esLoc.g.epoch P := fun Q => by
    cases P <;> cases Q <;> first | rfl | exact hep_other
  have htcur_all : ∀ Q, (esLoc.g.st Q).tcur = esLoc.g.epoch P := fun Q => by
    rw [(hinv.hparty_tcur Q).1, hep_all Q]
  have hsender_t0 : Party.senderOf t0 = P := (eq_senderOf_of_sendsIn hs_next).symm
  have hact_t0 : actEp t0 = none := (hinv.hfuture t0 (by rw [htcur_all]; omega)).1
  let esLoc1 : LocESt Pt ℓ :=
    { g := { s₁Loc with st := Function.update s₁Loc.st P vp1Loc }, h := hLoc1, abort := false }
  let esM1 : SideESt Pt ℓ :=
    { g := { s₁M with st := Function.update s₁M.st P vp1M }, h := hM1, abort := false }
  have htcur1 : ∀ Q, (esLoc1.g.st Q).tcur = if Q = P then t0 else (esLoc.g.st Q).tcur :=
    fun Q => by by_cases hQ : Q = P <;> simp [esLoc1, vp1Loc, hQ, hstL]
  have htcur_mono : ∀ Q, (esLoc.g.st Q).tcur ≤ (esLoc1.g.st Q).tcur := fun Q => by
    rw [htcur1 Q]; split_ifs with hQ
    · subst Q; rw [(hinv.hparty_tcur P).1]; omega
    · exact le_rfl
  have hmk : ∀ (actEp1 : ActMap),
      stLoc'.loc.cache = esLoc.h.loc.cache → stM'.cache = esM.h.cache → stM'.book = esM.h.book →
      (∀ t, t ≠ t0 → stLoc'.loc.fTable t = esLoc.h.loc.fTable t ∧
        stM'.fTable t = esM.h.fTable t ∧ stM'.sessions t = esM.h.sessions t) →
      (∀ t, t ≠ t0 → actEp1 t = actEp t) →
      (phase1' = true → postLeak tL esLoc1.g = false ∧ stM'.lfWin = false) →
      (phase1' = false → ∃ cur, s₁Loc.tL = some cur ∧ ltOpt tL cur = true ∧
        ∀ t', actEp1 t' ≠ none → t' ≤ cur) →
      (match actEp1 t0 with
        | none => ssv = .inl ((fsN).initSender kLoc) ∧ kM = kLoc ∧ optIdx = none
        | some (ssA, rsA) => (fsN).initSender kLoc = ssA ∧ (fsN).initReceiver kLoc = rsA ∧
            kLoc = ks (sIdxMain q tL t0) ∧ optIdx = some (sIdxMain q tL t0) ∧
            ssv = .inr (sIdxMain q tL t0)) →
      (∀ ss0 rs0, actEp1 t0 = some (ss0, rs0) →
        healEpoch tL ≤ t0 ∧ t0 ≤ qep + 1 ∧ validGuessBucketParAuth 1 tL par t0 = true ∧
        ActiveSessInv C ℓ encT idOf phase1' (ks (sIdxMain q tL t0)) ss0 rs0
          ((stM'.book (sIdxMain q tL t0)).getD {})
          (tblM (sIdxMain q tL t0)) (tblL (sIdxMain q tL t0)) ∧
        ((stM'.book (sIdxMain q tL t0)).getD {}).fsCount = 0 ∧
        ((stM'.book (sIdxMain q tL t0)).getD {}).fsTrans = []) →
      (∀ t' ss0 rs0, actEp t' = some (ss0, rs0) →
        ActiveSessInv C ℓ encT idOf phase1' (ks (sIdxMain q tL t')) ss0 rs0
          ((esM.h.book (sIdxMain q tL t')).getD {})
          (tblM (sIdxMain q tL t')) (tblL (sIdxMain q tL t'))) →
      (∀ sIdx, sIdx < mSessMain q qep tL →
        (∀ t', healEpoch tL ≤ t' → sIdxMain q tL t' = sIdx → actEp1 t' = none) →
        stLoc'.usedSlot sIdx = false ∧ esM.h.book sIdx = none ∧
        tblM sIdx = hInit (bs sIdx) (.seed (ks sIdx)) ∧
        (phase1' = true → tblL sIdx = hInit (bs sIdx) (.seed (ks sIdx)))) →
      ∃ actEp1', CInv phase1' rem' actEp1' esLoc1 esM1 tblM tblL := by
    intro actEp1 hcL_eq hcM_eq hbM_eq hf_other hact_ne hp1' hp2' hnew_m hact_new hact_ph hun'
    refine ⟨actEp1, ?_⟩; dsimp only [esLoc1, esM1]
    have hvRL_eq : ∀ Q, (Function.update s₁Loc.st P vp1Loc Q).vR = (esLoc.g.st Q).vR := fun Q => by
      by_cases hQ : Q = P <;> simp [hQ, vp1Loc, hstL]
    have hvRM_eq : ∀ Q, (Function.update s₁M.st P vp1M Q).vR = (esM.g.st Q).vR := fun Q => by
      by_cases hQ : Q = P <;> simp [hQ, vp1M, hstM]
    exact {
      habort_loc := rfl, habort_M := rfl, hwin_loc := by rw [hwin1]; exact hinv.hwin_loc
      herase := herase1, hphase1 := hp1', hphase2 := hp2'
      hep_le := fun Q => by
        by_cases hQ : Q = P
        · subst Q; simp [hep1, Party.other_ne P, hep_other]
        · simp [hep1, hQ, other_eq_of_ne hQ, hep_all Q]; omega
      hep_sends := fun Q hlt => by
        by_cases hQ : Q = P
        · subst Q; simpa [hep1, t0] using hs_next
        · simp [hep1, hQ, other_eq_of_ne hQ, hep_all Q] at hlt
      hparty := fun Q => by
        by_cases hQ : Q = P
        · subst Q; simp [vp1Loc, vp1M, hep1, t0, hinv.hparty_id P]
        · simpa [hQ, hstL, hstM, hep1] using hinv.hparty Q
      htcur_le := fun Q => by
        have h0 := hinv.htcur_le Q; rw [htcur1 Q]; split_ifs with hQ
        · subst Q; rw [(hinv.hparty_tcur P).1] at h0; omega
        · omega
      hvR_gt := fun Q t ht => by
        rw [hvRL_eq, hvRM_eq]; exact hinv.hvR_gt Q t (Nat.lt_of_le_of_lt (htcur_mono Q) ht)
      hvS := fun Q => by
        by_cases hQ : Q = P
        · subst Q; simp only [Function.update_self, vp1Loc, vp1M]
          refine ⟨t0, le_rfl, hs_next, fun _ => rfl, ?_⟩
          cases ha1 : actEp1 t0 with
          | none => rw [ha1] at hnew_m; exact congrArg some hnew_m.1
          | some _ => rw [ha1] at hnew_m; exact ⟨hnew_m.1, congrArg some hnew_m.2.2.2.2⟩
        · simp only [Function.update_of_ne hQ, hstL, hstM]; have h0 := hinv.hvS Q
          cases hv : (esLoc.g.st Q).vS with
          | none => simpa [hv] using h0
          | some _ =>
            rw [hv] at h0; rcases h0 with ⟨ts, hts_le, hts_sends, hts_eq, hts_m⟩
            have hts_ne : ts ≠ t0 := by rw [htcur_all Q] at hts_le; omega
            exact ⟨ts, hts_le, hts_sends, hts_eq, by simpa [hact_ne ts hts_ne] using hts_m⟩
      hvR := fun Q t => by
        rw [hvRL_eq, hvRM_eq]
        by_cases ht : t = t0
        · subst ht; rcases hinv.hvR_gt Q t0 (by rw [htcur_all Q]; omega) with ⟨hvL0, hvM0⟩
          simp [hvL0, hvM0]
        · have h0 := hinv.hvR Q t
          cases hv : (esLoc.g.st Q).vR t with
          | none => simpa [hv] using h0
          | some _ =>
            rw [hv] at h0; exact ⟨h0.1, Nat.le_trans h0.2.1 (htcur_mono Q),
              by simpa [hact_ne t ht] using h0.2.2⟩
      hcache := fun t => by
        by_cases ht : t = t0
        · subst ht; right
          refine ⟨by omega, by rw [hsender_t0, htcur1 P]; simp, cOut.2.1, σ', kLoc,
            by simp [hLoc1], ?_⟩
          cases ha1 : actEp1 t0 with
          | none => rw [ha1] at hnew_m; rcases hnew_m with ⟨_, rfl, rfl⟩; simp [hM1]
          | some _ =>
            rw [ha1] at hnew_m; rcases hnew_m with ⟨_, hinit, hk, hopt, _⟩
            exact ⟨hk, ⟨kM, by simp [hM1, hopt, t0]⟩, fun _ => hinit.symm⟩
        · rcases hinv.hcache t with ⟨hcL, hcM⟩ | ⟨h1, h2, Tc, σc, kVal, hcL, hrest⟩
          · left; simp [hLoc1, hM1, ht, hcL_eq, hcM_eq, hcL, hcM]
          · right; refine ⟨h1, Nat.le_trans h2 (htcur_mono _), Tc, σc, kVal,
              by simp [hLoc1, ht, hcL_eq, hcL], ?_⟩
            rw [hact_ne t ht]; cases ha : actEp t with
            | none => rw [ha] at hrest; simp [hM1, ht, hcM_eq, hrest]
            | some _ =>
              rw [ha] at hrest; rcases hrest with ⟨hk, ⟨kD, hcM⟩, hinit⟩
              exact ⟨hk, ⟨kD, by simp [hM1, ht, hcM_eq, hcM]⟩, fun hvr => hinit (by rwa [hvRL_eq] at hvr)⟩
      hfuture := fun t ht => by
        have hne : t ≠ t0 := fun heq => by subst heq; rw [hsender_t0, htcur1 P] at ht; simp at ht
        rcases hinv.hfuture t (Nat.lt_of_le_of_lt (htcur_mono _) ht) with
          ⟨ha, hcL, hcM, hfL, hfM, hsM⟩
        rcases hf_other t hne with ⟨hf1, hf2, hf3⟩
        exact ⟨by rw [hact_ne t hne]; exact ha, by simp [hLoc1, hne, hcL_eq, hcL],
          by simp [hM1, hne, hcM_eq, hcM], by simp [hLoc1, hf1, hfL],
          by simp [hM1, hf2, hfM], by simp [hM1, hf3, hsM]⟩
      hact := fun t' ss0 rs0 ha => by
        by_cases ht' : t' = t0
        · subst ht'; rcases hact_new ss0 rs0 ha with ⟨hhe, hqep', hvg, hactI, hcnt0, htr0⟩
          have hfilt : esLoc.g.trans.filter (fun r => r.pos.epoch == t0) = [] :=
            List.filter_eq_nil_iff.mpr fun r hr => by
              rcases hinv.htrans r hr with ⟨_, _, hr_le⟩
              rw [htcur_all] at hr_le; simp only [beq_iff_eq]; omega
          exact ⟨hhe, hqep', hvg, by rw [hsender_t0, htcur1 P]; simp, hactI,
            fun _ => by simp [hM1, t0, hcnt0, hsender_t0, hidx1],
            by simp [hM1, t0, htr0, htr1, hfilt]⟩
        · rw [hact_ne t' ht'] at ha
          rcases hinv.hact t' ss0 rs0 ha with ⟨hhe', hqep', hvg', ht'_le, _, hcnt, htr_eq⟩
          refine ⟨hhe', hqep', hvg', Nat.le_trans ht'_le (htcur_mono _),
            by simpa [esM1, hM1, hbM_eq] using hact_ph t' ss0 rs0 ha, ?_,
            by simpa [esLoc1, esM1, hM1, hbM_eq, htr1] using htr_eq⟩
          intro htcur_eq; by_cases hS : Party.senderOf t' = P
          · rw [hS, htcur1 P] at htcur_eq; simp at htcur_eq; exact absurd htcur_eq.symm ht'
          · rw [htcur1 (Party.senderOf t')] at htcur_eq; simp only [hS, ↓reduceIte] at htcur_eq
            simp only [hM1, hbM_eq, hidx1, Function.update_of_ne hS]; exact hcnt htcur_eq
      hunalloc := fun sIdx hslt hun =>
        let ⟨u1, u2, u3, u4⟩ := hun' sIdx hslt hun; ⟨u1, by simp [hM1, hbM_eq, u2], u3, u4⟩
      htrans := fun r hr => by
        rw [htr1] at hr; let ⟨h1, h2, h3⟩ := hinv.htrans r hr
        exact ⟨h1, h2, Nat.le_trans h3 (htcur_mono _)⟩ }
  rcases hcase with ⟨rfl, hpl1, rfl, rfl, rfl, rfl, bad, htL1⟩ | ⟨rfl, rfl, hpl1, hroot⟩
  · exact hmk actEp rfl rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ => rfl) (fun h => Bool.noConfusion h)
      (fun _ => by
        cases phase1 with
        | false =>
          rcases hinv.hphase2 rfl with ⟨cur0, htL0, hlt0, hle0⟩
          cases hbad : (bad && !(esLoc.g.safeCh 3 P))
          · exact ⟨cur0, by rw [htL1]; simp [hbad, htL0], hlt0, hle0⟩
          · exact ⟨maxOpt (some cur0) t0, by rw [htL1, hbad, htL0]; rfl,
              ltOpt_mono_right tL hlt0 (by simp [maxOpt]),
              fun t' ha' => Nat.le_trans (hle0 t' ha') (by simp [maxOpt])⟩
        | true =>
          cases hbad : (bad && !(esLoc.g.safeCh 3 P))
          · have : postLeak tL s₁Loc = false := by
              simp only [postLeak, htL1, hbad, Bool.false_eq_true, ↓reduceIte]
              simpa [postLeak] using (hinv.hphase1 rfl).1
            rw [this] at hpl1; cases hpl1
          · let cur1 := maxOpt esLoc.g.tL t0
            have hs1_tL : s₁Loc.tL = some cur1 := by rw [htL1]; simp [hbad, cur1, t0]
            refine ⟨cur1, hs1_tL, by simpa [postLeak, hs1_tL] using hpl1, fun t' ha' => ?_⟩
            rcases Option.ne_none_iff_exists'.mp ha' with ⟨⟨_, _⟩, ha_eq⟩
            have ht'_le := (hinv.hact t' _ _ ha_eq).2.2.2.1; rw [htcur_all] at ht'_le
            have := maxOpt_ge_right esLoc.g.tL t0; omega)
      (by simp [hact_t0, ssv]) (fun _ _ ha => by rw [hact_t0] at ha; cases ha)
      (fun t' ss0 rs0 ha => activeSessInv_to_phase2 (hinv.hact t' ss0 rs0 ha).2.2.2.2.1)
      (fun sIdx hslt hun => let ⟨u1, u2, u3, _⟩ := hinv.hunalloc sIdx hslt hun
        ⟨u1, u2, u3, fun h => Bool.noConfusion h⟩)
  · rcases hroot with ⟨hcL_eq, hcM_eq, hbM_eq, hlf_eq, hf_other, hcases⟩
    have hlf0 := (hinv.hphase1 rfl).2
    have hmk1 := fun actEp1 haNe hm hactN hun =>
      hmk actEp1 hcL_eq hcM_eq hbM_eq hf_other haNe
        (fun _ => ⟨by simpa [esLoc1, postLeak] using hpl1, by simp [hlf_eq, hlf0]⟩)
        (fun h => Bool.noConfusion h) hm hactN
        (fun t' ss0 rs0 ha => (hinv.hact t' ss0 rs0 ha).2.2.2.2.1) hun
    rcases hcases with ⟨rfl, rfl, hus_eq⟩ | ⟨rfl, hhe, hle, hvg, rfl, hus_eq⟩
    · exact hmk1 actEp (fun _ _ => rfl) (by simp [hact_t0, ssv]) (fun _ _ ha => by rw [hact_t0] at ha; cases ha)
        (fun sIdx hslt hun => let ⟨u1, u2, u3, u4⟩ := hinv.hunalloc sIdx hslt hun
          ⟨by simp [hus_eq, u1], u2, u3, u4⟩)
    · let sIdx0 := sIdxMain q tL t0
      have hslt0 := sIdxMain_lt_mSessMain q qep tL par t0 (by simp; omega) hvg
      rcases hinv.hunalloc sIdx0 hslt0 (fun t' hhe' heq_s => by
          rw [sIdxMain_inj q tL hhe' hhe heq_s]; exact hact_t0) with
        ⟨_, hb0_none, htblM0, htblL0⟩
      let actEp1 : ActMap :=
        Function.update actEp t0 (some ((fsN).initSender (ks sIdx0), (fsN).initReceiver (ks sIdx0)))
      exact hmk1 actEp1 (fun t ht => by simp [actEp1, ht]) (by simp [actEp1, sIdx0, ssv, t0])
        (fun ss0 rs0 ha => by
          simp only [actEp1, Function.update_self, Option.some.injEq, Prod.mk.injEq] at ha
          rcases ha with ⟨rfl, rfl⟩
          refine ⟨hhe, hle, hvg, ?_, by simp [hbM_eq, sIdx0, hb0_none], by simp [hbM_eq, sIdx0, hb0_none]⟩
          simp only [hbM_eq, sIdx0, hb0_none, Option.getD_none]
          rw [htblM0, htblL0 rfl]; exact activeSessInv_init C ℓ encT idOf true (ks sIdx0) (bs sIdx0))
        (fun sIdx hslt hun => by
          have hne_s := sIdx_ne_of_hun hhe (by simp [actEp1, t0]) hun
          rcases hinv.hunalloc sIdx hslt (fun t' hhe' hs_eq => by
            have ht'_ne : t' ≠ t0 := fun heq => by subst heq; exact hne_s hs_eq.symm
            simpa [actEp1, ht'_ne] using hun t' hhe' hs_eq) with ⟨u1, u2, u3, u4⟩
          exact ⟨by simp [hus_eq, hne_s, u1], u2, u3, u4⟩)

private theorem runLocCont_transmit (P : Party) (m : Pl ℓ) (r : Option (BitVec 256))
    (k : Option (Fig8C Pt) → Fig8Adv Pt ℓ) (esLoc : LocESt Pt ℓ)
    (habort : esLoc.abort = false) (hwin : esLoc.g.win = false) :
    rLoc (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inl (.inl (.inl (P, m, r))))))) >>= k) esLoc none =
    match esLoc.g.epMgmt 3 qep P r.isSome with
    | none => rLoc (k none) esLoc none
    | some s₁ => (do
      let (res, h') ← simulateQ (keySlotFixedImpl ks) ((vSend hkLocN s₁ P (s₁.st P) m none r).run esLoc.h)
      match res with
      | none => rLoc (k none) { esLoc with h := h', abort := true } none
      | some (st', ct) =>
        rLoc (k (some ct)) { g := s₁.record 3 P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, ct⟩ false, h := h', abort := false } none) := by
  unfold runLocCont; rw [simulateQ_bind, simulateQ_query_bind]
  dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
    implLocalMainSlot, implLocalSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, habort, hwin, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  cases esLoc.g.epMgmt 3 qep P r.isSome with
  | none => simp [StateT.run_pure, pure_bind, simulateQ_pure]
  | some s₁ =>
    simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind, simulateQ_bind]
    refine bind_congr fun ⟨res, _⟩ => ?_; cases res with
    | none => simp [StateT.run_set, pure_bind, simulateQ_pure]
    | some _ => rcases esLoc with ⟨_, _, ab⟩; simp at habort; subst habort; simp [StateT.run_set, pure_bind, simulateQ_pure]

private theorem runSideCont_transmit (la : Bool) (P : Party) (m : Pl ℓ) (r : Option (BitVec 256))
    (k : Option (Fig8C Pt) → Fig8Adv Pt ℓ) (esS : SideESt Pt ℓ) (tbl : ℕ → SessHSt Pt ℓ)
    (habort : esS.abort = false) (hwin : esS.g.win = false) :
    rSide la (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inl (.inl (.inl (P, m, r))))))) >>= k) esS none tbl =
    match esS.g.epMgmt 3 qep P r.isSome with
    | none => rSide la (k none) esS none tbl
    | some s₁ => (do
      let ((res, h'), stP') ← (simulateQ (pubIN la) ((vSend (hkMN la) s₁ P (s₁.st P) m none r).run esS.h)).run (fun _ => false, tbl)
      match res with
      | none => rSideSt la (k none) { esS with h := h', abort := true } none stP'
      | some (st', ct) =>
        rSideSt la (k (some ct)) { g := s₁.record 3 P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, ct⟩ false, h := h', abort := false } none stP') := by
  unfold runSideCont runSideContSt; rw [simulateQ_bind, simulateQ_query_bind]
  dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
    implFSMultiBucketAuth, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, habort, hwin, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  cases esS.g.epMgmt 3 qep P r.isSome with
  | none => simp [StateT.run_pure, pure_bind, simulateQ_pure, simulateQ_bind]
  | some s₁ =>
    simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind, simulateQ_bind, map_bind]
    refine bind_congr fun ⟨⟨res, _⟩, _⟩ => ?_; cases res with
    | none => simp [StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure]
    | some _ => rcases esS with ⟨_, _, ab⟩; simp at habort; subst habort; simp [StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure]

attribute [local irreducible] vSendTail in
private theorem vSend_new_none_hm {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {Γ T Sig SS RS M E γV σV ssV rsV HS : Type} [Inhabited E] [SampleableType (BitVec 256)]
    (hk : Hooks TSpec HS Γ T Sig SS RS M E (BitVec 256) γV σV ssV rsV)
    (ctx : Ctx γV T σV ssV rsV M E) (P : Party) (m : M)
    (hStart : hk.startSend ctx P ((ctx.st P).tcur + 1) (ctx.st P).γ (ctx.st P).root none =
      (StateT.lift (sampleT (BitVec 256)) >>= fun coins =>
        hk.startSend ctx P ((ctx.st P).tcur + 1) (ctx.st P).γ (ctx.st P).root (some coins)))
    (hs : (ctx.st P).id.sendsIn ((ctx.st P).tcur + 1) = true) :
    vSend hk ctx P (ctx.st P) m none none =
      (StateT.lift (sampleT (BitVec 256)) >>= fun coins => vSend hk ctx P (ctx.st P) m none (some coins)) := by
  rw [vSend_eq_bind_tail]; conv_rhs => enter [2]; ext coins; rw [vSend_eq_bind_tail]
  dsimp only [vSendStep1]; simp only [hs, ↓reduceIte, hStart, bind_assoc]

attribute [local irreducible] rootLocalSlot vSendTail in
private theorem vSend_loc_new_coins (s₁Loc : LocCtx Pt ℓ) (P : Party) (m : Pl ℓ)
    (coins : BitVec 256) (h : LocHSt Pt) (t0 : ℕ) (ht0 : (s₁Loc.st P).tcur + 1 = t0)
    (hs : (s₁Loc.st P).id.sendsIn t0 = true) :
    let cOut := (dhScheme Dh).send (s₁Loc.st P).γ coins
    simulateQ (keySlotFixedImpl ks) ((vSend hkLocN s₁Loc P (s₁Loc.st P) m none (some coins)).run h) =
      (do let ((σ', kVal), stLoc') ← simulateQ (keySlotFixedImpl ks)
            ((rootLocalMainSlot (rootPRNG C.F encPt) 1 q qep (mSessMain q qep tL) tL par t0
              (postLeak tL s₁Loc) cOut.2.2 (s₁Loc.st P).root).run h)
          let vp1Loc : LocVP Pt :=
            let __st := s₁Loc.st P
            { __st with
              tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1,
              root := σ', vS := some ((fsN).initSender kVal) }
          simulateQ (keySlotFixedImpl ks) ((vSendTail hkLocN s₁Loc P m vp1Loc).run
            { stLoc' with loc := { stLoc'.loc with cache := Function.update stLoc'.loc.cache t0 (some (cOut.2.1, σ', kVal)) } })) := by
  intro cOut
  have h1 : vSend hkLocN s₁Loc P (s₁Loc.st P) m none (some coins) = (do
      let (σ', kVal) ← rootLocalMainSlot (rootPRNG C.F encPt) 1 q qep (mSessMain q qep tL) tL par t0
        (postLeak tL s₁Loc) cOut.2.2 (s₁Loc.st P).root
      modify fun (st : LocHSt Pt) => { st with loc := { st.loc with
        cache := Function.update st.loc.cache t0 (some (cOut.2.1, σ', kVal)) } }
      vSendTail hkLocN s₁Loc P m (let __st := s₁Loc.st P; { __st with
        tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1,
        root := σ', vS := some ((fsN).initSender kVal) })) := by
    rw [vSend_eq_bind_tail]; dsimp only [vSendStep1, hooksLocalMainSlot, hooksLocalSlot, cOut]
    simp only [ht0, hs, ↓reduceIte, bind_assoc, pure_bind]
  rw [h1, StateT.run_bind, simulateQ_bind]
  exact bind_congr fun ⟨⟨_, _⟩, _⟩ => by simp only [StateT.run_bind, StateT.run_modify, pure_bind]

attribute [local irreducible] rootFSMultiBucketAuth regSessOptMultiBucket vSendTail in
private theorem vSend_multi_new_coins (la : Bool) (s₁M : SideCtx Pt ℓ) (P : Party) (m : Pl ℓ)
    (coins : BitVec 256) (h : MultiHSt Pt) (stP : PubSt Pt ℓ) (t0 : ℕ)
    (ht0 : (s₁M.st P).tcur + 1 = t0) (hs : (s₁M.st P).id.sendsIn t0 = true) :
    let cOut := (dhScheme Dh).send (s₁M.st P).γ coins
    (simulateQ (pubIN la) ((vSend (hkMN la) s₁M P (s₁M.st P) m none (some coins)).run h)).run stP =
      (do let (((σ', kVal, sid), s1), stP1) ← (simulateQ (pubIN la) ((rootFSMultiBucketAuth
            (T := Pt) (SS := RSnd) (RS := RRcv) (M := Pl ℓ) (E := Ct) (rootPRNG C.F encPt)
            1 qep tL par t0 (postLeak tL s₁M) cOut.2.2 (s₁M.st P).root).run h)).run stP
          let (optIdx, s2) := regSessOptMultiBucket (q + 1) true tL t0 sid s1
          let ssv : RSnd ⊕ ℕ := match optIdx with | none => .inl ((fsN).initSender kVal) | some sIdx => .inr sIdx
          let vp1M : SideVP Pt := (let __st := s₁M.st P; { __st with tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1, root := σ', vS := some ssv })
          (simulateQ (pubIN la) ((vSendTail (hkMN la) s₁M P m vp1M).run
            { s2 with cache := Function.update s2.cache t0 (some (cOut.2.1, σ', kVal, optIdx)) })).run stP1) := by
  intro cOut
  have h1 : vSend (hkMN la) s₁M P (s₁M.st P) m none (some coins) = (do
      let (σ', kVal, sid) ← rootFSMultiBucketAuth (T := Pt) (SS := RSnd) (RS := RRcv) (M := Pl ℓ) (E := Ct)
        (rootPRNG C.F encPt) 1 qep tL par t0 (postLeak tL s₁M) cOut.2.2 (s₁M.st P).root
      let (s1 : MultiHSt Pt) ← get; let (optIdx, s2) := regSessOptMultiBucket (q + 1) true tL t0 sid s1
      set { s2 with cache := Function.update s2.cache t0 (some (cOut.2.1, σ', kVal, optIdx)) }
      let ssv : RSnd ⊕ ℕ := match optIdx with | none => .inl ((fsN).initSender kVal) | some sIdx => .inr sIdx
      vSendTail (hkMN la) s₁M P m (let __st := s₁M.st P; { __st with tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1, root := σ', vS := some ssv })) := by
    rw [vSend_eq_bind_tail]; dsimp only [vSendStep1, hooksFSMultiBucketAuth, cOut]
    simp only [ht0, hs, ↓reduceIte, bind_assoc, pure_bind]
    exact bind_congr fun ⟨_, _, sid⟩ => bind_congr fun s1 => by cases regSessOptMultiBucket (q + 1) true tL t0 sid s1; rfl
  rw [h1, StateT.run_bind, simulateQ_bind, StateT.run_bind]
  exact bind_congr fun ⟨⟨⟨_, _, _⟩, _⟩, _⟩ => by simp only [StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind]

attribute [local irreducible] rootLocalSlot rootFSMultiBucketAuth regSessOptMultiBucket
  runLocCont runSideCont runSideContSt vSendTail in
private theorem step_transmit_lePhase (hrt : SignalRoundTripShort protoSignalCodec)
    (hℓ : ℓ + 16 < rustLenBound) (P : Party) (m : Pl ℓ) (r : Option (BitVec 256))
    (hshort : m.1.shortB = true) (k : Option (Fig8C Pt) → Fig8Adv Pt ℓ)
    (hinv : CInv phase1 (rem' + 1) actEp esLoc esM tblM tblL)
    (ih : ∀ u p' actEp' esLoc' esM' tblM' tblL', CInv p' rem' actEp' esLoc' esM' tblM' tblL' →
      LePhase p' (rLoc (k u) esLoc' none) (rSide false (k u) esM' none tblM')
        (rSide true (k u) esM' none tblL')) :
    LePhase phase1
      (rLoc (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ)
        (.inr (.inl (.inl (.inl (.inl (P, m, r))))))) >>= k) esLoc none)
      (rSide false (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ)
        (.inr (.inl (.inl (.inl (.inl (P, m, r))))))) >>= k) esM none tblM)
      (rSide true (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ)
        (.inr (.inl (.inl (.inl (.inl (P, m, r))))))) >>= k) esM none tblL) := by
  have hwinM : esM.g.win = false := (eraseSt_win hinv.herase).trans hinv.hwin_loc
  rw [runLocCont_transmit P m r k esLoc hinv.habort_loc hinv.hwin_loc,
      runSideCont_transmit false P m r k esM tblM hinv.habort_M hwinM,
      runSideCont_transmit true P m r k esM tblL hinv.habort_M hwinM]; dsimp only
  by_cases hs_next : P.sendsIn (esLoc.g.epoch P + 1) = true
  · by_cases hqep : qep < esLoc.g.epoch P + 1
    · simp only [GameState.epMgmt, eraseSt_epoch hinv.herase, hs_next, hqep, ↓reduceIte]
      exact ih none phase1 actEp esLoc esM tblM tblL (hinv.mono_rem (Nat.le_succ rem'))
    · rcases epMgmt_new_some hinv.herase hs_next hqep with
        ⟨s₁Loc, s₁M, heL, heM, her1, hstL, hstM, hep1, hidx1, htr1, hwin1, htL1, htLM1⟩
      rw [heL, heM]; dsimp only
      let t0 := esLoc.g.epoch P + 1
      have ht0L : (s₁Loc.st P).tcur + 1 = t0 := by rw [hstL, (hinv.hparty_tcur P).1]
      have hsL : (s₁Loc.st P).id.sendsIn t0 = true := by
        rw [hstL, (hinv.hparty_id P).1]; exact hs_next
      have ht0M : (s₁M.st P).tcur + 1 = t0 := by
        rw [hstM, (hinv.hparty_tcur P).2, (hinv.hparty_tcur P).1]
      have hsM : (s₁M.st P).id.sendsIn t0 = true := by
        rw [hstM, (hinv.hparty_id P).2]; exact hs_next
      let postL (p : Option (LocVP Pt × Fig8C Pt) × LocHSt Pt) : ProbComp Bool :=
        match p.1 with
        | none => rLoc (k none) { esLoc with h := p.2, abort := true } none
        | some (st', ct) => rLoc (k (some ct))
            { g := s₁Loc.record 3 P st' ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, ct⟩ false,
              h := p.2, abort := false } none
      let postS (la : Bool) (p : (Option (SideVP Pt × Fig8C Pt) × MultiHSt Pt) × PubSt Pt ℓ) :
          ProbComp Bool :=
        match p.1.1 with
        | none => rSideSt la (k none) { esM with h := p.1.2, abort := true } none p.2
        | some (st', ct) => rSideSt la (k (some ct))
            { g := s₁M.record 3 P st' ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, ct⟩ false,
              h := p.1.2, abort := false } none p.2
      have hcoins : ∀ (bad : Bool) (coins : BitVec 256),
          s₁Loc.tL = (if bad && !(esLoc.g.safeCh 3 P) then some (maxOpt esLoc.g.tL t0)
            else esLoc.g.tL) →
          LePhase phase1
            (simulateQ (keySlotFixedImpl ks)
              ((vSend hkLocN s₁Loc P (s₁Loc.st P) m none (some coins)).run esLoc.h) >>= postL)
            ((simulateQ (pubIN false)
              ((vSend (hkMN false) s₁M P (s₁M.st P) m none (some coins)).run esM.h)).run
              (fun _ => false, tblM) >>= postS false)
            ((simulateQ (pubIN true)
              ((vSend (hkMN true) s₁M P (s₁M.st P) m none (some coins)).run esM.h)).run
              (fun _ => false, tblL) >>= postS true) := fun bad coins htLb => by
        rw [vSend_loc_new_coins s₁Loc P m coins esLoc.h t0 ht0L hsL,
            vSend_multi_new_coins false s₁M P m coins esM.h (fun _ => false, tblM) t0 ht0M hsM,
            vSend_multi_new_coins true s₁M P m coins esM.h (fun _ => false, tblL) t0 ht0M hsM]
        dsimp only
        let cOut := (dhScheme Dh).send (esLoc.g.st P).γ coins
        by_cases hpl1 : postLeak tL s₁Loc = true
        · refine lePhase_of_leOne ?_
          have hpl1M : postLeak tL s₁M = true := by simp only [postLeak, htLM1]; simpa [postLeak] using hpl1
          let up0 := (rootPRNG C.F encPt).up (esLoc.g.st P).root cOut.2.2
          rcases midInv_step (phase1' := false) (optIdx := none) (σ' := up0.1) (kLoc := up0.2)
              (kM := up0.2) hinv coins hs_next her1 hstL hstM hep1 hidx1 htr1 hwin1
              (Or.inl ⟨rfl, hpl1, rfl, rfl, rfl, rfl, bad, htLb⟩) with ⟨actEp1, hinv1⟩
          rcases fsSend_record_coupled hrt hℓ P m hshort s₁Loc s₁M _ _ _ _ tblM tblL her1
              (by simpa [hep1] using hs_next) hinv1 with
            ⟨_, _, ct, _, _, actEp', tblM', tblL', htailL, htailM, _, hinv2⟩
          simp only [hpl1, hpl1M, rootLocalMainSlot, rootLocalSlot, rootFSMultiBucketAuth,
            Bool.true_or, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind,
            regSessOptMultiBucket, hstL, hstM, (hinv.hparty_base P).1, (hinv.hparty_base P).2.2]
          rw [htailL, htailM]
          simp only [pure_bind, postL, postS, runSideContSt_eq, eraseSt_epoch her1, eraseSt_idx her1]
          exact ih (some ct) false actEp' _ _ tblM' tblL' hinv2
        · simp only [Bool.not_eq_true] at hpl1
          have hp1_true : phase1 = true := by
            cases phase1 with | true => rfl | false =>
              rcases hinv.hphase2 rfl with ⟨cur0, htL0, hlt0, _⟩
              have : postLeak tL s₁Loc = true := by
                cases hbad : (bad && !(esLoc.g.safeCh 3 P))
                · simp [postLeak, htLb, hbad, htL0, hlt0]
                · simp only [postLeak, htLb, hbad, ↓reduceIte, htL0]
                  exact ltOpt_mono_right tL hlt0 (by simp [maxOpt])
              rw [this] at hpl1; cases hpl1
          subst hp1_true; dsimp only [LePhase]; simp only [↓reduceIte]
          have hpl1M : postLeak tL s₁M = false := by simp only [postLeak, htLM1]; simpa [postLeak] using hpl1
          have hsender_t0 : Party.senderOf t0 = P := (eq_senderOf_of_sendsIn hs_next).symm
          rcases hinv.hfuture t0 (by rw [hsender_t0, (hinv.hparty_tcur P).1]; omega) with
            ⟨hact_t0, _, _, hfL_t0, hfM_t0, hsesM_t0⟩
          have hun_t0 : validGuessBucketParAuth 1 tL par t0 = true → t0 ≤ qep + 1 →
              esLoc.h.usedSlot (sIdxMain q tL t0) = false := fun hvg hle => by
            have hhe := healedBy_imp_healEpoch_le tL t0
              (by simp [validGuessBucketParAuth, lastLeakGuessAdmissible] at hvg; exact hvg.1)
            exact (hinv.hunalloc _ (sIdxMain_lt_mSessMain q qep tL par t0 (by simp; omega) hvg)
              fun t' hhe' hs_eq => by rw [sIdxMain_inj q tL hhe' hhe hs_eq]; exact hact_t0).1
          let mkSide := fun (la : Bool) (σ' kM : BitVec 256) (optIdx : Option ℕ)
              (s2 : MultiHSt Pt) (stP0 : PubSt Pt ℓ) =>
            let ssv : RSnd ⊕ ℕ := match optIdx with
              | none => .inl ((fsN).initSender kM) | some sIdx => .inr sIdx
            let vp1M : SideVP Pt :=
              { esM.g.st P with
                tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1, root := σ', vS := some ssv }
            (simulateQ (pubIN la) ((vSendTail (hkMN la) s₁M P m vp1M).run
              { s2 with cache := Function.update s2.cache t0 (some (cOut.2.1, σ', kM, optIdx)) })).run
              stP0 >>= postS la
          simp only [hpl1, hpl1M, hstL, hstM, (hinv.hparty_base P).1, (hinv.hparty_base P).2.2,
            bind_assoc]
          refine root_coupled_leAdd t0 cOut.2.2 (esLoc.g.st P).root esLoc.h esM.h tblM tblL
            (fun σ' kLoc stLoc' =>
              let vp1Loc : LocVP Pt :=
                { esLoc.g.st P with
                  tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1,
                  root := σ', vS := some ((fsN).initSender kLoc) }
              simulateQ (keySlotFixedImpl ks) ((vSendTail hkLocN s₁Loc P m vp1Loc).run
                { stLoc' with loc := { stLoc'.loc with
                  cache := Function.update stLoc'.loc.cache t0 (some (cOut.2.1, σ', kLoc)) } }) >>=
                postL)
            (mkSide false) (mkSide true) hfL_t0 hfM_t0 hsesM_t0 hun_t0 ?_
          intro σ' kLoc kM optIdx stLoc' stM' stPM' stPL' hstPM hstPL hroot; subst hstPM hstPL
          rcases midInv_step (phase1' := true) hinv coins hs_next her1 hstL hstM hep1 hidx1
            htr1 hwin1 (Or.inr ⟨rfl, rfl, hpl1, hroot⟩) with ⟨actEp1, hinv1⟩
          cases optIdx <;>
            (dsimp only [mkSide, t0, cOut] at hinv1 ⊢
             rcases fsSend_record_coupled hrt hℓ P m hshort s₁Loc s₁M _ _ _ _ tblM tblL her1
                 (by simpa [hep1] using hs_next) hinv1 with
               ⟨_, _, ct, _, _, actEp', tblM', tblL', htailL, htailM, htailLa, hinv2⟩
             rw [htailL, htailM, htailLa rfl]
             simp only [pure_bind, postL, postS, runSideContSt_eq, eraseSt_epoch her1, eraseSt_idx her1]
             exact ih (some ct) true actEp' _ _ tblM' tblL' hinv2)
      cases r with
      | some coins => exact hcoins true coins htL1
      | none =>
        rw [vSend_new_none_hm hkLocN s₁Loc P m (by dsimp [hooksLocalMainSlot, hooksLocalSlot]; rfl) (by rw [ht0L]; exact hsL),
            vSend_new_none_hm (hkMN false) s₁M P m (by dsimp [hooksFSMultiBucketAuth]; rfl) (by rw [ht0M]; exact hsM),
            vSend_new_none_hm (hkMN true) s₁M P m (by dsimp [hooksFSMultiBucketAuth]; rfl) (by rw [ht0M]; exact hsM)]
        simp only [StateT.run_bind, stateT_lift_run, simulateQ_bind, sim_sampleT_fixed,
          sim_sampleT_pubFs_run, bind_assoc, pure_bind]
        exact lePhase_bind ($ᵗ (BitVec 256)) fun coins _ => hcoins false coins htL1
  · simp only [Bool.not_eq_true] at hs_next
    by_cases hqep : qep < esLoc.g.epoch P
    · simp only [GameState.epMgmt, eraseSt_epoch hinv.herase, hs_next, hqep, Bool.false_eq_true, ↓reduceIte]
      exact ih none phase1 actEp esLoc esM tblM tblL (hinv.mono_rem (Nat.le_succ rem'))
    · simp only [GameState.epMgmt, eraseSt_epoch hinv.herase, hs_next, hqep, Bool.false_eq_true, ↓reduceIte]
      have hinv_id : CInv phase1 rem' actEp
          { g := { esLoc.g with st := Function.update esLoc.g.st P (esLoc.g.st P) }, h := esLoc.h, abort := false }
          { g := { esM.g with st := Function.update esM.g.st P (esM.g.st P) }, h := esM.h, abort := false } tblM tblL := by
        have h1 : ({ g := { esLoc.g with st := Function.update esLoc.g.st P (esLoc.g.st P) }, h := esLoc.h, abort := false } : LocESt Pt ℓ) = esLoc := by
          cases esLoc; simp [hinv.habort_loc.symm]
        have h2 : ({ g := { esM.g with st := Function.update esM.g.st P (esM.g.st P) }, h := esM.h, abort := false } : SideESt Pt ℓ) = esM := by
          cases esM; simp [hinv.habort_M.symm]
        rw [h1, h2]; exact hinv.mono_rem (Nat.le_succ rem')
      rcases fsSend_record_coupled hrt hℓ P m hshort esLoc.g esM.g (esLoc.g.st P) (esM.g.st P)
        esLoc.h esM.h tblM tblL hinv.herase (sendsIn_of_succ_false P _ hs_next) hinv_id with
        ⟨vp2Loc, vp2M, ct, hLoc2, hM2, actEp', tblM', tblL', htailL, htailM, htailLa, hinv2⟩
      have hL : (vSend hkLocN esLoc.g P (esLoc.g.st P) m none r).run esLoc.h =
          (vSendTail hkLocN esLoc.g P m (esLoc.g.st P)).run esLoc.h := by
        rw [vSend_eq_bind_tail, StateT.run_bind]; dsimp only [vSendStep1]
        simp only [(hinv.hparty_id P).1, (hinv.hparty_tcur P).1, hs_next, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
      have hS : ∀ la, (vSend (hkMN la) esM.g P (esM.g.st P) m none r).run esM.h =
          (vSendTail (hkMN la) esM.g P m (esM.g.st P)).run esM.h := fun _ => by
        rw [vSend_eq_bind_tail, StateT.run_bind]; dsimp only [vSendStep1]
        simp only [(hinv.hparty_id P).2, (hinv.hparty_tcur P).2, (hinv.hparty_tcur P).1,
          hs_next, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
      rw [hL, htailL, hS false, htailM]
      simp only [pure_bind, runSideContSt_eq, eraseSt_idx hinv.herase]
      cases phase1 with
      | false => exact ih (some ct) false actEp' _ _ tblM' tblL' hinv2
      | true => rw [hS true, htailLa rfl]; simp only [pure_bind, runSideContSt_eq]; exact ih (some ct) true actEp' _ _ tblM' tblL' hinv2

/-! ## 2. Corrupt Coupling -/

private theorem vR_inl_eq_of_any_false (hinv : CInv phase1 rem actEp esLoc esM tblM tblL) (P : Party)
    (hany : ((List.range (q + 1)).any
      (fun t => match (esM.g.st P).vR t with | some (.inr _) => true | _ => false)) = false) :
    (fun t => if t < q + 1 then
      match (esM.g.st P).vR t with | some (.inl rs) => some rs | _ => none
    else none) = (esLoc.g.st P).vR := funext fun t => by
  by_cases ht : t < q + 1
  · simp only [ht, ↓reduceIte]
    have hnot : (match (esM.g.st P).vR t with | some (.inr _) => true | _ => false) = false :=
      Bool.eq_false_iff.mpr (List.any_eq_false.mp hany t (List.mem_range.mpr ht))
    have hvRt := hinv.hvR P t; cases hvL_t : (esLoc.g.st P).vR t with
    | none => rw [hvL_t] at hvRt; rw [hvRt]
    | some _ => rw [hvL_t] at hvRt; cases ha_t : actEp t with
      | none => rw [ha_t] at hvRt; rw [hvRt.2.2]
      | some _ => rw [ha_t] at hvRt; rw [hvRt.2.2.2] at hnot; cases hnot
  · simp only [ht, ↓reduceIte]; exact ((hinv.hvR_gt P t (by have := hinv.htcur_le P; omega)).1).symm

private def CorrVS (la : Bool) (P : Party) (esLoc : LocESt Pt ℓ) (esM : SideESt Pt ℓ)
    (tbl tbl1 : ℕ → SessHSt Pt ℓ) (h1 : MultiHSt Pt) : Prop :=
  ((esM.g.st P).vS = (esLoc.g.st P).vS.map Sum.inl ∧ h1 = esM.h ∧ tbl1 = tbl) ∨
  (la = false ∧ ∃ ss sIdx0 sM', (esLoc.g.st P).vS = some ss ∧
    (esM.g.st P).vS = some (.inr sIdx0) ∧
    (corruptSenderH GN (hp 0 0 false) () : StateT (SessHSt Pt ℓ) ProbComp _).run (tbl sIdx0) =
      pure (some ss, sM') ∧
    h1 = { esM.h with
      book := Function.update esM.h.book sIdx0
        (some (let bk0 := (esM.h.book sIdx0).getD {}; { bk0 with sCorr := true })) } ∧
    tbl1 = Function.update tbl sIdx0 sM')

private theorem runSideCont_corr_true (la : Bool) (P : Party)
    (k : Option (Fig8St Pt) → Fig8Adv Pt ℓ) (esLoc : LocESt Pt ℓ) (esM : SideESt Pt ℓ)
    (tbl tbl1 : ℕ → SessHSt Pt ℓ) (h1 : MultiHSt Pt)
    (hab : esM.abort = false) (hwin : esM.g.win = false) (hcorr : esM.g.corrAllowed P = true)
    (hid : (esLoc.g.st P).id = P ∧ (esM.g.st P).id = P)
    (htcur : (esM.g.st P).tcur = (esLoc.g.st P).tcur)
    (hbase : (esM.g.st P).γ = (esLoc.g.st P).γ ∧
      (esM.g.st P).curCkaMsg = (esLoc.g.st P).curCkaMsg ∧ (esM.g.st P).root = (esLoc.g.st P).root)
    (hany : ((List.range (q + 1)).any
      (fun t => match (esM.g.st P).vR t with | some (.inr _) => true | _ => false)) = false)
    (hvR_eq : (fun t => if t < q + 1 then
      match (esM.g.st P).vR t with | some (.inl rs) => some rs | _ => none else none) =
      (esLoc.g.st P).vR)
    (hvS_run : CorrVS (C := C) (ℓ := ℓ) la P esLoc esM tbl tbl1 h1) :
    let stOut := realParty (esLoc.g.st P) (esLoc.g.st P).γ (esLoc.g.st P).root
      (esLoc.g.st P).vS (esLoc.g.st P).vR
    rSide la (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inr P))) >>= k) esM none tbl =
      rSide la (k (some stOut)) { esM with g := esM.g.afterCorr P, h := h1 } none tbl1 := by
  intro stOut; refine rSide_step_pure ?_
  have hreal : ∀ {vS0 : Option RSnd} {vR0 : ℕ → Option RRcv},
      vS0 = (esLoc.g.st P).vS → vR0 = (esLoc.g.st P).vR →
      realParty (esM.g.st P) (esM.g.st P).γ (esM.g.st P).root vS0 vR0 = stOut := by
    rintro _ _ rfl rfl; simp [realParty, stOut, hid.1, hid.2, hbase.1, hbase.2.1, hbase.2.2, htcur]
  have hno_inr : ∀ t ∈ List.range (q + 1), ∀ sIdx, (esM.g.st P).vR t ≠ some (.inr sIdx) :=
    fun t ht sIdx h => by have := List.any_eq_false.mp hany t ht; simp [h] at this
  have hreal' : ∀ {vS0} {vR0 : ℕ → Option RRcv}, vS0 = (esLoc.g.st P).vS →
      (∀ t, vR0 t = if t < q + 1 then match (esM.g.st P).vR t with | some (.inl rs) => some rs | _ => none else none) →
      realParty (esM.g.st P) (esM.g.st P).γ (esM.g.st P).root vS0 vR0 = stOut :=
    fun h1 h2 => hreal h1 ((funext h2).trans hvR_eq)
  dsimp only [implFSMultiBucketAuth, hooksFSMultiBucketAuth]
  simp only [QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get, pure_bind, hab, hwin, hcorr,
    Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.false_and, stateT_lift_run,
    simulateQ_bind, bind_assoc]
  rcases hvS_run with ⟨hvM_eq, rfl, rfl⟩ | ⟨rfl, ss, sIdx0, sM', hvL_eq, hvM_eq, hcs, rfl, rfl⟩
  on_goal 1 =>
    rw [hvM_eq]; cases hvL : (esLoc.g.st P).vS
    all_goals simp only [Option.map, StateT.run_pure, simulateQ_pure, pure_bind]
  on_goal 3 =>
    rw [hvM_eq]; simp only [StateT.run_bind, simulateQ_bind, bind_assoc]
    rw [liftFS_corruptSender_run sIdx0 esM.h tbl hcs]
    simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure]
  all_goals
    split_ifs with hif
    · rcases List.any_eq_true.mp hif with ⟨t, ht, hm⟩
      cases hv : (esM.g.st P).vR t with | none => simp [hv] at hm | some x => cases x with
        | inl _ => simp [hv] at hm | inr sIdx => exact absurd hv (hno_inr t ht sIdx)
    · simp only [StateT.run_pure, simulateQ_pure, pure_bind]
      rw [hreal' (by first | exact hvL.symm | exact hvL_eq.symm)
        fun t => by split_ifs <;> cases (esM.g.st P).vR t with | none => rfl | some x => cases x <;> rfl]
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure, pure_bind]

private theorem step_corrupt_lePhase (P : Party) (k : Option (Fig8St Pt) → Fig8Adv Pt ℓ)
    (hinv : CInv phase1 (rem' + 1) actEp esLoc esM tblM tblL)
    (hcorr : esLoc.g.corrAllowed P = true)
    (ih : ∀ u p' esLoc' esM' tblM' tblL', CInv p' rem' actEp esLoc' esM' tblM' tblL' →
      LePhase p' (rLoc (k u) esLoc' none) (rSide false (k u) esM' none tblM')
        (rSide true (k u) esM' none tblL')) :
    LePhase phase1
      (rLoc (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inr P))) >>= k) esLoc none)
      (rSide false (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inr P))) >>= k) esM none tblM)
      (rSide true (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inr P))) >>= k) esM none tblL) := by
  have hwinM : esM.g.win = false := (eraseSt_win hinv.herase).trans hinv.hwin_loc
  have hcorrM : esM.g.corrAllowed P = true := (eraseSt_corrAllowed hinv.herase P).trans hcorr
  let stOut := realParty (esLoc.g.st P) (esLoc.g.st P).γ (esLoc.g.st P).root
    (esLoc.g.st P).vS (esLoc.g.st P).vR
  rw [rLoc_step_pure (i := .inr (.inr P)) (esLoc' := { esLoc with g := esLoc.g.afterCorr P })
    (we' := none) (by
      dsimp only [implLocalMainSlot, implLocalSlot, QueryImpl.add_apply_inr,
        hooksLocalMainSlot, hooksLocalSlot]
      simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure,
        pure_bind, hinv.habort_loc, hinv.hwin_loc, hcorr, Bool.or_self, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]; rfl)]
  by_cases hpl_after : postLeak tL (esLoc.g.afterCorr P) = true
  · refine lePhase_of_leOne ?_
    have hact_false : ∀ t0 ss0 rs0, actEp t0 = some (ss0, rs0) →
        ActiveSessInv C ℓ encT idOf false (ks (sIdxMain q tL t0)) ss0 rs0
          ((esM.h.book (sIdxMain q tL t0)).getD {})
          (tblM (sIdxMain q tL t0)) (tblL (sIdxMain q tL t0)) :=
      fun t0 ss0 rs0 ha => activeSessInv_to_phase2 (hinv.hact t0 ss0 rs0 ha).2.2.2.2.1
    let pInr : ℕ → Bool := fun t => match (esM.g.st P).vR t with | some (.inr _) => true | _ => false
    by_cases hany : ((List.range (q + 1)).any pInr) = true
    · refine leOne_of_lhs_zero ?_; unfold runLocCont
      rw [slot_eq_loc_of_postLeak_or_halted (dhScheme Dh) (rootPRNG C.F encPt) fsN 1 q qep
        (mSessMain q qep tL) tL par ks (k (some stOut)) (esLoc.g.afterCorr P) esLoc.h esLoc.abort
        none (Or.inr hpl_after)]
      obtain ⟨t, _, ht_inr⟩ := List.any_eq_true.mp hany; have hvRt := hinv.hvR P t
      cases hvL_t : (esLoc.g.st P).vR t with
      | none => rw [hvL_t] at hvRt; dsimp only [pInr] at ht_inr; rw [hvRt] at ht_inr; cases ht_inr
      | some rs =>
        rw [hvL_t] at hvRt; rcases hvRt with ⟨hsends_t, htle, hvRt⟩
        cases ha_t : actEp t with
        | none => rw [ha_t] at hvRt; dsimp only [pInr] at ht_inr; rw [hvRt] at ht_inr; cases ht_inr
        | some pair =>
          have hvg := (hinv.hact t pair.1 pair.2 ha_t).2.2.1
          simp only [validGuessBucketParAuth, Bool.and_eq_true] at hvg
          have hlt_ep := ltOpt_of_healedBy_le tL hvg.1
            (show t ≤ esLoc.g.epoch P by rw [← (hinv.hparty_tcur P).1]; exact htle)
          exact cLoc_zero_of_receiver_corr (dhScheme Dh) (rootPRNG C.F encPt) fsN 1 qep tL par P
            (esLoc.g.epoch P) (k (some stOut))
            { g := esLoc.g.afterCorr P, h := esLoc.h.loc, abort := esLoc.abort }
            (by simp [GameState.afterCorr, GameState.leak]) hlt_ep
            (fun tWin hpar => (receiverOf_eq_of_not_sendsIn hsends_t).symm.trans
              (receiverOf_eq_of_sender_par par hvg.2 hpar)) none rfl
    · simp only [Bool.not_eq_true] at hany
      have hvR_eq := vR_inl_eq_of_any_false hinv P hany
      have hfin : ∀ (book1 : ℕ → Option (FSMultiBook Pt Ct)) (tblM1 : ℕ → SessHSt Pt ℓ),
          CorrVS (C := C) (ℓ := ℓ) false P esLoc esM tblM tblM1 { esM.h with book := book1 } →
          (∀ t0 ss0 rs0, actEp t0 = some (ss0, rs0) → let sIdx := sIdxMain q tL t0
            ActiveSessInv C ℓ encT idOf false (ks sIdx) ss0 rs0 ((book1 sIdx).getD {})
              (tblM1 sIdx) (tblL sIdx) ∧
            ((book1 sIdx).getD {}).fsCount = ((esM.h.book sIdx).getD {}).fsCount ∧
            ((book1 sIdx).getD {}).fsTrans = ((esM.h.book sIdx).getD {}).fsTrans) →
          (∀ sIdx, sIdx < mSessMain q qep tL →
            (∀ t0, healEpoch tL ≤ t0 → sIdxMain q tL t0 = sIdx → actEp t0 = none) →
            book1 sIdx = esM.h.book sIdx ∧ tblM1 sIdx = tblM sIdx) →
          LeOne (rLoc (k (some stOut)) { esLoc with g := esLoc.g.afterCorr P } none)
            (rSide false (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inr P))) >>= k)
              esM none tblM) := by
        intro book1 tblM1 hvS_run h1_act h1_un
        rw [runSideCont_corr_true false P k esLoc esM tblM tblM1 { esM.h with book := book1 }
          hinv.habort_M hwinM hcorrM (hinv.hparty_id P) (hinv.hparty_tcur P).2 (hinv.hparty_base P)
          hany hvR_eq hvS_run]
        let cur := maxOpt esLoc.g.tL (max (esLoc.g.epoch .A) (esLoc.g.epoch .B))
        exact ih (some stOut) false { esLoc with g := esLoc.g.afterCorr P }
          { esM with g := esM.g.afterCorr P, h := { esM.h with book := book1 } } tblM1 tblL
          { hinv with
            herase := eraseSt_afterCorr hinv.herase P, hphase1 := fun h => Bool.noConfusion h
            hphase2 := fun _ => ⟨cur, rfl,
              by simpa [postLeak, GameState.afterCorr, GameState.leak, cur] using hpl_after,
              fun t0 ha => by
                rcases Option.ne_none_iff_exists'.mp ha with ⟨pair, ha'⟩
                have hle := (hinv.hact t0 pair.1 pair.2 ha').2.2.2.1
                rw [(hinv.hparty_tcur (Party.senderOf t0)).1] at hle
                have hm : esLoc.g.epoch (Party.senderOf t0) ≤
                    max (esLoc.g.epoch .A) (esLoc.g.epoch .B) := by cases Party.senderOf t0 <;> simp
                exact hle.trans (hm.trans (maxOpt_ge_right _ _))⟩
            htcur_le := fun Q => by have := hinv.htcur_le Q; dsimp only [GameState.afterCorr, GameState.leak]; omega
            hact := fun t0 ss0 rs0 ha =>
              let ⟨hh1, hh2, hh3, hh4, _, hh6, hh7⟩ := hinv.hact t0 ss0 rs0 ha
              let ⟨ha_inv, hcnt, htr⟩ := h1_act t0 ss0 rs0 ha
              ⟨hh1, hh2, hh3, hh4, ha_inv, fun ht => (hh6 ht).trans hcnt.symm, htr.trans hh7⟩
            hunalloc := fun sIdx hlt hun =>
              let ⟨hu1, hu2, hu3, _⟩ := hinv.hunalloc sIdx hlt hun
              let ⟨hb_eq, htbl_eq⟩ := h1_un sIdx hlt hun
              ⟨hu1, hb_eq.trans hu2, htbl_eq.trans hu3, fun h => Bool.noConfusion h⟩ }
      have hfin_inl : (esM.g.st P).vS = (esLoc.g.st P).vS.map Sum.inl → _ := fun heq =>
        hfin esM.h.book tblM (Or.inl ⟨heq, rfl, rfl⟩)
          (fun t0 ss0 rs0 ha => ⟨hact_false t0 ss0 rs0 ha, rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩)
      have hvSP := hinv.hvS P; cases hvL : (esLoc.g.st P).vS with
      | none => rw [hvL] at hvSP; simpa [stOut, hvL] using hfin_inl (by simp [hvL, hvSP.1])
      | some ss =>
        rw [hvL] at hvSP; rcases hvSP with ⟨ts, _, _, _, hvSP⟩; cases ha0 : actEp ts with
        | none => rw [ha0] at hvSP; simpa [stOut, hvL] using hfin_inl (by simp [hvL, hvSP])
        | some pair =>
          rcases pair with ⟨ssA, rsA⟩; rw [ha0] at hvSP; rcases hvSP with ⟨rfl, hvM_eq⟩
          let sIdx0 := sIdxMain q tL ts
          rcases activeSessInv_corruptSender C ℓ encT idOf (hact_false ts ss rsA ha0) with ⟨sM', hcs, hinv0'⟩
          let bk0 := (esM.h.book sIdx0).getD {}
          let book1 := Function.update esM.h.book sIdx0 (some { bk0 with sCorr := true })
          let tblM1 := Function.update tblM sIdx0 sM'
          have hstep := hfin book1 tblM1 (Or.inr ⟨rfl, ss, sIdx0, sM', hvL, hvM_eq, hcs, rfl, rfl⟩)
            (fun t0 ss0 rs0 ha => by
              by_cases ht : t0 = ts
              · subst ht; rw [ha0] at ha; cases ha
                exact ⟨by simpa [book1, tblM1, sIdx0, bk0] using hinv0',
                  by simp [book1, sIdx0, bk0], by simp [book1, sIdx0, bk0]⟩
              · have hne := sIdx_ne_of_act hinv ha ha0 ht
                simp [book1, tblM1, sIdx0, hne, hact_false t0 ss0 rs0 ha])
            (fun sIdx _ hun => by
              have hne := sIdx_ne_of_hun (hinv.hact ts ss rsA ha0).1 (by simp [ha0]) hun
              simp [book1, tblM1, sIdx0, hne])
          simpa [stOut, hvL] using hstep
  · simp only [Bool.not_eq_true] at hpl_after
    have hp1_true : phase1 = true := by
      cases phase1 with | true => rfl | false =>
        rcases hinv.hphase2 rfl with ⟨cur, htL, hlt, _⟩
        have := postLeak_afterCorr tL esLoc.g P (by simp [postLeak, htL, hlt])
        rw [this] at hpl_after; cases hpl_after
    subst hp1_true; have hlf0 := (hinv.hphase1 rfl).2
    have hno_act_le : ∀ t0, t0 ≤ esLoc.g.epoch P → actEp t0 = none := fun t0 hle => by
      cases ha : actEp t0 with | none => rfl | some pair =>
        have hvg := (hinv.hact t0 pair.1 pair.2 ha).2.2.1
        simp only [validGuessBucketParAuth, Bool.and_eq_true] at hvg
        have hm : esLoc.g.epoch P ≤ max (esLoc.g.epoch .A) (esLoc.g.epoch .B) := by cases P <;> simp
        have hpl : postLeak tL (esLoc.g.afterCorr P) = true :=
          ltOpt_of_healedBy_le tL hvg.1 (hle.trans (hm.trans (maxOpt_ge_right _ _)))
        rw [hpl_after] at hpl; cases hpl
    have hvS_eq : (esM.g.st P).vS = ((esLoc.g.st P).vS).map Sum.inl := by
      have hvSP := hinv.hvS P; cases hvL : (esLoc.g.st P).vS with
      | none => rw [hvL] at hvSP; simp [hvSP.1]
      | some _ =>
        rw [hvL] at hvSP; rcases hvSP with ⟨ts, hts, _, _, hvSP⟩
        rw [hno_act_le ts (by rw [← (hinv.hparty_tcur P).1]; exact hts)] at hvSP; simp [hvSP]
    have hany : ((List.range (q + 1)).any
        (fun t => match (esM.g.st P).vR t with | some (.inr _) => true | _ => false)) = false :=
      List.any_eq_false.mpr fun t _ => by
        have hvRt := hinv.hvR P t; cases hvL_t : (esLoc.g.st P).vR t with
        | none => rw [hvL_t] at hvRt; simp [hvRt]
        | some _ =>
          rw [hvL_t] at hvRt; rcases hvRt with ⟨_, htle, hvRt⟩
          rw [hno_act_le t (by rw [← (hinv.hparty_tcur P).1]; exact htle)] at hvRt; simp [hvRt]
    rw [runSideCont_corr_true (la := false) P k esLoc esM tblM tblM esM.h hinv.habort_M hwinM
          hcorrM (hinv.hparty_id P) (hinv.hparty_tcur P).2 (hinv.hparty_base P) hany
          (vR_inl_eq_of_any_false hinv P hany) (Or.inl ⟨hvS_eq, rfl, rfl⟩),
        runSideCont_corr_true (la := true) P k esLoc esM tblL tblL esM.h hinv.habort_M hwinM
          hcorrM (hinv.hparty_id P) (hinv.hparty_tcur P).2 (hinv.hparty_base P) hany
          (vR_inl_eq_of_any_false hinv P hany) (Or.inl ⟨hvS_eq, rfl, rfl⟩)]
    exact ih (some stOut) true { esLoc with g := esLoc.g.afterCorr P }
      { esM with g := esM.g.afterCorr P } tblM tblL
      { hinv with
        herase := eraseSt_afterCorr hinv.herase P
        hphase1 := fun _ => ⟨hpl_after, hlf0⟩, hphase2 := fun h => Bool.noConfusion h
        htcur_le := fun Q => by have := hinv.htcur_le Q; dsimp only [GameState.afterCorr, GameState.leak]; omega }

/-! ## 3. Recv (`vRecvStep1`, `deliverE`, `injectE`) Coupling -/

private structure VRecv1Ok (actEp : ActMap) (esLoc : LocESt Pt ℓ) (esM : SideESt Pt ℓ)
    (P : Party) (c : Fig8C Pt) (s1Loc : LocVP Pt) (s1M : SideVP Pt) : Prop where
  hs1L : (vRecvStep1 hkLocN esLoc.g P (esLoc.g.st P) c).run esLoc.h = pure (some (some s1Loc), esLoc.h)
  hs1M : ∀ la, (vRecvStep1 (hkMN la) esM.g P (esM.g.st P) c).run esM.h = pure (some (some s1M), esM.h)
  id : s1Loc.id = P ∧ s1M.id = P
  tcur : s1Loc.tcur = max (esLoc.g.st P).tcur c.1.1 ∧ s1M.tcur = s1Loc.tcur
  hnew : c.1.1 = (esLoc.g.st P).tcur + 1 → c.1.1 ≤ (esLoc.g.st P.other).tcur
  base : s1M.γ = s1Loc.γ ∧ s1M.curCkaMsg = s1Loc.curCkaMsg ∧ s1M.root = s1Loc.root
  vS : s1Loc.vS = (esLoc.g.st P).vS ∧ s1M.vS = (esM.g.st P).vS
  vR_gt : ∀ t, s1Loc.tcur < t → s1Loc.vR t = none ∧ s1M.vR t = none
  vR_ne : ∀ t, t ≠ c.1.1 → s1Loc.vR t = (esLoc.g.st P).vR t ∧ s1M.vR t = (esM.g.st P).vR t
  vR_c : match s1Loc.vR c.1.1 with
    | none => s1M.vR c.1.1 = none
    | some rs => match actEp c.1.1 with
      | none => s1M.vR c.1.1 = some (.inl rs)
      | some (_, rsA) => rs = rsA ∧ s1M.vR c.1.1 = some (.inr (sIdxMain q tL c.1.1))

local notation "VR1Ok" =>
  VRecv1Ok (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf)
    (q := q) (qep := qep) (tL := tL) (par := par)

private theorem vRecvStep1_coupled (hinv : CInv phase1 rem actEp esLoc esM tblM tblL)
    (P : Party) (c : Fig8C Pt)
    (hbad : ((esLoc.g.st P).id.sendsIn c.1.1 || decide ((esLoc.g.st P).tcur + 1 < c.1.1)) = false) :
    ((vRecvStep1 hkLocN esLoc.g P (esLoc.g.st P) c).run esLoc.h = pure (none, esLoc.h) ∧
      ∀ la, (vRecvStep1 (hkMN la) esM.g P (esM.g.st P) c).run esM.h = pure (none, esM.h)) ∨
    ((vRecvStep1 hkLocN esLoc.g P (esLoc.g.st P) c).run esLoc.h = pure (some none, esLoc.h) ∧
      ∀ la, (vRecvStep1 (hkMN la) esM.g P (esM.g.st P) c).run esM.h = pure (some none, esM.h)) ∨
    ∃ s1Loc s1M, VR1Ok actEp esLoc esM P c s1Loc s1M := by
  rcases hinv.hparty_id P with ⟨hidL, hidM⟩; have htcurM := (hinv.hparty_tcur P).2
  rcases hinv.hparty_base P with ⟨hγM, hcurM, hrootM⟩
  rw [hidL, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hbad
  rcases hbad with ⟨hsends_c, hle_succ⟩
  have hP_other : Party.senderOf c.1.1 = P.other := (other_eq_senderOf hsends_c).symm
  have hP_recv : Party.receiverOf c.1.1 = P := receiverOf_eq_of_not_sendsIn hsends_c
  by_cases hnew : c.1.1 = (esLoc.g.st P).tcur + 1
  · cases hc2 : c.1.2 with
    | none => right; left; exact ⟨by unfold vRecvStep1; simp [hnew, hc2], fun _ => by unfold vRecvStep1; simp [htcurM, hnew, hc2]⟩
    | some Tn =>
      let t1 := (esLoc.g.st P).tcur + 1
      have hbeq : (t1 == healEpoch tL) = decide (t1 = healEpoch tL) := Bool.eq_iff_iff.mpr (by simp)
      have hmiss :
          (esLoc.h.loc.cache t1 = none ∨ ∃ Tc σc kV, esLoc.h.loc.cache t1 = some (Tc, σc, kV) ∧ Tc ≠ Tn) →
          (esM.h.cache t1 = none ∨ ∃ Tc σc kM oI, esM.h.cache t1 = some (Tc, σc, kM, oI) ∧ Tc ≠ Tn) →
          ((vRecvStep1 hkLocN esLoc.g P (esLoc.g.st P) c).run esLoc.h = pure (none, esLoc.h) ∧
            ∀ la, (vRecvStep1 (hkMN la) esM.g P (esM.g.st P) c).run esM.h = pure (none, esM.h)) ∨
          ((vRecvStep1 hkLocN esLoc.g P (esLoc.g.st P) c).run esLoc.h = pure (some none, esLoc.h) ∧
            ∀ la, (vRecvStep1 (hkMN la) esM.g P (esM.g.st P) c).run esM.h = pure (some none, esM.h)) ∨
          ∃ s1Loc s1M, VR1Ok actEp esLoc esM P c s1Loc s1M := fun hL_m hM_m => by
        let cond : Bool := !decide (qep + 1 < t1) && lastLeakGuessAdmissible 3 tL t1 &&
          (tL.isSome && decide (t1 = healEpoch tL))
        have hL_ev : (vRecvStep1 hkLocN esLoc.g P (esLoc.g.st P) c).run esLoc.h =
            pure (if cond then none else some none, esLoc.h) := by
          unfold vRecvStep1; simp only [hnew, ↓reduceIte, hc2, hooksLocalMainSlot, hooksLocalSlot,
            StateT.run_bind, StateT.run_get, pure_bind, (show 2 + 1 = 3 from rfl)]
          rcases hL_m with hc | ⟨_, _, _, hc, hne⟩
          · dsimp only [t1, cond] at hc ⊢; rw [hc]; split_ifs <;> simp only [StateT.run_pure, pure_bind]
          · dsimp only [t1, cond] at hc ⊢; rw [hc]; simp only [hne, ↓reduceIte]
            split_ifs <;> simp only [StateT.run_pure, pure_bind]
        have hM_ev : ∀ la, (vRecvStep1 (hkMN la) esM.g P (esM.g.st P) c).run esM.h =
            pure (if cond then none else some none, esM.h) := fun _ => by
          unfold vRecvStep1; simp only [htcurM, hnew, ↓reduceIte, hc2, hooksFSMultiBucketAuth,
            StateT.run_bind, StateT.run_get, pure_bind, (show 2 + 1 = 3 from rfl)]
          rcases hM_m with hc | ⟨_, _, _, _, hc, hne⟩
          · dsimp only [t1, cond] at hc hbeq ⊢; rw [hc]; simp only [hbeq]
            split_ifs <;> simp only [StateT.run_pure, pure_bind]
          · dsimp only [t1, cond] at hc hbeq ⊢; rw [hc]; simp only [hne, hbeq, ↓reduceIte]
            split_ifs <;> simp only [StateT.run_pure, pure_bind]
        cases hc : cond
        · right; left; exact ⟨by simpa [hc] using hL_ev, fun la => by simpa [hc] using hM_ev la⟩
        · left; exact ⟨by simpa [hc] using hL_ev, fun la => by simpa [hc] using hM_ev la⟩
      rcases hinv.hcache t1 with ⟨hcL, hcM⟩ | ⟨_, hle_send, Tc, σc, kVal, hcL, hcM_match⟩
      · exact hmiss (Or.inl hcL) (Or.inl hcM)
      · by_cases htc : Tc = Tn
        · subst Tn; right; right
          have hmax : max (esLoc.g.st P).tcur c.1.1 = t1 := by dsimp only [t1]; omega
          have hle_other : c.1.1 ≤ (esLoc.g.st P.other).tcur := by
            dsimp only [t1] at hle_send; rw [← hnew] at hle_send; rwa [hP_other] at hle_send
          have hvR_none := (hinv.hvR_gt P t1 (by omega)).1
          let s1Loc : LocVP Pt :=
            { esLoc.g.st P with
              tcur := t1, γ := ((dhScheme Dh).receive (esLoc.g.st P).γ Tc).1, root := σc,
              vR := Function.update (esLoc.g.st P).vR t1 (some ((fsN).initReceiver kVal)) }
          have hMk : ∀ (vRm : RRcv ⊕ ℕ) (kM : BitVec 256) (optIdx : Option ℕ),
              esM.h.cache t1 = some (Tc, σc, kM, optIdx) →
              vRm = (match optIdx with
                | none => .inl ((fsN).initReceiver kM) | some sIdx => .inr sIdx) →
              (match actEp t1 with
                | none => vRm = .inl ((fsN).initReceiver kVal)
                | some (_, rsA) =>
                    (fsN).initReceiver kVal = rsA ∧ vRm = .inr (sIdxMain q tL t1)) →
              ∃ s1Loc' s1M', VR1Ok actEp esLoc esM P c s1Loc' s1M' := by
            intro vRm kM optIdx hcM hvRm hmatch
            let s1M : SideVP Pt :=
              { esM.g.st P with
                tcur := t1, γ := ((dhScheme Dh).receive (esM.g.st P).γ Tc).1, root := σc,
                vR := Function.update (esM.g.st P).vR t1 (some vRm) }
            exact ⟨s1Loc, s1M, {
              hs1L := by
                dsimp only [t1] at hcL; unfold vRecvStep1
                simp only [hnew, ↓reduceIte, hc2, hooksLocalMainSlot, hooksLocalSlot,
                  StateT.run_bind, StateT.run_get, pure_bind, hcL, StateT.run_pure]; rfl
              hs1M := fun _ => by
                dsimp only [t1] at hcM; unfold vRecvStep1
                simp only [htcurM, hnew, ↓reduceIte, hc2, hooksFSMultiBucketAuth,
                  StateT.run_bind, StateT.run_get, pure_bind, hcM, StateT.run_pure]
                dsimp only [s1M, t1]; rw [hvRm]; cases optIdx <;> rfl
              id := ⟨hidL, hidM⟩, tcur := ⟨hmax.symm, rfl⟩, hnew := fun _ => hle_other
              base := ⟨by simp [s1Loc, s1M, hγM], hcurM, rfl⟩, vS := ⟨rfl, rfl⟩
              vR_gt := fun t ht => by
                simp [s1Loc, s1M, show t ≠ t1 by dsimp [s1Loc, t1] at ht; omega,
                  hinv.hvR_gt P t (by dsimp [s1Loc, t1] at ht; omega)]
              vR_ne := fun t hne => by simp [s1Loc, s1M, show t ≠ t1 by dsimp only [t1]; omega]
              vR_c := by simpa [s1Loc, s1M, hnew, t1] using hmatch }⟩
          cases ha : actEp t1 with
          | none =>
            rw [ha] at hcM_match
            exact hMk (.inl ((fsN).initReceiver kVal)) kVal none hcM_match rfl (by simp [ha])
          | some pair =>
            rw [ha] at hcM_match; rcases hcM_match with ⟨_, ⟨kD, hcM⟩, hrs⟩
            have hrecv_eq : Party.receiverOf t1 = P := by dsimp only [t1]; rw [← hnew]; exact hP_recv
            exact hMk (.inr (sIdxMain q tL t1)) kD (some (sIdxMain q tL t1)) hcM rfl
              (by simp [ha, (hrs (by rw [hrecv_eq]; exact hvR_none)).symm])
        · refine hmiss (Or.inr ⟨Tc, σc, kVal, hcL, htc⟩) (Or.inr ?_)
          cases ha : actEp t1 with
          | none => rw [ha] at hcM_match; exact ⟨Tc, σc, kVal, none, hcM_match, htc⟩
          | some _ =>
            rw [ha] at hcM_match; rcases hcM_match.2.1 with ⟨kD, hcM⟩
            exact ⟨Tc, σc, kD, some _, hcM, htc⟩
  · right; right
    refine ⟨esLoc.g.st P, esM.g.st P, {
      hs1L := by unfold vRecvStep1; simp only [hnew, ↓reduceIte]; rfl
      hs1M := fun _ => by unfold vRecvStep1; simp only [htcurM, hnew, ↓reduceIte]; rfl
      id := ⟨hidL, hidM⟩, tcur := ⟨(Nat.max_eq_left (by omega)).symm, htcurM⟩
      hnew := fun h => absurd h hnew, base := ⟨hγM, hcurM, hrootM⟩, vS := ⟨rfl, rfl⟩
      vR_gt := fun t ht => hinv.hvR_gt P t ht, vR_ne := fun _ _ => ⟨rfl, rfl⟩, vR_c := ?_ }⟩
    have hvRc := hinv.hvR P c.1.1; cases hvL_c : (esLoc.g.st P).vR c.1.1 with
    | none => simpa [hvL_c] using hvRc
    | some _ => rw [hvL_c] at hvRc; exact hvRc.2.2

private theorem commit_accept_coupled {actEp' : ActMap} {tblM' tblL' : ℕ → SessHSt Pt ℓ}
    {book' : ℕ → Option (FSMultiBook Pt Ct)}
    (hinv : CInv phase1 (rem' + 1) actEp esLoc esM tblM tblL) (P : Party) (c : Fig8C Pt)
    (idxOut : ℕ) (hsends_c : P.sendsIn c.1.1 = false) (hle_succ : c.1.1 ≤ (esLoc.g.st P).tcur + 1)
    {s1Loc : LocVP Pt} {s1M : SideVP Pt} (hs1 : VR1Ok actEp esLoc esM P c s1Loc s1M)
    (rsLoc' : RRcv) (rsv' : RRcv ⊕ ℕ)
    (hrsv' : match actEp' c.1.1 with
      | none => actEp c.1.1 = none ∧ rsv' = .inl rsLoc'
      | some (ssA, rsA) => rsLoc' = rsA ∧ rsv' = .inr (sIdxMain q tL c.1.1) ∧
          ∃ rs0, actEp c.1.1 = some (ssA, rs0))
    (hact_ne : ∀ t, t ≠ c.1.1 → actEp' t = actEp t)
    (hact' : ∀ t0 ss0 rs0, actEp' t0 = some (ss0, rs0) →
      let sIdx := sIdxMain q tL t0; let bk' := (book' sIdx).getD {}
      ActiveSessInv C ℓ encT idOf phase1 (ks sIdx) ss0 rs0 bk' (tblM' sIdx) (tblL' sIdx) ∧
      bk'.fsCount = ((esM.h.book sIdx).getD {}).fsCount ∧
      bk'.fsTrans = (((esLoc.g.accept P { s1Loc with vR := Function.update s1Loc.vR c.1.1 (some rsLoc') }
        ⟨P.other, c.1.1, idxOut⟩).trans.filter (fun r => r.pos.epoch == t0)).map
        (fun r => (r.pos.idx, r.ct.1, r.ct.2))))
    (hun' : ∀ sIdx, sIdx < mSessMain q qep tL →
      (∀ t0, healEpoch tL ≤ t0 → sIdxMain q tL t0 = sIdx → actEp' t0 = none) →
      book' sIdx = esM.h.book sIdx ∧ tblM' sIdx = tblM sIdx ∧
      (phase1 = true → tblL' sIdx = tblL sIdx)) :
    let pos : Pos := ⟨P.other, c.1.1, idxOut⟩
    let stLoc' := { s1Loc with vR := Function.update s1Loc.vR c.1.1 (some rsLoc') }
    let stM' := { s1M with vR := Function.update s1M.vR c.1.1 (some rsv') }
    CInv phase1 rem' actEp' { esLoc with g := esLoc.g.accept P stLoc' pos }
      { esM with g := esM.g.accept P stM' pos, h := { esM.h with book := book' } } tblM' tblL' := by
  intro pos stLoc' stM'
  have hep_P : esLoc.g.epoch P = (esLoc.g.st P).tcur := ((hinv.hparty_tcur P).1).symm
  have hep_Po : esLoc.g.epoch P.other = (esLoc.g.st P.other).tcur := ((hinv.hparty_tcur P.other).1).symm
  have htcur_mono : ∀ Q, (esLoc.g.st Q).tcur ≤ ((esLoc.g.accept P stLoc' pos).st Q).tcur := fun Q => by
    dsimp only [GameState.accept, GameState.delete]
    by_cases hQ : Q = P
    · subst Q; simp [stLoc', hs1.tcur.1]
    · simp [hQ]
  have ha_iff : ∀ t0, (actEp' t0 = none) ↔ (actEp t0 = none) := fun t0 => by
    by_cases ht : t0 = c.1.1
    · subst t0; cases ha' : actEp' c.1.1 with
      | none => rw [ha'] at hrsv'; simp [hrsv'.1]
      | some _ => rw [ha'] at hrsv'; rcases hrsv'.2.2 with ⟨_, ha0⟩; simp [ha0]
    · rw [hact_ne t0 ht]
  exact { hinv with
    herase := eraseSt_accept hinv.herase P stM' stLoc' pos
    hep_le := fun Q => by
      dsimp only [GameState.accept, GameState.delete, pos]; by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self, Function.update_of_ne (Party.other_ne P)]
        by_cases hnew : c.1.1 = (esLoc.g.st P).tcur + 1
        · have := hs1.hnew hnew; have := hinv.hep_le P; omega
        · rw [Nat.max_eq_left (by omega)]; exact hinv.hep_le P
      · have hQo := other_eq_of_ne hQ
        simp only [Function.update_of_ne hQ, hQo, Function.update_self]
        have := hinv.hep_le Q; rw [hQo] at this; omega
    hep_sends := fun Q hlt => by
      dsimp only [GameState.accept, GameState.delete, pos] at hlt ⊢; by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self, Function.update_of_ne (Party.other_ne P)] at hlt ⊢
        by_cases hnew : c.1.1 = (esLoc.g.st P).tcur + 1
        · have := hs1.hnew hnew; omega
        · rw [Nat.max_eq_left (by omega)] at hlt ⊢; exact hinv.hep_sends P hlt
      · have hQo := other_eq_of_ne hQ
        simp only [Function.update_of_ne hQ, hQo, Function.update_self] at hlt ⊢
        exact hinv.hep_sends Q (by rw [hQo]; omega)
    hphase2 := fun hp2 => let ⟨cur, htL_cur, hlt_cur, hle_cur⟩ := hinv.hphase2 hp2
      ⟨cur, htL_cur, hlt_cur, fun t0 ha => hle_cur t0 (fun hn => ha ((ha_iff t0).mpr hn))⟩
    hparty := fun Q => by
      dsimp only [GameState.accept, GameState.delete, pos]; by_cases hQ : Q = P
      · subst Q; simp [stLoc', stM', hs1.id, hs1.tcur.1, hs1.tcur.2, hs1.base, hep_P]
      · simp [hQ, hinv.hparty Q]
    htcur_le := fun Q => by
      dsimp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self, stLoc', hs1.tcur.1]; have := hinv.htcur_le P; omega
      · simp only [Function.update_of_ne hQ]; have := hinv.htcur_le Q; omega
    hvR_gt := fun Q t ht => by
      dsimp only [GameState.accept, GameState.delete] at ht ⊢; by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self, stLoc', stM'] at ht ⊢
        simp [show t ≠ c.1.1 by rw [hs1.tcur.1] at ht; omega, hs1.vR_gt t ht]
      · simp only [Function.update_of_ne hQ] at ht ⊢; exact hinv.hvR_gt Q t ht
    hvS := fun Q => by
      dsimp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self, stLoc', stM', hs1.vS.1, hs1.vS.2, hs1.tcur.1]
        have hvSP := hinv.hvS P; cases hvL : (esLoc.g.st P).vS with
        | none =>
          rw [hvL] at hvSP; refine ⟨hvSP.1, ?_⟩
          by_cases hnew : c.1.1 ≤ (esLoc.g.st P).tcur
          · rw [Nat.max_eq_left hnew]; exact hvSP.2
          · rw [show max (esLoc.g.st P).tcur c.1.1 = c.1.1 by omega]; exact hsends_c
        | some _ =>
          rw [hvL] at hvSP; rcases hvSP with ⟨ts, hts, hsends_ts, hts_eq, hvSP⟩
          have hts_ne : ts ≠ c.1.1 := fun heq => by rw [heq, hsends_c] at hsends_ts; cases hsends_ts
          refine ⟨ts, by omega, hsends_ts, fun hs_max => ?_, by rw [hact_ne ts hts_ne]; exact hvSP⟩
          by_cases hnew : c.1.1 ≤ (esLoc.g.st P).tcur
          · rw [Nat.max_eq_left hnew] at hs_max ⊢; exact hts_eq hs_max
          · rw [show max (esLoc.g.st P).tcur c.1.1 = c.1.1 by omega, hsends_c] at hs_max; cases hs_max
      · simp only [Function.update_of_ne hQ]; have hvSQ := hinv.hvS Q; cases hvL : (esLoc.g.st Q).vS with
        | none => simpa [hvL] using hvSQ
        | some _ =>
          rw [hvL] at hvSQ; rcases hvSQ with ⟨ts, hts, hsends_ts, hts_eq, hvSQ⟩
          by_cases hts_c : ts = c.1.1
          · subst ts; refine ⟨c.1.1, hts, hsends_ts, hts_eq, ?_⟩
            cases ha' : actEp' c.1.1 with
            | none => rw [ha'] at hrsv'; rwa [hrsv'.1] at hvSQ
            | some _ => rw [ha'] at hrsv'; rcases hrsv'.2.2 with ⟨_, ha0⟩; rwa [ha0] at hvSQ
          · exact ⟨ts, hts, hsends_ts, hts_eq, by rw [hact_ne ts hts_c]; exact hvSQ⟩
    hvR := fun Q t => by
      dsimp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self, stLoc', stM']; by_cases ht : t = c.1.1
        · subst t; simp only [Function.update_self, hs1.tcur.1]
          refine ⟨hsends_c, Nat.le_max_right _ _, ?_⟩
          cases ha' : actEp' c.1.1 with
          | none => rw [ha'] at hrsv'; exact congrArg some hrsv'.2
          | some _ => rw [ha'] at hrsv'; exact ⟨hrsv'.1, congrArg some hrsv'.2.1⟩
        · simp only [Function.update_of_ne ht, hs1.vR_ne t ht, hs1.tcur.1, hact_ne t ht]
          have hvRt := hinv.hvR P t; cases hvL_t : (esLoc.g.st P).vR t with
          | none => simpa [hvL_t] using hvRt
          | some _ => rw [hvL_t] at hvRt; exact ⟨hvRt.1, hvRt.2.1.trans (Nat.le_max_left _ _), hvRt.2.2⟩
      · simp only [Function.update_of_ne hQ]; have hvRt := hinv.hvR Q t
        cases hvL_t : (esLoc.g.st Q).vR t with
        | none => simpa [hvL_t] using hvRt
        | some _ =>
          rw [hvL_t] at hvRt; have hQo : Q = P.other := by cases Q <;> cases P <;> simp_all
          rw [hact_ne t (fun heq => by
            rw [heq, hQo, sendsIn_other, hsends_c] at hvRt; exact Bool.noConfusion hvRt.1)]
          exact hvRt
    hcache := fun t => by
      rcases hinv.hcache t with ⟨hcL, hcM⟩ | ⟨ht1, ht_le, Tc, σc, kVal, hcL, hcM_m⟩
      · exact Or.inl ⟨hcL, hcM⟩
      · right; refine ⟨ht1, ht_le.trans (htcur_mono _), Tc, σc, kVal, hcL, ?_⟩
        by_cases ht : t = c.1.1
        · subst t; have hrecv := receiverOf_eq_of_not_sendsIn hsends_c
          cases ha' : actEp' c.1.1 with
          | none => rw [ha'] at hrsv'; rwa [hrsv'.1] at hcM_m
          | some _ =>
            rw [ha'] at hrsv'; rcases hrsv'.2.2 with ⟨_, ha0⟩; rw [ha0] at hcM_m
            exact ⟨hcM_m.1, hcM_m.2.1, fun hnone => by
              dsimp only [GameState.accept, GameState.delete] at hnone; rw [hrecv] at hnone; simp [stLoc'] at hnone⟩
        · rw [hact_ne t ht]; cases ha : actEp t with
          | none => simpa [ha] using hcM_m
          | some _ =>
            rw [ha] at hcM_m; refine ⟨hcM_m.1, hcM_m.2.1, fun hnone => hcM_m.2.2 ?_⟩
            dsimp only [GameState.accept, GameState.delete] at hnone
            by_cases hR : Party.receiverOf t = P
            · rw [hR] at hnone ⊢; simpa [stLoc', ht, (hs1.vR_ne t ht).1] using hnone
            · simpa [hR] using hnone
    hfuture := fun t ht =>
      let ⟨ha0, hcL, hcM, hfL, hfM, hsM⟩ := hinv.hfuture t (lt_of_le_of_lt (htcur_mono _) ht)
      ⟨(ha_iff t).mpr ha0, hcL, hcM, hfL, hfM, hsM⟩
    hact := fun t0 ss0 rs0 ha' => by
      have ha_ex : ∃ rs_old, actEp t0 = some (ss0, rs_old) := by
        by_cases ht : t0 = c.1.1
        · subst t0; rw [ha'] at hrsv'; exact hrsv'.2.2
        · rw [hact_ne t0 ht] at ha'; exact ⟨rs0, ha'⟩
      rcases ha_ex with ⟨rs_old, ha0⟩
      rcases hinv.hact t0 ss0 rs_old ha0 with ⟨hh1, hh2, hh3, hh4, _, hh6, _⟩
      rcases hact' t0 ss0 rs0 ha' with ⟨ha_inv, hcnt, htr⟩
      exact ⟨hh1, hh2, hh3, hh4.trans (htcur_mono _), ha_inv,
        fun ht_eq => (hh6 (by have := htcur_mono (Party.senderOf t0); dsimp only at ht_eq; omega)).trans hcnt.symm, htr⟩
    hunalloc := fun sIdx hlt hun =>
      let ⟨hu1, hu2, hu3, hu4⟩ := hinv.hunalloc sIdx hlt (fun t0 h1 h2 => (ha_iff t0).mp (hun t0 h1 h2))
      let ⟨hb_eq, htm_eq, htl_eq⟩ := hun' sIdx hlt hun
      ⟨hu1, hb_eq.trans hu2, htm_eq.trans hu3, fun hp1 => (htl_eq hp1).trans (hu4 hp1)⟩
    htrans := fun r hr => by
      dsimp only [GameState.accept, GameState.delete] at hr; rw [List.mem_filter] at hr
      let ⟨h1, h2, h3⟩ := hinv.htrans r hr.1; exact ⟨h1, h2, h3.trans (htcur_mono _)⟩ }

private theorem commit_accept_inl (hinv : CInv phase1 (rem' + 1) actEp esLoc esM tblM tblL)
    (P : Party) (c : Fig8C Pt)
    (idxOut : ℕ) (hsends_c : P.sendsIn c.1.1 = false) (hle_succ : c.1.1 ≤ (esLoc.g.st P).tcur + 1)
    {s1Loc : LocVP Pt} {s1M : SideVP Pt} (hs1 : VR1Ok actEp esLoc esM P c s1Loc s1M)
    (rsLoc' : RRcv) (ha : actEp c.1.1 = none) :
    let pos : Pos := ⟨P.other, c.1.1, idxOut⟩
    CInv phase1 rem' actEp
      { esLoc with g := esLoc.g.accept P { s1Loc with vR := Function.update s1Loc.vR c.1.1 (some rsLoc') } pos }
      { esM with g := esM.g.accept P { s1M with vR := Function.update s1M.vR c.1.1 (some (.inl rsLoc')) } pos }
      tblM tblL :=
  commit_accept_coupled (book' := esM.h.book) hinv P c idxOut hsends_c hle_succ hs1 rsLoc' (.inl rsLoc')
    (by simp [ha]) (fun _ _ => rfl)
    (fun t0 ss0 rs0 ha0 => by
      rcases hinv.hact t0 ss0 rs0 ha0 with ⟨_, _, _, _, ha_inv, _, htr⟩
      have hne : c.1.1 ≠ t0 := fun heq => by subst heq; rw [ha] at ha0; cases ha0
      exact ⟨ha_inv, rfl, by dsimp only [GameState.accept, GameState.delete]
                             rw [hfilt_ne esLoc.g.trans P c.1.1 idxOut t0 hne]; exact htr⟩)
    (fun _ _ _ => ⟨rfl, rfl, fun _ => rfl⟩)

private theorem commit_accept_slot {tblM' tblL' : ℕ → SessHSt Pt ℓ}
    {book' : ℕ → Option (FSMultiBook Pt Ct)}
    (hinv : CInv phase1 (rem' + 1) actEp esLoc esM tblM tblL) (P : Party) (c : Fig8C Pt)
    (idxOut : ℕ) (hsends_c : P.sendsIn c.1.1 = false) (hle_succ : c.1.1 ≤ (esLoc.g.st P).tcur + 1)
    {s1Loc : LocVP Pt} {s1M : SideVP Pt} (hs1 : VR1Ok actEp esLoc esM P c s1Loc s1M)
    {ssA0 : RSnd} {rs0 rs1 : RRcv} (ha : actEp c.1.1 = some (ssA0, rs0))
    (hslot : let sIdx := sIdxMain q tL c.1.1; let bk' := (book' sIdx).getD {}
      ActiveSessInv C ℓ encT idOf phase1 (ks sIdx) ssA0 rs1 bk' (tblM' sIdx) (tblL' sIdx) ∧
      bk'.fsCount = ((esM.h.book sIdx).getD {}).fsCount ∧
      bk'.fsTrans = ((esM.h.book sIdx).getD {}).fsTrans.filter (·.1 != idxOut))
    (hne_slot : ∀ sIdx', sIdx' ≠ sIdxMain q tL c.1.1 →
      book' sIdx' = esM.h.book sIdx' ∧ tblM' sIdx' = tblM sIdx' ∧
      (phase1 = true → tblL' sIdx' = tblL sIdx')) :
    let pos : Pos := ⟨P.other, c.1.1, idxOut⟩; let sIdx := sIdxMain q tL c.1.1
    CInv phase1 rem' (Function.update actEp c.1.1 (some (ssA0, rs1)))
      { esLoc with g := esLoc.g.accept P { s1Loc with vR := Function.update s1Loc.vR c.1.1 (some rs1) } pos }
      { esM with g := esM.g.accept P { s1M with vR := Function.update s1M.vR c.1.1 (some (.inr sIdx)) } pos,
                 h := { esM.h with book := book' } } tblM' tblL' := by
  rcases hinv.hact c.1.1 ssA0 rs0 ha with ⟨hh1, _, _, _, _, _, htr_bk⟩
  exact commit_accept_coupled (actEp' := Function.update actEp c.1.1 (some (ssA0, rs1)))
    (tblM' := tblM') (tblL' := tblL') (book' := book') hinv P c idxOut hsends_c hle_succ hs1 rs1
    (.inr (sIdxMain q tL c.1.1)) (by simp [ha]) (fun t ht => by simp [ht])
    (fun t0 ss0 rs0' ha0 => by
      by_cases ht : t0 = c.1.1
      · subst t0; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at ha0
        rcases ha0 with ⟨rfl, rfl⟩
        have hf := hfilt_accept esLoc.g.trans P c.1.1 idxOut (other_eq_senderOf hsends_c)
          (fun r' hr' => (hinv.htrans r' hr').2.1) htr_bk
        exact ⟨hslot.1, hslot.2.1, by simpa [GameState.accept, GameState.delete, hslot.2.2] using hf.symm⟩
      · simp only [Function.update_of_ne ht] at ha0
        have hne := sIdx_ne_of_act hinv ha0 ha ht; rcases hne_slot _ hne with ⟨hb_ne, htM_ne, htL_ne⟩
        rcases hinv.hact t0 ss0 rs0' ha0 with ⟨_, _, _, _, ha0_inv, _, htr0⟩
        exact ⟨activeSessInv_transport ha0_inv (by rw [hb_ne]) htM_ne htL_ne, by simp [hb_ne],
          by simp only [hb_ne, GameState.accept, GameState.delete,
               hfilt_ne esLoc.g.trans P c.1.1 idxOut t0 (Ne.symm ht), htr0]⟩)
    (fun sIdx' _ hun => hne_slot sIdx' (sIdx_ne_of_hun hh1 (by simp) hun))

private theorem commit_accept_slot_upd {book1 : ℕ → Option (FSMultiBook Pt Ct)}
    {tblM1 : ℕ → SessHSt Pt ℓ} (hinv : CInv phase1 (rem' + 1) actEp esLoc esM tblM tblL)
    (P : Party) (c : Fig8C Pt) (idxOut : ℕ) (hsends_c : P.sendsIn c.1.1 = false)
    (hle_succ : c.1.1 ≤ (esLoc.g.st P).tcur + 1) {s1Loc : LocVP Pt} {s1M : SideVP Pt}
    (hs1 : VR1Ok actEp esLoc esM P c s1Loc s1M) {ssA0 : RSnd} {rs0 rs1 : RRcv}
    (ha : actEp c.1.1 = some (ssA0, rs0)) (sM' : SessHSt Pt ℓ) (tblL' : ℕ → SessHSt Pt ℓ)
    (h1_cnt : ((book1 (sIdxMain q tL c.1.1)).getD {}).fsCount = ((esM.h.book (sIdxMain q tL c.1.1)).getD {}).fsCount)
    (h1_tr : ((book1 (sIdxMain q tL c.1.1)).getD {}).fsTrans = ((esM.h.book (sIdxMain q tL c.1.1)).getD {}).fsTrans)
    (h1_ne : ∀ sIdx', sIdx' ≠ sIdxMain q tL c.1.1 →
      book1 sIdx' = esM.h.book sIdx' ∧ tblM1 sIdx' = tblM sIdx' ∧ (phase1 = true → tblL' sIdx' = tblL sIdx'))
    (ha_inv' : let sIdx := sIdxMain q tL c.1.1; let bk1 := (book1 sIdx).getD {}
      ActiveSessInv C ℓ encT idOf phase1 (ks sIdx) ssA0 rs1
        { bk1 with fsTrans := bk1.fsTrans.filter (·.1 != idxOut) } sM' (tblL' sIdx)) :
    let sIdx := sIdxMain q tL c.1.1; let bk1 := (book1 sIdx).getD {}
    let book' := Function.update book1 sIdx (some { bk1 with fsTrans := bk1.fsTrans.filter (·.1 != idxOut) })
    let pos : Pos := ⟨P.other, c.1.1, idxOut⟩
    CInv phase1 rem' (Function.update actEp c.1.1 (some (ssA0, rs1)))
      { esLoc with g := esLoc.g.accept P { s1Loc with vR := Function.update s1Loc.vR c.1.1 (some rs1) } pos }
      { esM with g := esM.g.accept P { s1M with vR := Function.update s1M.vR c.1.1 (some (.inr sIdx)) } pos,
                 h := { esM.h with book := book' } } (Function.update tblM1 sIdx sM') tblL' :=
  commit_accept_slot hinv P c idxOut hsends_c hle_succ hs1 ha
    ⟨by simpa using ha_inv', by simp [h1_cnt], by simp [h1_tr]⟩
    fun sIdx' hs => ⟨by simp [hs, (h1_ne sIdx' hs).1], by simp [hs, (h1_ne sIdx' hs).2.1],
      (h1_ne sIdx' hs).2.2⟩

private theorem inv_upd_slot_rej {tblM' tblL' : ℕ → SessHSt Pt ℓ}
    {book' : ℕ → Option (FSMultiBook Pt Ct)}
    (hinv : CInv phase1 (rem' + 1) actEp esLoc esM tblM tblL) (ep : ℕ) {ssA : RSnd} {rsLoc : RRcv}
    (ha : actEp ep = some (ssA, rsLoc))
    (hslot : let sIdx := sIdxMain q tL ep; let bk' := (book' sIdx).getD {}
      ActiveSessInv C ℓ encT idOf phase1 (ks sIdx) ssA rsLoc bk' (tblM' sIdx) (tblL' sIdx) ∧
      bk'.fsCount = ((esM.h.book sIdx).getD {}).fsCount ∧
      bk'.fsTrans = ((esM.h.book sIdx).getD {}).fsTrans)
    (hne_slot : ∀ sIdx', sIdx' ≠ sIdxMain q tL ep →
      book' sIdx' = esM.h.book sIdx' ∧ tblM' sIdx' = tblM sIdx' ∧
      (phase1 = true → tblL' sIdx' = tblL sIdx')) :
    CInv phase1 rem' actEp esLoc { esM with h := { esM.h with book := book' } } tblM' tblL' := by
  have hh1 := (hinv.hact ep ssA rsLoc ha).1
  exact { hinv with
    htcur_le := fun Q => by have := hinv.htcur_le Q; omega
    hact := fun t0 ss0 rs0 ha0 => by
      by_cases ht : t0 = ep
      · subst t0; rw [ha] at ha0; cases ha0; rcases hinv.hact ep ssA rsLoc ha with ⟨a1, a2, a3, a4, _, a6, a7⟩
        exact ⟨a1, a2, a3, a4, hslot.1, fun heq => (a6 heq).trans hslot.2.1.symm, hslot.2.2.trans a7⟩
      · have hne := sIdx_ne_of_act hinv ha0 ha ht; rcases hne_slot _ hne with ⟨hb_ne, htM_ne, htL_ne⟩
        rcases hinv.hact t0 ss0 rs0 ha0 with ⟨a1, a2, a3, a4, a5, a6, a7⟩
        exact ⟨a1, a2, a3, a4, activeSessInv_transport a5 (by dsimp only; rw [hb_ne]) htM_ne htL_ne,
          by simpa [hb_ne] using a6, by simpa [hb_ne] using a7⟩
    hunalloc := fun sIdx' hlt hun => by
      have hne := sIdx_ne_of_hun hh1 (by simp [ha]) hun
      rcases hne_slot _ hne with ⟨hb_ne, htM_ne, htL_ne⟩
      rcases hinv.hunalloc sIdx' hlt hun with ⟨u1, u2, u3, u4⟩
      exact ⟨u1, hb_ne.trans u2, htM_ne.trans u3, fun hp1 => (htL_ne hp1).trans (u4 hp1)⟩ }

private theorem vRecv_coupled_early_or_rs (hinv : CInv phase1 rem actEp esLoc esM tblM tblL)
    (P : Party) (c : Fig8C Pt)
    (recOpt : Option (Record (Pl ℓ) (Header Pt × Ct))) :
    ((vRecv hkLocN esLoc.g P (esLoc.g.st P) c recOpt).run esLoc.h = pure (none, esLoc.h) ∧
      ∀ la, (vRecv (hkMN la) esM.g P (esM.g.st P) c recOpt).run esM.h = pure (none, esM.h)) ∨
    ((vRecv hkLocN esLoc.g P (esLoc.g.st P) c recOpt).run esLoc.h = pure (some none, esLoc.h) ∧
      ∀ la, (vRecv (hkMN la) esM.g P (esM.g.st P) c recOpt).run esM.h = pure (some none, esM.h)) ∨
    ∃ s1Loc s1M rsLoc, P.sendsIn c.1.1 = false ∧ c.1.1 ≤ (esLoc.g.st P).tcur + 1 ∧
      ((esLoc.g.st P).id.sendsIn c.1.1 || decide ((esLoc.g.st P).tcur + 1 < c.1.1)) = false ∧
      ((esM.g.st P).id.sendsIn c.1.1 || decide ((esM.g.st P).tcur + 1 < c.1.1)) = false ∧
      VR1Ok actEp esLoc esM P c s1Loc s1M ∧ s1Loc.vR c.1.1 = some rsLoc := by
  have hbad_eq : ((esM.g.st P).id.sendsIn c.1.1 || decide ((esM.g.st P).tcur + 1 < c.1.1)) =
      ((esLoc.g.st P).id.sendsIn c.1.1 || decide ((esLoc.g.st P).tcur + 1 < c.1.1)) := by
    simp only [(hinv.hparty_id P).1, (hinv.hparty_id P).2, (hinv.hparty_tcur P).2]
  by_cases hbad : ((esLoc.g.st P).id.sendsIn c.1.1 || decide ((esLoc.g.st P).tcur + 1 < c.1.1)) = true
  · right; left; exact ⟨by rw [vRecv_eq_bind]; simp [hbad],
      fun _ => by rw [vRecv_eq_bind]; simp [hbad_eq, hbad]⟩
  · simp only [Bool.not_eq_true] at hbad; have hbadM := hbad_eq.trans hbad
    have hbad0 := hbad
    rw [(hinv.hparty_id P).1, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hbad0
    rcases vRecvStep1_coupled (Dh := Dh) (encPt := encPt) hinv P c hbad with
      ⟨hL, hM⟩ | ⟨hL, hM⟩ | ⟨s1Loc, s1M, hs1⟩
    · left; exact ⟨by rw [vRecv_eq_bind]; simp [hbad, StateT.run_bind, hL],
        fun la => by rw [vRecv_eq_bind]; simp [hbadM, StateT.run_bind, hM la]⟩
    · right; left; exact ⟨by rw [vRecv_eq_bind]; simp [hbad, StateT.run_bind, hL],
        fun la => by rw [vRecv_eq_bind]; simp [hbadM, StateT.run_bind, hM la]⟩
    · cases hvL : s1Loc.vR c.1.1 with
      | none =>
        have hvM := hs1.vR_c; rw [hvL] at hvM; right; left
        exact ⟨by rw [vRecv_eq_bind]; simp [hbad, StateT.run_bind, hs1.hs1L, hvL],
          fun la => by rw [vRecv_eq_bind]; simp [hbadM, StateT.run_bind, hs1.hs1M la, hvM]⟩
      | some rsLoc => right; right; exact ⟨s1Loc, s1M, rsLoc, hbad0.1, hbad0.2, hbad, hbadM, hs1, hvL⟩

private theorem deliverE_side_step {la : Bool} {P : Party} {c : Fig8C Pt}
    {r : Record (Pl ℓ) (Header Pt × Ct)} {s1M : SideVP Pt} {vR_m : RRcv ⊕ ℕ}
    {tbl tbl' : ℕ → SessHSt Pt ℓ} {hM' : MultiHSt Pt} {res : Option (Option ((RRcv ⊕ ℕ) × ℕ × Pl ℓ))}
    (hab : esM.abort = false) (hwin : esM.g.win = false) (hinT : esM.g.inTransit P.other c = some r)
    (hbad : ((esM.g.st P).id.sendsIn c.1.1 || decide ((esM.g.st P).tcur + 1 < c.1.1)) = false)
    (hs1M : (vRecvStep1 (hkMN la) esM.g P (esM.g.st P) c).run esM.h = pure (some (some s1M), esM.h))
    (hvM_c : s1M.vR c.1.1 = some vR_m)
    (hfsRec : (simulateQ (pubIN la) (((hkMN la).fsRecv esM.g P c.1.1 vR_m c.1 c.2 (some r)).run esM.h)).run
      (fun _ => false, tbl) = pure ((res, hM'), (fun _ => false, tbl'))) :
    (simulateQ (pubIN la) ((deliverE (hkMN la) (fsN).maxSkip (bucketAuthCfg 1 tL) (P, c)).run esM)).run (fun _ => false, tbl) =
    match res with
    | none => pure ((none, { esM with h := hM', abort := true }), (fun _ => false, tbl'))
    | some none => pure ((some .rejected, { esM with h := hM' }), (fun _ => false, tbl'))
    | some (some (rsv', idxOut, pmOut)) =>
      pure ((some (.accepted c.1.1 idxOut (if esM.g.chall.contains r.pos then none else some pmOut)),
        { esM with g := esM.g.accept P { s1M with vR := Function.update s1M.vR c.1.1 (some rsv') } r.pos, h := hM' }),
        (fun _ => false, tbl')) := by
  rcases res with _ | (_ | ⟨_, _, _⟩) <;>
    (dsimp only; rw [deliverE_run_step1 (hkMN la) (fun _ _ _ _ => rfl) (fsN).maxSkip tL hab hwin hinT hbad hs1M hvM_c,
      simulateQ_bind, StateT.run_bind, hfsRec, pure_bind]; simp only [simulateQ_pure, StateT.run_pure])

private theorem deliverE_coupled (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (hinv : CInv phase1 (rem' + 1) actEp esLoc esM tblM tblL) (P : Party) (c : Fig8C Pt) :
    ∃ out actEp' esLoc' esM' tblM' tblL',
      (deliverE hkLocN (fsN).maxSkip (bucketAuthCfg 1 tL) (P, c)).run esLoc = pure (out, esLoc') ∧
      (simulateQ (pubIN false)
        ((deliverE (hkMN false) (fsN).maxSkip (bucketAuthCfg 1 tL) (P, c)).run esM)).run
        (fun _ => false, tblM) = pure ((out, esM'), (fun _ => false, tblM')) ∧
      (phase1 = true →
        (simulateQ (pubIN true)
          ((deliverE (hkMN true) (fsN).maxSkip (bucketAuthCfg 1 tL) (P, c)).run esM)).run
          (fun _ => false, tblL) = pure ((out, esM'), (fun _ => false, tblL'))) ∧
      (((esLoc'.abort || esLoc'.g.win) = true ∧ esM'.abort = esLoc'.abort ∧
          eraseSt esM'.g = eraseSt esLoc'.g) ∨
        CInv phase1 rem' actEp' esLoc' esM' tblM' tblL') := by
  have hwinM : esM.g.win = false := (eraseSt_win hinv.herase).trans hinv.hwin_loc
  have hinT_eq : esM.g.inTransit P.other c = esLoc.g.inTransit P.other c := by
    simp [GameState.inTransit, eraseSt_trans hinv.herase]
  have hchall_eq : esM.g.chall = esLoc.g.chall := eraseSt_chall hinv.herase
  have hinv_rem' := hinv.mono_rem (Nat.le_succ rem')
  have hesLoc_eta : ({ g := esLoc.g, h := esLoc.h } : LocESt Pt ℓ) = esLoc := by
    cases esLoc; simpa using hinv.habort_loc.symm
  have hesM_eta : ({ g := esM.g, h := esM.h } : SideESt Pt ℓ) = esM := by
    cases esM; simpa using hinv.habort_M.symm
  have hNoop : ∀ out, (deliverE hkLocN (fsN).maxSkip (bucketAuthCfg 1 tL) (P, c)).run esLoc = pure (out, esLoc) →
      (∀ la tbl, (simulateQ (pubIN la) ((deliverE (hkMN la) (fsN).maxSkip (bucketAuthCfg 1 tL) (P, c)).run esM)).run
        (fun _ => false, tbl) = pure ((out, esM), (fun _ => false, tbl))) →
      ∃ out' actEp' esLoc' esM' tblM' tblL',
        (deliverE hkLocN (fsN).maxSkip (bucketAuthCfg 1 tL) (P, c)).run esLoc = pure (out', esLoc') ∧
        (simulateQ (pubIN false) ((deliverE (hkMN false) (fsN).maxSkip (bucketAuthCfg 1 tL) (P, c)).run esM)).run
          (fun _ => false, tblM) = pure ((out', esM'), (fun _ => false, tblM')) ∧
        (phase1 = true → (simulateQ (pubIN true) ((deliverE (hkMN true) (fsN).maxSkip (bucketAuthCfg 1 tL) (P, c)).run esM)).run
          (fun _ => false, tblL) = pure ((out', esM'), (fun _ => false, tblL'))) ∧
        (((esLoc'.abort || esLoc'.g.win) = true ∧ esM'.abort = esLoc'.abort ∧ eraseSt esM'.g = eraseSt esLoc'.g) ∨
          CInv phase1 rem' actEp' esLoc' esM' tblM' tblL') := fun out hL hS =>
    ⟨out, actEp, esLoc, esM, tblM, tblL, hL, hS false tblM, fun _ => hS true tblL, Or.inr hinv_rem'⟩
  cases hinT : esLoc.g.inTransit P.other c with
  | none =>
    exact hNoop none (by dsimp only [deliverE]; simp [hinv.habort_loc, hinv.hwin_loc, hinT])
      fun _ _ => by dsimp only [deliverE]; simp [hinv.habort_M, hwinM, hinT_eq, hinT]
  | some r =>
    have hinTM : esM.g.inTransit P.other c = some r := hinT_eq.trans hinT
    have hr_pred := List.find?_some hinT
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr_pred
    rcases hinv.htrans r (List.mem_of_find?_eq_some hinT) with ⟨hr_ep, _, _⟩
    have hr_pos : r.pos = ⟨P.other, c.1.1, r.pos.idx⟩ := by
      have hep' : r.pos.epoch = c.1.1 := hr_ep.trans (by rw [hr_pred.2])
      rcases r with ⟨⟨_, _, _⟩, _, _⟩; dsimp only at hr_pred hep' ⊢
      cases hr_pred.1; subst hep'; rfl
    rcases vRecv_coupled_early_or_rs (Dh := Dh) (encPt := encPt) hinv P c (some r) with
      ⟨hL, hM⟩ | ⟨hL, hM⟩ | ⟨s1Loc, s1M, rsLoc, hsends_c, hle_succ, hbad, hbadM, hs1, hvL_c⟩
    · have hS : ∀ la tbl, (simulateQ (pubIN la)
          ((deliverE (hkMN la) (fsN).maxSkip (bucketAuthCfg 1 tL) (P, c)).run esM)).run
          (fun _ => false, tbl) = pure ((none, { esM with abort := true }), (fun _ => false, tbl)) :=
        fun la tbl => by
          dsimp only [deliverE]; simp only [StateT.run_bind, StateT.run_get, StateT.run_pure,
            StateT.run_modify, pure_bind, hinv.habort_M, hwinM, Bool.or_self, Bool.false_eq_true,
            ↓reduceIte, hinTM, run_liftH_eq, hM la, abortE, simulateQ_pure]
      exact ⟨none, actEp, { esLoc with abort := true }, { esM with abort := true }, tblM, tblL,
        by dsimp only [deliverE]; simp only [StateT.run_bind, StateT.run_get, StateT.run_pure,
          StateT.run_modify, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte, hinT, run_liftH_eq, hL, abortE],
        hS false tblM, fun _ => hS true tblL, Or.inl ⟨rfl, rfl, hinv.herase⟩⟩
    · exact hNoop (some .rejected)
        (by dsimp only [deliverE]; simp only [StateT.run_bind, StateT.run_get, StateT.run_pure,
          pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          hinT, run_liftH_eq, hL, bucketAuthCfg, Bool.false_and, hesLoc_eta])
        fun la _ => by dsimp only [deliverE]; simp only [StateT.run_bind, StateT.run_get, StateT.run_pure,
          pure_bind, hinv.habort_M, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinTM,
          run_liftH_eq, hM la, bucketAuthCfg, Bool.false_and, hesM_eta, simulateQ_pure]
    · have hvRc := hs1.vR_c; rw [hvL_c] at hvRc
      have hLoc_all := deliverE_run_step1 hkLocN (fun _ _ _ _ => rfl) (fsN).maxSkip tL hinv.habort_loc hinv.hwin_loc
        hinT hbad hs1.hs1L hvL_c
      conv at hLoc_all => rhs; dsimp only [hooksLocalMainSlot, hooksLocalSlot]; simp only [StateT.run_pure, pure_bind]
      cases ha : actEp c.1.1 with
      | none =>
        rw [ha] at hvRc
        cases hrec : (fsN).receive rsLoc c.1 c.2 with
        | none =>
          rw [hrec] at hLoc_all
          exact hNoop (some .rejected) (by simpa using hLoc_all) fun la tbl =>
            deliverE_side_step hinv.habort_M hwinM hinTM hbadM (hs1.hs1M la) hvRc
              (res := some none) (hM' := esM.h) (tbl' := tbl) (by simp [hooksFSMultiBucketAuth, hrec])
        | some rim =>
          rcases rim with ⟨rsLoc', idxOut, pmOut⟩; rw [hrec] at hLoc_all
          have hS : ∀ la tbl, (simulateQ (pubIN la)
              ((deliverE (hkMN la) (fsN).maxSkip (bucketAuthCfg 1 tL) (P, c)).run esM)).run
              (fun _ => false, tbl) =
              pure ((some (.accepted c.1.1 idxOut (if esLoc.g.chall.contains r.pos then none else some pmOut)),
                { esM with
                  g := esM.g.accept P
                    { s1M with vR := Function.update s1M.vR c.1.1 (some (.inl rsLoc')) } r.pos }),
                (fun _ => false, tbl)) := fun la tbl => by
            rw [deliverE_side_step hinv.habort_M hwinM hinTM hbadM (hs1.hs1M la) hvRc
              (res := some (some (.inl rsLoc', idxOut, pmOut))) (hM' := esM.h) (tbl' := tbl)
              (by simp [hooksFSMultiBucketAuth, hrec]), hchall_eq]
          exact ⟨_, actEp, _, _, tblM, tblL, hLoc_all, hS false tblM, fun _ => hS true tblL,
            Or.inr (by rw [hr_pos]; exact commit_accept_inl hinv P c r.pos.idx hsends_c hle_succ hs1 rsLoc' ha)⟩
      | some pair =>
        rcases pair with ⟨ssA, rsA⟩; rw [ha] at hvRc; rcases hvRc with ⟨rfl, hvRc⟩
        let sIdx := sIdxMain q tL c.1.1; let bk := (esM.h.book sIdx).getD {}
        have ha_inv := (hinv.hact c.1.1 ssA rsLoc ha).2.2.2.2.1
        have hmatch : ((esM.h.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (c.1, c.2)) =
            some (r.pos.idx, r.ct.1, r.ct.2) := by
          have := fsTrans_find_eq hinv hsends_c ha; rw [hinT] at this; exact this
        rcases fsRecv_inr_slot C encT idOf Dh hD encPt hℓ q qep true phase1 tL par ks ssA rsLoc
            esM.g P c.1.1 sIdx c.1 c.2 (some r) esM.h tblM tblL ha_inv
            (fun hn => by rw [hmatch] at hn; cases hn) with ⟨hn, _⟩ | hstep
        · rw [hmatch] at hn; cases hn
        · cases hrec : (fsN).receive rsLoc c.1 c.2 with
          | none =>
            dsimp only [locFS] at hrec; rw [hrec] at hLoc_all hstep
            rcases hstep with ⟨tblM', tblL', hne, hdM, hdL, ha_inv'⟩
            exact ⟨some .rejected, actEp, esLoc, esM, tblM', tblL', by simpa using hLoc_all,
              deliverE_side_step hinv.habort_M hwinM hinTM hbadM (hs1.hs1M false) hvRc hdM,
              fun hp1 => deliverE_side_step hinv.habort_M hwinM hinTM hbadM (hs1.hs1M true) hvRc (hdL hp1),
              Or.inr (inv_upd_slot_rej (book' := esM.h.book) hinv c.1.1 ha ⟨ha_inv', rfl, rfl⟩
                fun sIdx' hs => ⟨rfl, (hne sIdx' hs).1, (hne sIdx' hs).2⟩)⟩
          | some rim =>
            rcases rim with ⟨rsLoc', idxOut, pmOut⟩; dsimp only [locFS] at hrec
            rw [hrec] at hLoc_all hstep; rcases hstep with ⟨sM', sL', hidx_fn, hdM, hdL, ha_inv'⟩
            have hidx_eq : r.pos.idx = idxOut := hidx_fn _ hmatch
            refine ⟨_, Function.update actEp c.1.1 (some (ssA, rsLoc')), _, _,
              Function.update tblM sIdx sM', Function.update tblL sIdx sL', hLoc_all,
              by rw [deliverE_side_step hinv.habort_M hwinM hinTM hbadM (hs1.hs1M false) hvRc hdM, hchall_eq],
              fun hp1 => by
                rw [deliverE_side_step hinv.habort_M hwinM hinTM hbadM (hs1.hs1M true) hvRc (hdL hp1), hchall_eq],
              Or.inr ?_⟩
            rw [hr_pos, hidx_eq]
            exact commit_accept_slot_upd hinv P c idxOut hsends_c hle_succ hs1 ha sM'
              (Function.update tblL sIdx sL') rfl rfl (fun sIdx' hs => ⟨rfl, rfl, fun _ => by simp [sIdx, hs]⟩)
              (by simpa [sIdx, bk] using ha_inv')

private theorem injectE_side_step {la : Bool} {P : Party} {c : Fig8C Pt}
    {s1M : SideVP Pt} {vR_m : RRcv ⊕ ℕ} {tbl tbl' : ℕ → SessHSt Pt ℓ} {hM' : MultiHSt Pt}
    {res : Option (Option ((RRcv ⊕ ℕ) × ℕ × Pl ℓ))}
    (hab : esM.abort = false) (hwin : esM.g.win = false)
    (hguard : ((esM.g.inTransit P.other c).isSome || !(esM.g.safeInj 3)) = false)
    (hbad : ((esM.g.st P).id.sendsIn c.1.1 || decide ((esM.g.st P).tcur + 1 < c.1.1)) = false)
    (hs1M : (vRecvStep1 (hkMN la) esM.g P (esM.g.st P) c).run esM.h = pure (some (some s1M), esM.h))
    (hvM_c : s1M.vR c.1.1 = some vR_m)
    (hfsRec : (simulateQ (pubIN la) (((hkMN la).fsRecv esM.g P c.1.1 vR_m c.1 c.2 none).run esM.h)).run
      (fun _ => false, tbl) = pure ((res, hM'), (fun _ => false, tbl'))) :
    (simulateQ (pubIN la) ((injectE (hkMN la) 3 qep (bucketAuthCfg 1 tL) (P, c)).run esM)).run (fun _ => false, tbl) =
    match res with
    | none => pure ((none, { esM with h := hM', abort := true }), (fun _ => false, tbl'))
    | some none => pure ((some .rejected, { esM with h := hM' }), (fun _ => false, tbl'))
    | some (some (rsv', idxOut, pmOut)) =>
      if qep + 1 < c.1.1 then pure ((some .rejected, { esM with h := hM' }), (fun _ => false, tbl'))
      else if esM.g.trivial 3 ⟨P.other, c.1.1, idxOut⟩ then
        pure ((some (.accepted c.1.1 idxOut (some pmOut)),
          { esM with g := esM.g.accept P { s1M with vR := Function.update s1M.vR c.1.1 (some rsv') } ⟨P.other, c.1.1, idxOut⟩, h := hM' }),
          (fun _ => false, tbl'))
      else if lastLeakGuessAdmissible 3 tL c.1.1 then
        pure ((some .rejected, { esM with g := { esM.g with win := true }, h := hM' }), (fun _ => false, tbl'))
      else pure ((some .rejected, { esM with h := hM' }), (fun _ => false, tbl')) := by
  rcases res with _ | (_ | ⟨_, idxOut, _⟩)
  · dsimp only; rw [injectE_run_step1 (hkMN la) (fun _ _ _ _ => rfl) qep tL hab hwin hguard hbad hs1M hvM_c,
      simulateQ_bind, StateT.run_bind, hfsRec, pure_bind]; simp only [simulateQ_pure, StateT.run_pure]
  · dsimp only; rw [injectE_run_step1 (hkMN la) (fun _ _ _ _ => rfl) qep tL hab hwin hguard hbad hs1M hvM_c,
      simulateQ_bind, StateT.run_bind, hfsRec, pure_bind]; simp only [simulateQ_pure, StateT.run_pure]
  · dsimp only; rw [injectE_run_step1 (hkMN la) (fun _ _ _ _ => rfl) qep tL hab hwin hguard hbad hs1M hvM_c,
      simulateQ_bind, StateT.run_bind, hfsRec, pure_bind]
    by_cases h1 : qep + 1 < c.1.1
    · simp only [h1, ↓reduceIte, simulateQ_pure, StateT.run_pure]
    · simp only [h1, ↓reduceIte]
      cases esM.g.trivial 3 ⟨P.other, c.1.1, idxOut⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases lastLeakGuessAdmissible 3 tL c.1.1
        · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure, StateT.run_pure]
        · simp only [↓reduceIte, simulateQ_pure, StateT.run_pure]
      · simp only [↓reduceIte, simulateQ_pure, StateT.run_pure]

private def InjectPost (phase1 : Bool) (rem' : ℕ)
    (esLoc : LocESt Pt ℓ) (esM : SideESt Pt ℓ) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (P : Party) (c : Fig8C Pt) : Prop :=
  (phase1 = true ∧ ∃ hL' tblL',
    (simulateQ (pubIN true)
      ((injectE (hkMN true) 3 qep (bucketAuthCfg 1 tL) (P, c)).run esM)).run
      (fun _ => false, tblL) =
      pure ((none, { esM with h := hL', abort := true }), (fun _ => false, tblL')) ∧
    hL'.lfWin = true) ∨
  (∃ out actEp' esLoc' esM' tblM' tblL',
    (injectE hkLocN 3 qep (bucketAuthCfg 1 tL) (P, c)).run esLoc = pure (out, esLoc') ∧
    (simulateQ (pubIN false)
      ((injectE (hkMN false) 3 qep (bucketAuthCfg 1 tL) (P, c)).run esM)).run
      (fun _ => false, tblM) = pure ((out, esM'), (fun _ => false, tblM')) ∧
    esM'.g.win = esLoc'.g.win ∧
    (((esLoc'.abort || esLoc'.g.win) = true ∧ esM'.abort = esLoc'.abort ∧
        eraseSt esM'.g = eraseSt esLoc'.g) ∨
      (esLoc'.g.win = false ∧
        (phase1 = true →
          (simulateQ (pubIN true)
            ((injectE (hkMN true) 3 qep (bucketAuthCfg 1 tL) (P, c)).run esM)).run
            (fun _ => false, tblL) = pure ((out, esM'), (fun _ => false, tblL'))) ∧
        CInv phase1 rem' actEp' esLoc' esM' tblM' tblL')))

local notation "InjP" => InjectPost (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
  (idOf := idOf) (q := q) (qep := qep) (tL := tL) (par := par) (ks := ks) (bs := bs)

private theorem injectE_coupled (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (hinv : CInv phase1 (rem' + 1) actEp esLoc esM tblM tblL) (P : Party) (c : Fig8C Pt) :
    InjP phase1 rem' esLoc esM tblM tblL P c := by
  have hwinM : esM.g.win = false := (eraseSt_win hinv.herase).trans hinv.hwin_loc
  have hinT_eq : esM.g.inTransit P.other c = esLoc.g.inTransit P.other c := by
    simp [GameState.inTransit, eraseSt_trans hinv.herase]
  have hsafe_eq : esM.g.safeInj 3 = esLoc.g.safeInj 3 := eraseSt_safeInj hinv.herase 3
  have htL_eq : esM.g.tL = esLoc.g.tL := eraseSt_tL hinv.herase
  have hesLoc_eta : ({ g := esLoc.g, h := esLoc.h } : LocESt Pt ℓ) = esLoc := by
    cases esLoc; simpa using hinv.habort_loc.symm
  have hesM_eta : ({ g := esM.g, h := esM.h } : SideESt Pt ℓ) = esM := by
    cases esM; simpa using hinv.habort_M.symm
  have hinv_rem' := hinv.mono_rem (Nat.le_succ rem')
  have hNoop : ∀ out, (injectE hkLocN 3 qep (bucketAuthCfg 1 tL) (P, c)).run esLoc = pure (out, esLoc) →
      (∀ la tbl, (simulateQ (pubIN la) ((injectE (hkMN la) 3 qep (bucketAuthCfg 1 tL) (P, c)).run esM)).run
        (fun _ => false, tbl) = pure ((out, esM), (fun _ => false, tbl))) →
      InjP phase1 rem' esLoc esM tblM tblL P c := fun out hL hS =>
    Or.inr ⟨out, actEp, esLoc, esM, tblM, tblL, hL, hS false tblM, hwinM.trans hinv.hwin_loc.symm,
      Or.inr ⟨hinv.hwin_loc, fun _ => hS true tblL, hinv_rem'⟩⟩
  by_cases hguard : ((esLoc.g.inTransit P.other c).isSome || !(esLoc.g.safeInj 3)) = true
  · have hguardM : ((esM.g.inTransit P.other c).isSome || !(esM.g.safeInj 3)) = true := by
      rw [hinT_eq, hsafe_eq]; exact hguard
    exact hNoop none
      (by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
        hinv.habort_loc, hinv.hwin_loc, Bool.false_or, Bool.or_assoc, hguard, ↓reduceIte])
      fun _ _ => by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
        hinv.habort_M, hwinM, Bool.false_or, Bool.or_assoc, hguardM, ↓reduceIte, simulateQ_pure]
  · simp only [Bool.not_eq_true] at hguard
    have hguardM : ((esM.g.inTransit P.other c).isSome || !(esM.g.safeInj 3)) = false := by
      rw [hinT_eq, hsafe_eq]; exact hguard
    have hinT : esLoc.g.inTransit P.other c = none := by
      cases h : esLoc.g.inTransit P.other c with | none => rfl | some _ => simp [h] at hguard
    rcases vRecv_coupled_early_or_rs (Dh := Dh) (encPt := encPt) hinv P c none with
      ⟨hL, hM⟩ | ⟨hL, hM⟩ | ⟨s1Loc, s1M, rsLoc, hsends_c, hle_succ, hbad, hbadM, hs1, hvL_c⟩
    · exact Or.inr ⟨none, actEp, { esLoc with abort := true }, { esM with abort := true }, tblM, tblL,
        by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, StateT.run_pure,
          StateT.run_modify, pure_bind, hinv.habort_loc, hinv.hwin_loc, Bool.false_or, Bool.or_assoc,
          hguard, Bool.false_eq_true, ↓reduceIte, run_liftH_eq, hL, abortE],
        by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, StateT.run_pure,
          StateT.run_modify, pure_bind, hinv.habort_M, hwinM, Bool.false_or, Bool.or_assoc,
          hguardM, Bool.false_eq_true, ↓reduceIte, run_liftH_eq, hM false, abortE, simulateQ_pure],
        hwinM.trans hinv.hwin_loc.symm, Or.inl ⟨rfl, rfl, hinv.herase⟩⟩
    · exact hNoop (some .rejected)
        (by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
          hinv.habort_loc, hinv.hwin_loc, Bool.false_or, Bool.or_assoc, hguard, Bool.false_eq_true,
          ↓reduceIte, run_liftH_eq, hL, hesLoc_eta])
        fun la _ => by dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
          hinv.habort_M, hwinM, Bool.false_or, Bool.or_assoc, hguardM, Bool.false_eq_true, ↓reduceIte,
          run_liftH_eq, hM la, hesM_eta, simulateQ_pure]
    · have hvRc := hs1.vR_c; rw [hvL_c] at hvRc
      have hLoc_all := injectE_run_step1 hkLocN (fun _ _ _ _ => rfl) qep tL hinv.habort_loc hinv.hwin_loc
        hguard hbad hs1.hs1L hvL_c
      conv at hLoc_all => rhs; dsimp only [hooksLocalMainSlot, hooksLocalSlot]; simp only [StateT.run_pure, pure_bind]
      have hAcceptOrWin : ∀ {rsLoc' : RRcv} {rsv' : RRcv ⊕ ℕ} {idxOut : ℕ} {pmOut : Pl ℓ}
          {actEp' : ActMap} {hM' : MultiHSt Pt} {tblM' tblL' : ℕ → SessHSt Pt ℓ}
          (hqep_gt : ¬ (qep + 1 < c.1.1)),
          (fsN).receive rsLoc c.1 c.2 = some (rsLoc', idxOut, pmOut) →
          let sideVal (tbl' : ℕ → SessHSt Pt ℓ) :=
            if esLoc.g.trivial 3 ⟨P.other, c.1.1, idxOut⟩ then
              pure ((some (.accepted c.1.1 idxOut (some pmOut)),
                { esM with
                  g := esM.g.accept P
                    { s1M with vR := Function.update s1M.vR c.1.1 (some rsv') } ⟨P.other, c.1.1, idxOut⟩,
                  h := hM' }), (fun _ => false, tbl'))
            else if lastLeakGuessAdmissible 3 tL c.1.1 then
              pure ((some .rejected, { esM with g := { esM.g with win := true }, h := hM' }),
                (fun _ => false, tbl'))
            else pure ((some .rejected, { esM with h := hM' }), (fun _ => false, tbl'))
          (simulateQ (pubIN false)
            ((injectE (hkMN false) 3 qep (bucketAuthCfg 1 tL) (P, c)).run esM)).run
            (fun _ => false, tblM) = sideVal tblM' →
          (phase1 = true →
            (simulateQ (pubIN true)
              ((injectE (hkMN true) 3 qep (bucketAuthCfg 1 tL) (P, c)).run esM)).run
              (fun _ => false, tblL) = sideVal tblL') →
          CInv phase1 rem' actEp'
            { esLoc with
              g := esLoc.g.accept P
                { s1Loc with vR := Function.update s1Loc.vR c.1.1 (some rsLoc') } ⟨P.other, c.1.1, idxOut⟩ }
            { esM with
              g := esM.g.accept P
                { s1M with vR := Function.update s1M.vR c.1.1 (some rsv') } ⟨P.other, c.1.1, idxOut⟩,
              h := hM' } tblM' tblL' →
          (lastLeakGuessAdmissible 3 tL c.1.1 = false →
            CInv phase1 rem' actEp esLoc { esM with h := hM' } tblM' tblL') →
          InjP phase1 rem' esLoc esM tblM tblL P c := by
        intro rsLoc' rsv' idxOut pmOut actEp' hM' tblM' tblL' hqep_gt hrec sideVal hSideM hSideL hAcc hRej
        have hLoc' := hLoc_all; rw [hrec] at hLoc'; simp only [hqep_gt, ↓reduceIte] at hLoc'
        by_cases htriv : esLoc.g.trivial 3 ⟨P.other, c.1.1, idxOut⟩ = true
        · simp only [htriv, ↓reduceIte, sideVal] at hLoc' hSideM
          exact Or.inr ⟨some (.accepted c.1.1 idxOut (some pmOut)), actEp', _, _, tblM', tblL',
            hLoc', hSideM, by simpa [GameState.accept, GameState.delete] using hwinM.trans hinv.hwin_loc.symm,
            Or.inr ⟨by simpa [GameState.accept, GameState.delete] using hinv.hwin_loc,
              fun hp1 => by simpa [htriv, sideVal] using hSideL hp1, hAcc⟩⟩
        · simp only [Bool.not_eq_true] at htriv; simp only [htriv, Bool.false_eq_true, ↓reduceIte, sideVal] at hLoc' hSideM
          by_cases hinjF : lastLeakGuessAdmissible 3 tL c.1.1 = true
          · simp only [hinjF, ↓reduceIte] at hLoc' hSideM
            exact Or.inr ⟨some .rejected, actEp, { esLoc with g := { esLoc.g with win := true } },
              { esM with g := { esM.g with win := true }, h := hM' }, tblM', tblL', hLoc', hSideM, rfl,
              Or.inl ⟨by simp, hinv.habort_M.trans hinv.habort_loc.symm, eraseSt_win_true hinv.herase⟩⟩
          · simp only [Bool.not_eq_true] at hinjF; simp only [hinjF, Bool.false_eq_true, ↓reduceIte] at hLoc' hSideM
            exact Or.inr ⟨some .rejected, actEp, esLoc, { esM with h := hM' }, tblM', tblL', hLoc', hSideM,
              hwinM.trans hinv.hwin_loc.symm, Or.inr ⟨hinv.hwin_loc,
                fun hp1 => by simpa [htriv, hinjF, sideVal] using hSideL hp1, hRej hinjF⟩⟩
      cases ha : actEp c.1.1 with
      | none =>
        rw [ha] at hvRc
        cases hrec : (fsN).receive rsLoc c.1 c.2 with
        | none =>
          rw [hrec] at hLoc_all
          exact hNoop (some .rejected) (by simpa using hLoc_all) fun la tbl =>
            injectE_side_step hinv.habort_M hwinM hguardM hbadM (hs1.hs1M la) hvRc
              (res := some none) (hM' := esM.h) (tbl' := tbl) (by simp [hooksFSMultiBucketAuth, hrec])
        | some rim =>
          rcases rim with ⟨rsLoc', idxOut, pmOut⟩
          have hS : ∀ la tbl, (simulateQ (pubIN la)
              ((injectE (hkMN la) 3 qep (bucketAuthCfg 1 tL) (P, c)).run esM)).run (fun _ => false, tbl) =
              if qep + 1 < c.1.1 then pure ((some .rejected, esM), (fun _ => false, tbl))
              else if esLoc.g.trivial 3 ⟨P.other, c.1.1, idxOut⟩ then
                pure ((some (.accepted c.1.1 idxOut (some pmOut)),
                  { esM with
                    g := esM.g.accept P
                      { s1M with vR := Function.update s1M.vR c.1.1 (some (.inl rsLoc')) }
                      ⟨P.other, c.1.1, idxOut⟩ }), (fun _ => false, tbl))
              else if lastLeakGuessAdmissible 3 tL c.1.1 then
                pure ((some .rejected, { esM with g := { esM.g with win := true } }),
                  (fun _ => false, tbl))
              else pure ((some .rejected, esM), (fun _ => false, tbl)) := fun la tbl => by
            rw [injectE_side_step hinv.habort_M hwinM hguardM hbadM (hs1.hs1M la) hvRc
              (res := some (some (.inl rsLoc', idxOut, pmOut))) (hM' := esM.h) (tbl' := tbl)
              (by simp [hooksFSMultiBucketAuth, hrec])]
            simp only [eraseSt_trivial hinv.herase 3 ⟨P.other, c.1.1, idxOut⟩]
          by_cases hqep_gt : qep + 1 < c.1.1
          · rw [hrec] at hLoc_all; simp only [hqep_gt, ↓reduceIte] at hLoc_all
            exact hNoop (some .rejected) (by simpa using hLoc_all) fun la tbl => by simpa [hqep_gt] using hS la tbl
          · exact hAcceptOrWin hqep_gt hrec
              (by simpa [hqep_gt] using hS false tblM)
              (fun _ => by simpa [hqep_gt] using hS true tblL)
              (commit_accept_inl hinv P c idxOut hsends_c hle_succ hs1 rsLoc' ha) (fun _ => hinv_rem')
      | some pair =>
        rcases pair with ⟨ssA, rsA⟩; rw [ha] at hvRc; rcases hvRc with ⟨rfl, hvRc⟩
        let sIdx := sIdxMain q tL c.1.1; let bk := (esM.h.book sIdx).getD {}
        rcases hinv.hact c.1.1 ssA rsLoc ha with ⟨hh1, hqep_le, hvg, _, ha_inv, _, htr_bk⟩
        have hqep_gt : ¬ (qep + 1 < c.1.1) := by omega
        have hvg_adm : lastLeakGuessAdmissible 3 tL c.1.1 = true := by
          simp only [validGuessBucketParAuth, Bool.and_eq_true] at hvg; exact hvg.1
        have hmatch : ((esM.h.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (c.1, c.2)) = none := by
          have := fsTrans_find_eq hinv hsends_c ha; rw [hinT] at this; exact this
        cases phase1 with
        | false =>
          rcases hinv.hphase2 rfl with ⟨cur, htL_cur, _, hle_cur⟩
          have hheal_M : healedBy esM.g.tL (2 + 1) c.1.1 = false := by
            have := hle_cur c.1.1 (by simp [ha]); rw [htL_eq, htL_cur]; simp [healedBy]; omega
          have hcs_step : ∃ (book1 : ℕ → Option (FSMultiBook Pt Ct)) (tblM1 : ℕ → SessHSt Pt ℓ),
              ((bk.sCorr = true ∧ book1 = esM.h.book ∧ tblM1 = tblM) ∨
               (bk.sCorr = false ∧ ∃ sM_cs,
                 (corruptSenderH GN (hp 0 0 false) () : StateT (SessHSt Pt ℓ) ProbComp _).run
                   (tblM sIdx) = pure (some ssA, sM_cs) ∧
                 book1 = Function.update esM.h.book sIdx (some { bk with sCorr := true }) ∧
                 tblM1 = Function.update tblM sIdx sM_cs)) ∧
              ((book1 sIdx).getD {}).sCorr = true ∧ ((book1 sIdx).getD {}).fsCount = bk.fsCount ∧
              ((book1 sIdx).getD {}).fsTrans = bk.fsTrans ∧
              ActiveSessInv C ℓ encT idOf false (ks sIdx) ssA rsLoc ((book1 sIdx).getD {}) (tblM1 sIdx) (tblL sIdx) ∧
              (∀ sIdx', sIdx' ≠ sIdx → book1 sIdx' = esM.h.book sIdx' ∧ tblM1 sIdx' = tblM sIdx') := by
            cases hsc : bk.sCorr with
            | true => exact ⟨esM.h.book, tblM, Or.inl ⟨rfl, rfl, rfl⟩, hsc, rfl, rfl, ha_inv, fun _ _ => ⟨rfl, rfl⟩⟩
            | false =>
              rcases activeSessInv_corruptSender C ℓ encT idOf ha_inv with ⟨sM_cs, hcs, ha_cs⟩
              let book1 := Function.update esM.h.book sIdx (some { bk with sCorr := true })
              exact ⟨book1, Function.update tblM sIdx sM_cs, Or.inr ⟨rfl, sM_cs, hcs, rfl, rfl⟩,
                by simp [book1, sIdx, bk], by simp [book1, sIdx, bk], by simp [book1, sIdx, bk],
                by simpa [book1, sIdx, bk] using ha_cs, fun sIdx' hs => ⟨by simp [book1, hs], by simp [hs]⟩⟩
          rcases hcs_step with ⟨book1, tblM1, hcs_cases, h1_sc, h1_cnt, h1_tr, ha_inv1, h1_ne⟩
          let h1 : MultiHSt Pt := { esM.h with book := book1 }
          have hfsRec_run : ∀ {res' h' tbl'},
              (simulateQ (pubIN false) ((liftFSMultiBucket sIdx (injectQuery (SenderState := RSnd)
                (ReceiverState := RRcv) (Message := Pl ℓ) c.1 c.2)).run h1)).run (fun _ => false, tblM1) =
                pure ((res', h'), (fun _ => false, tbl')) →
              (simulateQ (pubIN false) (((hkMN false).fsRecv esM.g P c.1.1 (.inr sIdx) c.1 c.2 none).run esM.h)).run
                (fun _ => false, tblM) =
              match res' with
              | some .rejected => pure ((some none, h'), (fun _ => false, tbl'))
              | some (.accepted i (some m)) =>
                let bk' := (h'.book sIdx).getD {}
                pure ((some (some (.inr sIdx, i, m)),
                  { h' with book := Function.update h'.book sIdx (some { bk' with fsTrans := bk'.fsTrans.filter (·.1 != i) }) }),
                  (fun _ => false, tbl'))
              | some (.accepted i none) =>
                let bk' := (h'.book sIdx).getD {}
                pure ((none,
                  { h' with book := Function.update h'.book sIdx (some { bk' with fsTrans := bk'.fsTrans.filter (·.1 != i) }) }),
                  (fun _ => false, tbl'))
              | none => pure ((none, h'), (fun _ => false, tbl')) := fun {res' h' tbl'} hinjQ => by
            dsimp only [hooksFSMultiBucketAuth]
            rcases hcs_cases with ⟨hsc_u, rfl, rfl⟩ | ⟨hsc_u, sM_cs, hcs, rfl, rfl⟩
            on_goal 1 =>
              simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, simulateQ_bind,
                beq_hdr_fig8e, hmatch, Option.isNone_none, hheal_M, Bool.not_false, sIdx, bk, hsc_u,
                Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, h1, hinjQ]
            on_goal 2 =>
              simp only [StateT.run_bind, StateT.run_get, pure_bind, simulateQ_bind, bind_assoc,
                beq_hdr_fig8e, hmatch, Option.isNone_none, hheal_M, Bool.not_false, sIdx, bk, hsc_u, Bool.true_and, ↓reduceIte]
              rw [liftFS_corruptSender_run sIdx esM.h tblM hcs]
              simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure,
                simulateQ_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, sIdx, bk, h1, hinjQ]
            all_goals
              rcases res' with _ | (_ | ⟨i, _ | m⟩) <;>
                simp only [pure_bind, StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure,
                  simulateQ_pure, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.getD_none]
          have hRej2 : ∀ {tblM' : ℕ → SessHSt Pt ℓ},
              (fsN).receive rsLoc c.1 c.2 = none →
              (simulateQ (pubIN false) ((liftFSMultiBucket sIdx (injectQuery (SenderState := RSnd)
                (ReceiverState := RRcv) (Message := Pl ℓ) c.1 c.2)).run h1)).run (fun _ => false, tblM1) =
                pure ((some .rejected, h1), (fun _ => false, tblM')) →
              ActiveSessInv C ℓ encT idOf false (ks sIdx) ssA rsLoc ((book1 sIdx).getD {}) (tblM' sIdx) (tblL sIdx) →
              (∀ sIdx', sIdx' ≠ sIdx → tblM' sIdx' = tblM sIdx') →
              InjP false rem' esLoc esM tblM tblL P c := fun {tblM'} hrec_n hiM ha_n hne_m =>
            Or.inr ⟨some .rejected, actEp, esLoc, { esM with h := h1 }, tblM', tblL, by simpa [hrec_n] using hLoc_all,
              by rw [injectE_side_step hinv.habort_M hwinM hguardM hbadM (hs1.hs1M false) hvRc (hfsRec_run hiM)],
              hwinM.trans hinv.hwin_loc.symm, Or.inr ⟨hinv.hwin_loc, fun h => Bool.noConfusion h,
                inv_upd_slot_rej (book' := book1) hinv c.1.1 ha ⟨ha_n, h1_cnt, h1_tr⟩
                  fun sIdx' hs => ⟨(h1_ne sIdx' hs).1, hne_m sIdx' hs, fun h => Bool.noConfusion h⟩⟩⟩
          cases hpub : lPubOf protoSignalCodec c.2.2 with
          | none =>
            exact hRej2 (by dsimp only [locFS]; rw [lFS_receive_eq, hpub])
              (run_lift_inject_none C encT idOf false sIdx c.1 c.2 hpub h1 tblM1) ha_inv1 fun sIdx' hs => (h1_ne sIdx' hs).2
          | some p =>
            have hinj2 := activeSessInv_inject_phase2 C ℓ encT idOf ha_inv1 h1_sc c.1 c.2 (by rw [h1_tr]; exact hmatch) p hpub
            cases hrec : (fsN).receive rsLoc c.1 c.2 with
            | none =>
              dsimp only [locFS] at hrec; rw [hrec] at hinj2; rcases hinj2 with ⟨sM', hiM, ha_inv'⟩
              exact hRej2 hrec (run_lift_inject_some C encT idOf false sIdx c.1 c.2 p hpub h1 tblM1 hiM)
                (by simpa [sIdx] using ha_inv') fun sIdx' hs => by simp [sIdx, hs, (h1_ne sIdx' hs).2]
            | some rim =>
              rcases rim with ⟨rsLoc', idxOut, pmOut⟩; dsimp only [locFS] at hrec; rw [hrec] at hinj2
              rcases hinj2 with ⟨sM', hiM, hpm1, ha_inv2⟩
              have hpm_eq : (p, pmOut.2) = pmOut := Prod.ext hpm1.symm rfl
              let bk1 := (book1 sIdx).getD {}
              let book2 := Function.update book1 sIdx (some { bk1 with fsTrans := bk1.fsTrans.filter (·.1 != idxOut) })
              have hSide_M := injectE_side_step hinv.habort_M hwinM hguardM hbadM (hs1.hs1M false) hvRc
                (by simpa [Option.map_some, withPub, hpm_eq, bk1, h1] using
                  hfsRec_run (run_lift_inject_some C encT idOf false sIdx c.1 c.2 p hpub h1 tblM1 hiM))
              simp only [hqep_gt, ↓reduceIte, eraseSt_trivial hinv.herase 3 ⟨P.other, c.1.1, idxOut⟩] at hSide_M
              exact hAcceptOrWin (actEp' := Function.update actEp c.1.1 (some (ssA, rsLoc')))
                (hM' := { esM.h with book := book2 }) (tblM' := Function.update tblM1 sIdx sM') (tblL' := tblL)
                hqep_gt hrec hSide_M (fun h => Bool.noConfusion h)
                (commit_accept_slot_upd hinv P c idxOut hsends_c hle_succ hs1 ha sM' tblL h1_cnt h1_tr
                  (fun sIdx' hs => ⟨(h1_ne sIdx' hs).1, (h1_ne sIdx' hs).2, fun h => Bool.noConfusion h⟩)
                  (by simpa [sIdx, bk1] using ha_inv2))
                (fun hf => by rw [hvg_adm] at hf; cases hf)
        | true =>
          have hpl_false := (hinv.hphase1 rfl).1
          have hheal_M : healedBy esM.g.tL 3 c.1.1 = true := by
            rw [htL_eq]; exact healedBy_of_not_postLeak tL esLoc.g c.1.1 hpl_false hvg_adm
          rcases fsRecv_inr_slot C encT idOf Dh hD encPt hℓ q qep true true tL par ks ssA rsLoc
              esM.g P c.1.1 sIdx c.1 c.2 none esM.h tblM tblL ha_inv (fun _ => ⟨rfl, hheal_M⟩) with
            ⟨_, _, sL', hlf⟩ | hstep
          · exact Or.inl ⟨rfl, { esM.h with lfWin := true }, Function.update tblL sIdx sL',
              injectE_side_step hinv.habort_M hwinM hguardM hbadM (hs1.hs1M true) hvRc hlf, rfl⟩
          · cases hrec : (fsN).receive rsLoc c.1 c.2 with
            | none =>
              dsimp only [locFS] at hrec; rw [hrec] at hLoc_all hstep
              rcases hstep with ⟨tblM', tblL', hne, hiM, hiL, ha_inv'⟩
              exact Or.inr ⟨some .rejected, actEp, esLoc, esM, tblM', tblL', by simpa using hLoc_all,
                injectE_side_step hinv.habort_M hwinM hguardM hbadM (hs1.hs1M false) hvRc hiM,
                hwinM.trans hinv.hwin_loc.symm, Or.inr ⟨hinv.hwin_loc,
                  fun _ => injectE_side_step hinv.habort_M hwinM hguardM hbadM (hs1.hs1M true) hvRc (hiL rfl),
                  inv_upd_slot_rej (book' := esM.h.book) hinv c.1.1 ha ⟨ha_inv', rfl, rfl⟩
                    fun sIdx' hs => ⟨rfl, (hne sIdx' hs).1, (hne sIdx' hs).2⟩⟩⟩
            | some rim =>
              rcases rim with ⟨rsLoc', idxOut, pmOut⟩; dsimp only [locFS] at hrec; rw [hrec] at hstep
              rcases hstep with ⟨sM', sL', _, hiM, hiL, ha_inv'⟩
              let book' := Function.update esM.h.book sIdx (some { bk with fsTrans := bk.fsTrans.filter (·.1 != idxOut) })
              have hS : ∀ {la tbl s'},
                  (simulateQ (pubIN la)
                    (((hkMN la).fsRecv esM.g P c.1.1 (.inr sIdx) c.1 c.2 none).run esM.h)).run
                    (fun _ => false, tbl) =
                    pure ((some (some (.inr sIdx, idxOut, pmOut)), { esM.h with book := book' }),
                      (fun _ => false, Function.update tbl sIdx s')) → _ := fun {la tbl s'} hrun => by
                have h := injectE_side_step hinv.habort_M hwinM hguardM hbadM (hs1.hs1M la) hvRc hrun
                simpa [hqep_gt, eraseSt_trivial hinv.herase 3 ⟨P.other, c.1.1, idxOut⟩] using h
              exact hAcceptOrWin (actEp' := Function.update actEp c.1.1 (some (ssA, rsLoc')))
                (hM' := { esM.h with book := book' }) (tblM' := Function.update tblM sIdx sM')
                (tblL' := Function.update tblL sIdx sL') hqep_gt hrec (hS hiM) (fun _ => hS (hiL rfl))
                (commit_accept_slot_upd hinv P c idxOut hsends_c hle_succ hs1 ha sM'
                  (Function.update tblL sIdx sL') rfl rfl (fun sIdx' hs => ⟨rfl, rfl, fun _ => by simp [sIdx, hs]⟩)
                  (by simpa [sIdx, bk] using ha_inv'))
                (fun hf => by rw [hvg_adm] at hf; cases hf)

/-! ## 4. Unified Adversary Induction & Initial State Coupling -/

private theorem coupling_lePhase (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (oa : Fig8Adv Pt ℓ) :
    ∀ (phase1 : Bool) (rem : ℕ) (actEp : ActMap) (esLoc : LocESt Pt ℓ) (esM : SideESt Pt ℓ)
      (tblM tblL : ℕ → SessHSt Pt ℓ),
      oa.IsQueryBoundP (isGameQuery (G := CryptoGames.SM.spec (Fig8St Pt) (Pl ℓ) (BitVec 256) (Fig8C Pt))) rem →
      oa.IsQueryBoundP (fun t => CryptoGames.LibsignalSM.Proofs.SessionShort.badSendMsg
        (St := Fig8St Pt) (Coins := BitVec 256) (C := Fig8C Pt) (fun m : Pl ℓ => atomicShortPubB m.1) t = true) 0 →
      CInv phase1 rem actEp esLoc esM tblM tblL →
      LePhase phase1 (rLoc oa esLoc none) (rSide false oa esM none tblM) (rSide true oa esM none tblL) := by
  have hrt := _root_.CryptoVerification.LibsignalSession.signalRoundTripShort_proto
  have hℓB : ℓ + 16 < rustLenBound := by unfold rustLenBound; omega
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _ _ _ _ _ _; refine lePhase_of_lhs_zero ?_; unfold runLocCont mainParOut; simp
  | query_bind qy k ih =>
    intro phase1 rem actEp esLoc esM tblM tblL hoa hSend hinv
    rw [OracleComp.isQueryBoundP_query_bind_iff] at hoa; rcases hoa with ⟨hq0, hmx⟩
    obtain ⟨hBad, hSendMx⟩ := badSendMsg_query_bind_step (fun m : Pl ℓ => atomicShortPubB m.1) qy k hSend
    rcases qy with n | t_sm
    · simp only [isGameQuery, ↓reduceIte] at hmx
      have hL : rLoc (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inl n)) >>= k) esLoc none =
          ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= fun u => rLoc (k u) esLoc none) := by
        rw [runLocCont_step]; dsimp only [implLocalMainSlot, implLocalSlot, QueryImpl.add_apply_inl, keySlotFixedImpl]
        simp only [stateT_lift_run, query_eq_liftM, simulateQ_bind, simulateQ_query, simulateQ_pure,
          OracleQuery.input_query, OracleQuery.cont_query, bind_assoc, pure_bind]; rfl
      have hS : ∀ la tbl, rSide la (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inl n)) >>= k) esM none tbl =
          ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= fun u => rSide la (k u) esM none tbl) := by
        intro la tbl; rw [runSideCont_step]
        have hh : (simulateQ (pubIN la) ((implFSMultiBucketAuth (hkMN la) 1 qep (fsN).maxSkip true tL (.inl n)).run (esM, none))).run (fun _ => false, tbl) =
            ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= fun u => pure ((u, (esM, none)), (fun _ => false, tbl))) := by
          dsimp only [implFSMultiBucketAuth, QueryImpl.add_apply_inl]
          rw [stateT_lift_run, query_eq_liftM, simulateQ_query_bind]
          dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, monadLift_self]
          simp only [simulateQ_pure, StateT.run_bind, StateT.run_pure, pubFsMultiImpl_inl_run, bind_assoc, pure_bind]
        erw [hh]; simp only [bind_assoc, pure_bind, map_bind]; rfl
      rw [hL, hS false tblM, hS true tblL]
      exact lePhase_bind _ fun u _ => ih u phase1 rem actEp esLoc esM tblM tblL (hmx u) (hSendMx u) hinv
    · simp only [isGameQuery, ↓reduceIte] at hq0 hmx
      have hqp : 0 < rem := hq0.resolve_left (by decide)
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hIH : ∀ u p' actEp' esLoc' esM' tblM' tblL', CInv p' rem' actEp' esLoc' esM' tblM' tblL' →
          LePhase p' (rLoc (k u) esLoc' none) (rSide false (k u) esM' none tblM') (rSide true (k u) esM' none tblL') :=
        fun u p' actEp' esLoc' esM' tblM' tblL' hinv' => ih u p' rem' actEp' esLoc' esM' tblM' tblL' (by simpa using hmx u) (hSendMx u) hinv'
      have hwinM : esM.g.win = false := (eraseSt_win hinv.herase).trans hinv.hwin_loc
      rcases t_sm with (((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
      · exact step_transmit_lePhase hrt hℓB P pm r
          (atomicShortPubB_imp_shortB (by simpa [CryptoGames.LibsignalSM.Proofs.SessionShort.badSendMsg] using hBad)) k hinv hIH
      · rw [rLoc_step_pure (i := .inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) (esLoc' := esLoc) (we' := none) (out := none)
              (by simp [implLocalMainSlot, implLocalSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]),
            rSide_step_pure (i := .inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) (esS' := esM) (we' := none) (tbl' := tblM) (out := none)
              (by simp [implFSMultiBucketAuth, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]),
            rSide_step_pure (i := .inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) (esS' := esM) (we' := none) (tbl' := tblL) (out := none)
              (by simp [implFSMultiBucketAuth, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl])]
        exact hIH none phase1 actEp esLoc esM tblM tblL (hinv.mono_rem (Nat.le_succ rem'))
      · rcases deliverE_coupled (Dh := Dh) (encPt := encPt) hD hℓ hinv P c with
          ⟨out, actEp', esLoc', esM', tblM', tblL', hdLoc, hdM, hdL, hpost⟩
        have hDelS : ∀ la {tbl tbl'}, (simulateQ (pubIN la)
            ((deliverE (hkMN la) (fsN).maxSkip (bucketAuthCfg 1 tL) (P, c)).run esM)).run
            (fun _ => false, tbl) = pure ((out, esM'), (fun _ => false, tbl')) →
            rSide la (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inl (.inr (P, c)))))) >>= k)
              esM none tbl = rSide la (k out) esM' none tbl' := fun _ {_ _} hdS =>
          rSide_step_pure (by
            dsimp only [implFSMultiBucketAuth, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
            simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, simulateQ_bind, bind_assoc]
            rw [hdS]; simp only [pure_bind, StateT.run_set, StateT.run_pure, simulateQ_pure])
        rw [rLoc_step_pure (i := .inr (.inl (.inl (.inr (P, c))))) (esLoc' := esLoc') (we' := none) (out := out) (by
              dsimp only [implLocalMainSlot, implLocalSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
              simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, hdLoc, StateT.run_set, StateT.run_pure]),
            hDelS false hdM]
        rcases hpost with ⟨hhalt, hab, her⟩ | hinv'
        · exact lePhase_of_leOne (halted_exit_leOne (k out) esLoc' esM' none tblM' hhalt hab her)
        · cases phase1 with
          | false => exact hIH out false actEp' esLoc' esM' tblM' tblL' hinv'
          | true => rw [hDelS true (hdL rfl)]; exact hIH out true actEp' esLoc' esM' tblM' tblL' hinv'
      · have hInjSide : ∀ la {esS' tbl tbl' out},
            (simulateQ (pubIN la) ((injectE (hkMN la) 3 qep (bucketAuthCfg 1 tL) (P, c)).run esM)).run
              (fun _ => false, tbl) = pure ((out, esS'), (fun _ => false, tbl')) →
            rSide la (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inr (P, c))))) >>= k) esM none tbl =
              rSide la (k out) esS' (if esS'.g.win then some c.1.1 else none) tbl' := fun la {_ _ _ _} hiS =>
          rSide_step_pure (by
            dsimp only [implFSMultiBucketAuth, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
            simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, simulateQ_bind, bind_assoc]
            rw [hiS]; simp only [pure_bind, hwinM, Bool.not_false, Bool.true_and, Bool.true_or,
              Bool.and_true, StateT.run_set, StateT.run_pure, simulateQ_pure])
        rcases injectE_coupled (Dh := Dh) (encPt := encPt) hD hℓ hinv P c with
          ⟨rfl, hL', tblL', hiL, hlf⟩ | ⟨out, actEp', esLoc', esM', tblM', tblL', hiLoc, hiM, hwin_eq, hpost⟩
        · rw [hInjSide true hiL]; simp only [hwinM, Bool.false_eq_true, ↓reduceIte]
          exact lfWin_exit_leAdd (k none) { esM with h := hL', abort := true } none tblL' rfl hlf
        · rw [rLoc_step_pure (i := .inr (.inl (.inr (P, c)))) (esLoc' := esLoc')
                (we' := if esLoc'.g.win then some c.1.1 else none) (out := out) (by
                dsimp only [implLocalMainSlot, implLocalSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
                simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, hiLoc,
                  hinv.hwin_loc, Bool.not_false, Bool.true_and, StateT.run_set, StateT.run_pure]),
              hInjSide false hiM, hwin_eq]
          rcases hpost with ⟨hhalt, hab, her⟩ | ⟨hwin_f, hiL, hinv'⟩
          · exact lePhase_of_leOne (halted_exit_leOne (k out) esLoc' esM' _ tblM' hhalt hab her)
          · cases phase1 with
            | false =>
              simp only [hwin_f, Bool.false_eq_true, ↓reduceIte]
              exact hIH out false actEp' esLoc' esM' tblM' tblL' hinv'
            | true =>
              rw [hInjSide true (hiL rfl), hwin_eq]; simp only [hwin_f, Bool.false_eq_true, ↓reduceIte]
              exact hIH out true actEp' esLoc' esM' tblM' tblL' hinv'
      · by_cases hcorr : esLoc.g.corrAllowed P = true
        · exact step_corrupt_lePhase P k hinv hcorr (fun u p' esLoc' esM' tblM' tblL' h' => hIH u p' actEp esLoc' esM' tblM' tblL' h')
        · simp only [Bool.not_eq_true] at hcorr
          have hcorrM := (eraseSt_corrAllowed hinv.herase P).trans hcorr
          rw [rLoc_step_pure (i := .inr (.inr P)) (esLoc' := esLoc) (we' := none) (out := none)
                (by dsimp only [implLocalMainSlot, implLocalSlot, QueryImpl.add_apply_inr]; simp [hinv.habort_loc, hinv.hwin_loc, hcorr]),
              rSide_step_pure (i := .inr (.inr P)) (esS' := esM) (we' := none) (tbl' := tblM) (out := none)
                (by dsimp only [implFSMultiBucketAuth, QueryImpl.add_apply_inr]; simp [hinv.habort_M, hwinM, hcorrM]),
              rSide_step_pure (i := .inr (.inr P)) (esS' := esM) (we' := none) (tbl' := tblL) (out := none)
                (by dsimp only [implFSMultiBucketAuth, QueryImpl.add_apply_inr]; simp [hinv.habort_M, hwinM, hcorrM])]
          exact hIH none phase1 actEp esLoc esM tblM tblL (hinv.mono_rem (Nat.le_succ rem'))

private theorem mkParties_coupledInv_of_rootPost
    (γA γB : CryptoGames.CKA.DDH.State (BitVec 256) Pt) (σ0 kLoc kM : BitVec 256)
    (optIdx : Option ℕ) (stLoc' : LocHSt Pt) (stM' : MultiHSt Pt)
    (hroot : RootP 0 {} stLoc' {} stM' kLoc kM optIdx) :
    let pLoc := mkParties (T := Pt) γA γB σ0 ((fsN).initSender kLoc) ((fsN).initReceiver kLoc)
    let ssv0 : RSnd ⊕ ℕ := match optIdx with | none => .inl ((fsN).initSender kM) | some sIdx => .inr sIdx
    let rsv0 : RRcv ⊕ ℕ := match optIdx with | none => .inl ((fsN).initReceiver kM) | some sIdx => .inr sIdx
    let pM := mkParties (T := Pt) γA γB σ0 ssv0 rsv0
    let gLoc : LocCtx Pt ℓ := { st := fun P => match P with | .A => pLoc.1 | .B => pLoc.2, b := false }
    let gM : SideCtx Pt ℓ := { st := fun P => match P with | .A => pM.1 | .B => pM.2, b := false }
    let tbl0 : ℕ → SessHSt Pt ℓ := fun i => hInit (bs i) (.seed (ks i))
    ∃ actEp0, CInv true q actEp0 { g := gLoc, h := stLoc', abort := false }
      { g := gM, h := stM', abort := false } tbl0 tbl0 := by
  intro pLoc ssv0 rsv0 pM gLoc gM tbl0
  rcases hroot with ⟨hcL, hcM, hbM, hlf, hf_other, hcases⟩
  let actEp0 : ActMap := fun t => match optIdx with
    | none => none
    | some _ => if t = 0 then some ((fsN).initSender kLoc, (fsN).initReceiver kLoc) else none
  refine ⟨actEp0, {
    habort_loc := rfl, habort_M := rfl, hwin_loc := rfl, herase := rfl
    hep_le := fun Q => by cases Q <;> simp [gLoc]
    hep_sends := fun Q h => by exfalso; cases Q <;> simp [gLoc] at h
    hphase1 := fun _ => ⟨rfl, hlf⟩, hphase2 := fun h => Bool.noConfusion h
    hparty := fun P => by cases P <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    htcur_le := fun P => by cases P <;> simp [gLoc, pLoc, mkParties]
    hvR_gt := fun P t ht => by cases P <;> (simp [gLoc, gM, pLoc, pM, mkParties] at ht ⊢; try omega)
    hvS := fun P => by
      cases P
      · simp [gLoc, gM, pLoc, pM, mkParties, Party.sendsIn]
      · dsimp only [gLoc, gM, pLoc, pM, mkParties]
        refine ⟨0, le_rfl, by simp [Party.sendsIn], fun _ => rfl, ?_⟩
        rcases hcases with ⟨rfl, rfl, _⟩ | ⟨rfl, _, _, _, rfl, _⟩ <;> simp [actEp0, ssv0]
    hvR := fun P t => by
      cases P
      · by_cases ht0 : t = 0
        · subst ht0; dsimp only [gLoc, gM, pLoc, pM, mkParties]
          simp only [↓reduceIte, Party.sendsIn, le_rfl, true_and]
          rcases hcases with ⟨rfl, rfl, _⟩ | ⟨rfl, _, _, _, rfl, _⟩ <;> simp [actEp0, rsv0]
        · simp [gLoc, gM, pLoc, pM, mkParties, ht0]
      · simp [gLoc, gM, pLoc, pM, mkParties]
    hcache := fun _ => Or.inl ⟨by simp [hcL], by simp [hcM]⟩
    hfuture := fun t ht => by
      have hne : t ≠ 0 := by rcases hp : Party.senderOf t with _ | _ <;>
        simp [gLoc, pLoc, mkParties, hp] at ht <;> omega
      rcases hf_other t hne with ⟨h1, h2, h3⟩
      exact ⟨by cases optIdx <;> simp [actEp0, hne], by simp [hcL], by simp [hcM], h1, h2, h3⟩
    hact := fun t0 ssLoc rsLoc ha => by
      rcases hcases with ⟨rfl, _, _⟩ | ⟨rfl, hhe, hle, hvg, rfl, _⟩
      · simp [actEp0] at ha
      · by_cases ht0 : t0 = 0
        · subst ht0; simp only [actEp0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ha
          rcases ha with ⟨rfl, rfl⟩
          exact ⟨hhe, hle, hvg, by simp [gLoc, pLoc, mkParties],
            by simpa [hbM, tbl0] using
              activeSessInv_init C ℓ encT idOf true (ks (sIdxMain q tL 0)) (bs (sIdxMain q tL 0)),
            fun _ => by simp [gLoc, hbM], by simp [gLoc, hbM]⟩
        · simp [actEp0, ht0] at ha
    hunalloc := fun sIdx _ hun => by
      rcases hcases with ⟨rfl, _, hus⟩ | ⟨rfl, hhe, _, _, _, hus⟩
      · exact ⟨by simp [hus], by simp [hbM], rfl, fun _ => rfl⟩
      · have hne := sIdx_ne_of_hun hhe (by simp [actEp0]) hun
        exact ⟨by simp [hus, hne], by simp [hbM], rfl, fun _ => rfl⟩
    htrans := fun _ hr => by simp [gLoc] at hr }⟩

/-! ## 5. Main Bridge Theorem (`localAuthBucketMainPar_le_multiSessRealWinProb`) -/

private theorem localAuthBucketMainSlot_eq_init (lam : Pt) (A : Fig8Adv Pt ℓ) :
    simulateQ (keySlotFixedImpl ks) (localAuthBucketMainSlot (dhScheme Dh) (rootPRNG C.F encPt) fsN lam
      1 q qep (mSessMain q qep tL) tL par A) =
    (do let kr ← ($ᵗ (BitVec 256) : ProbComp (BitVec 256))
        let kc ← ($ᵗ (BitVec 256) : ProbComp (BitVec 256))
        let p ← simulateQ (keySlotFixedImpl ks) ((rootLocalMainSlot (rootPRNG C.F encPt) 1 q qep
          (mSessMain q qep tL) tL par 0 false lam ((rootPRNG C.F encPt).init kr)).run {})
        let pLoc := mkParties (T := Pt) ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc) p.1.1
          ((fsN).initSender p.1.2) ((fsN).initReceiver p.1.2)
        let g : LocCtx Pt ℓ := { st := fun P => match P with | .A => pLoc.1 | .B => pLoc.2, b := false }
        rLoc A { g, h := p.2 } none) := by
  unfold localAuthBucketMainSlot localAuthBucketSlot initLocalSlot runLocCont mainParOut
  simp only [StateT.run_bind, StateT.run_pure, stateT_lift_run, bind_assoc, pure_bind]
  rw [simulateQ_bind, sim_sampleT_fixed (α := BitVec 256) ks]; refine bind_congr fun _ => ?_
  rw [simulateQ_bind, sim_sampleT_fixed (α := BitVec 256) ks]; refine bind_congr fun _ => ?_
  rw [simulateQ_bind]; rfl

private theorem redFSAuthMultiBucket_eq_init (lam : Pt) (la : Bool) (tbl0 : ℕ → SessHSt Pt ℓ)
    (A : Fig8Adv Pt ℓ) :
    Prod.fst <$> (simulateQ (pubIN la) (redFSAuthMultiBucket (q + 1) (dhScheme Dh)
      (rootPRNG C.F encPt) fsN lam 1 qep true la tL par A)).run (fun _ => false, tbl0) =
    (do let kr ← ($ᵗ (BitVec 256) : ProbComp (BitVec 256))
        let kc ← ($ᵗ (BitVec 256) : ProbComp (BitVec 256))
        let p ← (simulateQ (pubIN la) ((rootFSMultiBucketAuth (rootPRNG C.F encPt) 1 qep tL par 0
          false lam ((rootPRNG C.F encPt).init kr)).run {})).run (fun _ => false, tbl0)
        let (optIdx, s2) := regSessOptMultiBucket (q + 1) true tL 0 p.1.1.2.2 p.1.2
        let ssv0 : RSnd ⊕ ℕ := match optIdx with | none => .inl ((fsN).initSender p.1.1.2.1) | some sIdx => .inr sIdx
        let rsv0 : RRcv ⊕ ℕ := match optIdx with | none => .inl ((fsN).initReceiver p.1.1.2.1) | some sIdx => .inr sIdx
        let pM := mkParties (T := Pt) ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc) p.1.1.1 ssv0 rsv0
        let g0 : SideCtx Pt ℓ := { st := fun P => match P with | .A => pM.1 | .B => pM.2, b := false }
        rSideSt la A { g := g0, h := s2, abort := false } none p.2) := by
  unfold redFSAuthMultiBucket initFSMultiBucketAuth runSideContSt mainParOut
  simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, stateT_lift_run,
    ↓reduceIte, bind_assoc, pure_bind]
  rw [simulateQ_bind, StateT.run_bind, sim_sampleT_pubFs_run (α := BitVec 256)]
  simp only [bind_assoc, pure_bind, map_bind]; refine bind_congr fun _ => ?_
  rw [simulateQ_bind, StateT.run_bind, sim_sampleT_pubFs_run (α := BitVec 256)]
  simp only [bind_assoc, pure_bind, map_bind]; refine bind_congr fun _ => ?_
  rw [simulateQ_bind, StateT.run_bind, map_bind]; refine bind_congr fun _ => ?_
  congr 1; congr 1; congr 1; refine bind_congr fun ⟨_, _, we⟩ => by cases la <;> cases we <;> rfl

private theorem mainSlot_leAdd_pubFs (hD : ∀ k x, C.D k (C.E k x) = x) (lam : Pt) (hℓ : ℓ < 10 ^ 6)
    (A : Fig8Adv Pt ℓ) (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hsh : CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed.SendMsgsOk
      (fun m : Pl ℓ => atomicShortPubB m.1) A) :
    let side := fun la => Prod.fst <$> (simulateQ (pubIN la) (redFSAuthMultiBucket (q + 1)
      (dhScheme Dh) (rootPRNG C.F encPt) fsN lam 1 qep true la tL par A)).run
      (fun _ => false, fun i => hInit (bs i) (.seed (ks i)))
    LeAdd (simulateQ (keySlotFixedImpl ks) (localAuthBucketMainSlot (dhScheme Dh) (rootPRNG C.F encPt)
      fsN lam 1 q qep (mSessMain q qep tL) tL par A)) (side false) (side true) := by
  intro side
  let tbl0 : ℕ → SessHSt Pt ℓ := fun i => hInit (bs i) (.seed (ks i))
  have hA_q : A.IsQueryBoundP (isGameQuery (G := CryptoGames.SM.spec (Fig8St Pt) (Pl ℓ)
      (BitVec 256) (Fig8C Pt))) q :=
    hq.of_imp fun x hx => by rcases x with _ | _ <;> simp_all [isGameQuery]
  have hSendOk : A.IsQueryBoundP (fun t => CryptoGames.LibsignalSM.Proofs.SessionShort.badSendMsg
      (St := Fig8St Pt) (Coins := BitVec 256) (C := Fig8C Pt)
      (fun m : Pl ℓ => atomicShortPubB m.1) t = true) 0 :=
    hsh.of_imp fun t ht => by rcases t with _ | ((((_ | _) | _) | _) | _) <;> exact ht
  dsimp only [side]
  rw [localAuthBucketMainSlot_eq_init lam A, redFSAuthMultiBucket_eq_init lam false tbl0 A,
      redFSAuthMultiBucket_eq_init lam true tbl0 A]
  refine leAdd_bind _ fun kr _ => leAdd_bind _ fun kc _ => ?_
  let mkS (la : Bool) (σ' kM : BitVec 256) (optIdx : Option ℕ) (s2 : MultiHSt Pt) (stP : PubSt Pt ℓ) :=
    let ssv0 : RSnd ⊕ ℕ := match optIdx with | none => .inl ((fsN).initSender kM) | some sIdx => .inr sIdx
    let rsv0 : RRcv ⊕ ℕ := match optIdx with | none => .inl ((fsN).initReceiver kM) | some sIdx => .inr sIdx
    let pM := mkParties (T := Pt) ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc) σ' ssv0 rsv0
    let g0 : SideCtx Pt ℓ := { st := fun P => match P with | .A => pM.1 | .B => pM.2, b := false }
    rSideSt la A { g := g0, h := s2, abort := false } none stP
  refine root_coupled_leAdd 0 lam ((rootPRNG C.F encPt).init kr) {} {} tbl0 tbl0
    (fun σ' kLoc stLoc' =>
      let pLoc := mkParties (T := Pt) ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc) σ'
        ((fsN).initSender kLoc) ((fsN).initReceiver kLoc)
      let g : LocCtx Pt ℓ := { st := fun P => match P with | .A => pLoc.1 | .B => pLoc.2, b := false }
      rLoc A { g, h := stLoc' } none)
    (mkS false) (mkS true) rfl rfl rfl (fun _ _ => rfl) ?_
  intro σ' kLoc kM optIdx stLoc' stM' stPM' stPL' hPM hPL hroot; subst hPM hPL
  rcases mkParties_coupledInv_of_rootPost (C := C) (ℓ := ℓ) (encT := encT) (idOf := idOf) (bs := bs)
    ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc)
    σ' kLoc kM optIdx stLoc' stM' hroot with ⟨actEp0, hinv0⟩
  exact coupling_lePhase hD hℓ A true q actEp0 _ _ tbl0 tbl0 hA_q hSendOk (by cases optIdx <;> exact hinv0)

end HopSplit

public theorem localAuthBucketMainPar_le_multiSessRealWinProb
    (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes)
    (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (idOf : Party → IdentityKey) (lam : Pt)
    (hℓ : ℓ < 10 ^ 6) (q B0 qep : ℕ) (hB0 : B0 = (q + 1) * (maxForwardJumps + 1))
    (tL : Option ℕ) (par : Bool)
    (A : OracleComp (unifSpec + CryptoGames.SM.spec (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) Bool)
    (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hsh : CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed.SendMsgsOk
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) :
    let AdvBr := fun la =>
      multiSessPubToAD protoSignalCodec
        ((redFSAuthMultiBucketShallow ℓ Pt C Dh encPt encT idOf lam (q + 1) B0 qep
            true la tL par).eval (fun _ => A) ())
    𝒟[localAuthBucketMainPar (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 qep tL par A] {true} ≤
      multiSessRealWinProb C ℓ encT idOf AdvBr false +
        multiSessRealWinProb C ℓ encT idOf AdvBr true := by
  have _ := hDh; have _ := hinj; have _ := hdum
  rw [localAuthBucketMainPar_eq_eager_ks (dhScheme Dh) (rootPRNG C.F encPt)
    (locFS C ℓ encT idOf) 1 q qep (mSessMain q qep tL) tL par lam (0 : BitVec 256) A]
  exact (leAdd_bind (sampleVec ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) 0 (mSessMain q qep tL))
    fun ks _ => leAdd_bind_dummy_loc (sampleVec ($ᵗ Bool : ProbComp Bool) false (mSessMain q qep tL))
      fun bs _ => mainSlot_leAdd_pubFs (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (idOf := idOf) (q := q) (qep := qep) (tL := tL) (par := par) (ks := ks) (bs := bs)
        hD lam hℓ A hq hsh).trans (add_le_add
    (eager_pubFsMultiImpl_le_multiSessRealWinProb ℓ Pt C Dh encPt encT idOf lam q B0 qep hB0
      true false tL par A hq hsh)
    (eager_pubFsMultiImpl_le_multiSessRealWinProb ℓ Pt C Dh encPt encT idOf lam q B0 qep hB0
      true true tL par A hq hsh))

end Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHop
