/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeBase -- proof-setup: allow-public-import
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopSlot
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedAux
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedShallow
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedInr
import Computational.Proofs.SessionCostedFig8.BucketFSAuthShallowBase
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11
import Computational.Proofs.SignalWireRoundTrip

/-!
# Forged-Header Multi-Session Bucket Bridge

Proves `localAuthBucketForgedHdrPar_le_multiSessRealWinProb` by coupling the eager
slot-based local forged-header game against the real (`la = false`) and lookahead
(`la = true`) multi-session bucket reductions via `ForgedPhase1Inv`.-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedHop

open scoped ENNReal
open OracleSpec OracleComp
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.FSAEAD.Thm5 (hp hInit)
open _root_.CryptoGames.SM (GameState Pos Record RecvResult
  healedBy lastLeakGuessAdmissible)
open _root_.CryptoGames.SM.Engine (Hooks HM EState Ctx VP vSend vSendStep1 vSend_eq_bind vRecv
  deliverE injectE commitE abortE liftH)
open _root_.CryptoGames.SM.Construction (Header PartyState realParty mkParties healEpoch
  sampleT FSMultiSpec FSMultiBook)
open _root_.CryptoGames.SM.Construction.AuthL11 (eraseSt eraseSt_epoch eraseSt_idx eraseSt_win
  eraseSt_chall eraseSt_safeCh eraseSt_safeInj eraseSt_inTransit eraseSt_trivial
  eraseSt_corrAllowed eraseSt_afterCorr eraseSt_record eraseSt_accept)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart dummyKey lAeadR
  lChainPRG lIdeal lFS)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps
  rustLenBound)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (multiSessSpec)
open _root_.CryptoVerification.E2E.Signed.SessionFS (fsImpl)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (signalRoundTripShort_proto)
open Computational.Proofs.E2E.SessionAuthBridge (multiSessPubToAD)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB atomicShortPubB_imp_shortB)
open Computational.Proofs.SessionCostedFig8.TopAssembly (multiSessRealWinProb)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (postLeak bucketAuthCfg
  isHonestHdrLocalBucket hooksLocalBucketAuthForgedHdr)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth (
  localAuthBucketForgedHdrPar)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthShallowBase (FSMultiBucketAuthState
  lookupMultiBucketF regSessOptMultiBucket validGuessBucketParAuth rootFSMultiBucketAuth
  hooksFSMultiBucketAuth initFSMultiBucketAuth implFSMultiBucketAuth redFSAuthMultiBucket)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeBase (redFSAuthMultiBucketShallow)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow (mSessMain
  healedBy_of_not_postLeak LeAdd leAdd_of_lhs_zero leAdd_of_la_one leAdd_bind leAdd_bind_dummy_loc
  sampleVec keySlotSpec pubFsMultiImpl pubFsMultiImpl_inl_run)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt (mainParOut
  lfWin_aborted_eq_one SessHSt ActiveSessInv activeSessInv_transmit)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopSlot (LocalForgedSlotState
  ForgedSlotHM sampleOrSlot lookupLocalSlotF lookupLocalForgedSlotF rootLocalSlot
  rootLocalForgedSlot hooksLocalSlot hooksLocalForgedSlot initLocalSlot initLocalForgedSlot
  implLocalSlot implLocalForgedSlot localAuthBucketSlot localAuthBucketForgedSlot
  keySlotFixedImpl forgedSlot_fixed_eq_localGen_of_halted_or_postLeak
  localAuthBucketForgedHdrPar_eq_eager_ks)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedAux (sIdxForged
  sIdxForged_inj compUnhealed_epMgmt compUnhealed_record compUnhealed_accept
  compUnhealed_afterCorr LocEpochInv vSend_support_id_tcur locEpochInv_send locEpochInv_accept
  locDeadForged_of_postLeak evalDist_locForged_eq_zero_of_dead)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedShallow (isTargetEp
  isTargetEp_zero isTargetEp_imp sendsIn_succ_false_imp sendsIn_exclusive sendsIn_false_unique
  eraseSt_postLeak epMgmt_align epMgmt_leaks_tL run_sampleT_fixedF run_sampleT_inl_gen
  sampleOrSlot_false_run VSAlign VRAlign VPAlign Fig8Γ Fig8Sig Fig8K Fig8SS Fig8RS Fig8E
  SlotES MultiES HookTableInv hookTableInv_empty hookTableInv_mono_rem ForgedPhase1Inv
  isHonestHdr_eq_of_inv forgedPhase1Inv_mono_rem runLocForged runSideForged
  forgedPhase1_exit_halted forgedPhase1_exit_lfWin forgedPhase1_exit_postLeak
  lookup_off_step hmTargetM lookup_target_step mkParties_forgedPhase1Inv)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedInr (
  run_lift_transmit fsRecv_inr_slot eager_pubFsMultiImpl_le_multiSessRealWinProb
  vSendTail vSend_eq_bind_tail run_liftH_eq accept_st_update_self eraseSt_win_true
  deliverE_run_vRecv injectE_run_vRecv)

/-! ### 1. Compact Type Aliases & Generic Helpers -/

private abbrev Pl (ℓ : ℕ) := LibsignalMsgPublicPart × Plain ℓ
private abbrev LocVP (Pt : Type) := VP (Fig8Γ Pt) Pt Fig8Sig Fig8SS Fig8RS
private abbrev SideVP (Pt : Type) := VP (Fig8Γ Pt) Pt Fig8Sig (Fig8SS ⊕ ℕ) (Fig8RS ⊕ ℕ)
private abbrev LocCtx (Pt : Type) (ℓ : ℕ) := Ctx (Fig8Γ Pt) Pt Fig8Sig Fig8SS Fig8RS (Pl ℓ) Fig8E
private abbrev SideCtx (Pt : Type) (ℓ : ℕ) :=
  Ctx (Fig8Γ Pt) Pt Fig8Sig (Fig8SS ⊕ ℕ) (Fig8RS ⊕ ℕ) (Pl ℓ) Fig8E
private abbrev LocHSt (Pt : Type) := LocalForgedSlotState Pt Fig8Sig Fig8K Pt
private abbrev MultiHSt (Pt : Type) := FSMultiBucketAuthState Pt Fig8Sig Fig8K Pt Fig8E
private abbrev PubSt (Pt : Type) (ℓ : ℕ) := (ℕ → Bool) × (ℕ → SessHSt Pt ℓ)
private abbrev Fig8Dom (Pt : Type) (ℓ : ℕ) :=
  unifSpec + _root_.CryptoGames.SM.spec (Fig8St Pt) (Pl ℓ) (BitVec 256) (Fig8C Pt)
private abbrev Fig8Adv (Pt : Type) (ℓ : ℕ) := OracleComp (Fig8Dom Pt ℓ) Bool

private def vRecvTail {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {Γ T Sig SS RS M E CCoins γV σV ssV rsV HS : Type}
    (hk : Hooks TSpec HS Γ T Sig SS RS M E CCoins γV σV ssV rsV)
    (ctx : Ctx γV T σV ssV rsV M E) (P : Party) (c : Header T × E)
    (rec : Option (Record M (Header T × E))) (s₁ : VP γV T σV ssV rsV) :
    HM TSpec HS (Option (Option (VP γV T σV ssV rsV × ℕ × ℕ × M))) :=
  match s₁.vR c.1.1 with
  | none => pure (some none)
  | some v => do
    match ← hk.fsRecv ctx P c.1.1 v c.1 c.2 rec with
    | none => pure none | some none => pure (some none)
    | some (some (v', i, m)) =>
      pure (some (some ({ s₁ with vR := Function.update s₁.vR c.1.1 (some v') }, c.1.1, i, m)))

private def startRecvTail {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {Γ T Sig SS RS M E CCoins γV σV ssV rsV HS : Type}
    (hk : Hooks TSpec HS Γ T Sig SS RS M E CCoins γV σV ssV rsV)
    (ctx : Ctx γV T σV ssV rsV M E) (P : Party) (c : Header T × E)
    (rec : Option (Record M (Header T × E))) (s : VP γV T σV ssV rsV)
    (x : Option (Option (γV × σV × rsV))) :
    HM TSpec HS (Option (Option (VP γV T σV ssV rsV × ℕ × ℕ × M))) :=
  match x with
  | none => pure none | some none => pure (some none)
  | some (some (γ', σ', rs)) =>
    vRecvTail hk ctx P c rec { s with tcur := c.1.1, γ := γ', root := σ', vR := Function.update s.vR c.1.1 (some rs) }

private theorem vRecv_eq_tail {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {Γ T Sig SS RS M E CCoins γV σV ssV rsV HS : Type}
    (hk : Hooks TSpec HS Γ T Sig SS RS M E CCoins γV σV ssV rsV)
    (ctx : Ctx γV T σV ssV rsV M E) (P : Party) (s : VP γV T σV ssV rsV)
    (c : Header T × E) (rec : Option (Record M (Header T × E))) (hid : s.id = P) :
    vRecv hk ctx P s c rec =
      if P.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1) then pure (some none)
      else if c.1.1 = s.tcur + 1 then
        match c.1.2 with
        | none => pure (some none)
        | some Tn => hk.startRecv ctx P c.1.1 s.γ s.root Tn >>= startRecvTail hk ctx P c rec s
      else vRecvTail hk ctx P c rec s := by
  subst hid; unfold vRecv vRecvTail startRecvTail; dsimp only
  split_ifs with hg hn
  · rfl
  · cases c.1.2 with
    | none => rfl
    | some Tn =>
      refine bind_congr fun x => by rcases x with _ | (_ | ⟨γ', σ', rs⟩) <;> rfl
  · simp only [pure_bind]
    cases s.vR c.1.1 with
    | none => rfl
    | some v => refine bind_congr fun y => by rcases y with _ | (_ | ⟨_, _, _⟩) <;> rfl

/-! ### 2. Phase-1 Coupling (Recv, Send, Corrupt, Deliver, Inject, Sim) -/

section ForgedCoupling

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
  {ℓ q qep : ℕ} {tL : Option ℕ} {par : Bool} {ks : ℕ → BitVec 256}
  {rem' : ℕ} {ssMap : ℕ → Fig8SS} {rsMap : ℕ → Fig8RS}
  {esLoc : SlotES Pt ℓ} {esM : MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}

local notation "fsF" => lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
local notation "hkLocF" =>
  hooksLocalForgedSlot (dhScheme Dh) (rootPRNG C.F encPt) (fsF)
    (sIdxForged q tL) 1 qep (mSessMain q qep tL) tL par
local notation "hkMF" => fun la =>
  hooksFSMultiBucketAuth (q + 1) (dhScheme Dh) (rootPRNG C.F encPt) (fsF) 1 qep false tL par la
local notation "pubIF" => fun la =>
  pubFsMultiImpl (fsImpl (lIdeal C protoSignalCodec ℓ encT)
    (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la))
local notation "iLocF" => implLocalForgedSlot (hkLocF) 1 qep maxForwardJumps tL
local notation "iMF" => fun la => implFSMultiBucketAuth (hkMF la) 1 qep maxForwardJumps false tL
local notation "rLocF" => runLocForged C Dh encPt encT idOf ℓ q qep tL par ks
local notation "rSideF" => runSideForged C Dh encPt encT idOf ℓ q qep tL par
local notation "PInv" => ForgedPhase1Inv ℓ Pt C encT idOf q qep

private def sideCont (la : Bool) (oa : Fig8Adv Pt ℓ) (es : MultiES Pt ℓ) (we : Option ℕ)
    (pSt : PubSt Pt ℓ) : ProbComp Bool :=
  Prod.fst <$> (simulateQ (pubIF la) do
    let (_, es', winEp) ← (simulateQ (iMF la) oa).run (es, we)
    if la then return es'.h.lfWin else return mainParOut 3 tL par es' winEp).run pSt

local notation "sCont" => sideCont (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
  (idOf := idOf) (ℓ := ℓ) (q := q) (qep := qep) (tL := tL) (par := par)

private abbrev FIH {α : Type} (rem' : ℕ) (k : α → Fig8Adv Pt ℓ) : Prop :=
  ∀ u {ssMap' rsMap' esLoc' esM' tblM' tblL'},
    PInv rem' tL par ks ssMap' rsMap' esLoc' esM' tblM' tblL' →
    LeAdd (rLocF (k u) esLoc' none) (rSideF false (k u) esM' none tblM')
      (rSideF true (k u) esM' none tblL')

local notation "FIH'" => FIH (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
  (idOf := idOf) (ℓ := ℓ) (q := q) (qep := qep) (tL := tL) (par := par) (ks := ks)

private theorem sCont_eq_rSideF {la : Bool} {oa : Fig8Adv Pt ℓ} {es : MultiES Pt ℓ}
    {we : Option ℕ} {tbl : ℕ → SessHSt Pt ℓ} :
    sCont la oa es we (fun _ => false, tbl) = rSideF la oa es we tbl := rfl

private theorem rLocF_step_bind {i : (Fig8Dom Pt ℓ).Domain}
    {k : (Fig8Dom Pt ℓ).Range i → Fig8Adv Pt ℓ} {es : SlotES Pt ℓ} {we : Option ℕ} :
    rLocF (liftM (OracleSpec.query i) >>= k) es we =
      simulateQ (keySlotFixedImpl ks) ((iLocF i).run (es, we)) >>=
        fun p => rLocF (k p.1) p.2.1 p.2.2 := by
  dsimp only [runLocForged]; rw [simulateQ_query_bind]
  dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
  rw [StateT.run_bind, bind_assoc, simulateQ_bind]; rfl

private theorem rSideF_step_bind {la : Bool} {i : (Fig8Dom Pt ℓ).Domain}
    {k : (Fig8Dom Pt ℓ).Range i → Fig8Adv Pt ℓ} {es : MultiES Pt ℓ} {we : Option ℕ}
    {tbl : ℕ → SessHSt Pt ℓ} :
    rSideF la (liftM (OracleSpec.query i) >>= k) es we tbl =
      (simulateQ (pubIF la) ((iMF la i).run (es, we))).run (fun _ => false, tbl) >>=
        fun x => sCont la (k x.1.1) x.1.2.1 x.1.2.2 x.2 := by
  dsimp only [runSideForged, sideCont]; rw [simulateQ_query_bind]
  dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
  rw [StateT.run_bind, bind_assoc, simulateQ_bind, StateT.run_bind, map_bind]; rfl

private theorem step_noop_forged {i : (Fig8Dom Pt ℓ).Domain}
    {k : (Fig8Dom Pt ℓ).Range i → Fig8Adv Pt ℓ} (u : (Fig8Dom Pt ℓ).Range i)
    (hinv : PInv (rem' + 1) tL par ks ssMap rsMap esLoc esM tblM tblL) (ih : FIH' rem' k)
    (hS : (iLocF i).run (esLoc, none) = pure (u, (esLoc, none)))
    (hM : ∀ la : Bool, (iMF la i).run (esM, none) = pure (u, (esM, none))) :
    LeAdd (rLocF (liftM (OracleSpec.query i) >>= k) esLoc none)
      (rSideF false (liftM (OracleSpec.query i) >>= k) esM none tblM)
      (rSideF true (liftM (OracleSpec.query i) >>= k) esM none tblL) := by
  rw [rLocF_step_bind, rSideF_step_bind, rSideF_step_bind, hS, hM false, hM true]
  simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  exact ih u (forgedPhase1Inv_mono_rem (Nat.le_succ rem') hinv)

private theorem exit_halted_forged (oa : Fig8Adv Pt ℓ)
    (esL' : SlotES Pt ℓ) (esM' esL2' : MultiES Pt ℓ) (weL weM : Option ℕ)
    (tblM' tblL' : ℕ → SessHSt Pt ℓ) (hhalt : (esL'.abort || esL'.g.win) = true)
    (hab : esM'.abort = esL'.abort) (hctx : eraseSt esM'.g = eraseSt esL'.g) :
    LeAdd (rLocF oa esL' weL) (rSideF false oa esM' weL tblM') (rSideF true oa esL2' weM tblL') :=
  forgedPhase1_exit_halted ℓ Pt C Dh encPt encT idOf q qep tL par ks oa
    esL' esM' esL2' weL weM tblM' tblL' hhalt hab hctx

private theorem tcur_lt_of_upd {γV T σV ssV rsV : Type}
    {st : Party → VP γV T σV ssV rsV} {P : Party} {st' : VP γV T σV ssV rsV}
    (hge : (st P).tcur ≤ st'.tcur) {t1 : ℕ} {pred : Party → Bool}
    (hall : ∀ R, pred R = true → (Function.update st P st' R).tcur < t1) :
    ∀ R, pred R = true → (st R).tcur < t1 := fun R hR => by
  have h1 := hall R hR
  by_cases hRP : R = P
  · subst hRP; simp only [Function.update_self] at h1; omega
  · simpa [Function.update_of_ne hRP] using h1

private theorem accept_forgedPhase1Inv {rsMap' : ℕ → Fig8RS} {tblM' tblL' : ℕ → SessHSt Pt ℓ}
    (hinv : PInv (rem' + 1) tL par ks ssMap rsMap esLoc esM tblM tblL)
    (P : Party) (pos : Pos) (stLoc' : LocVP Pt) (stM' : SideVP Pt)
    (hLoc' : LocHSt Pt) (hM' : MultiHSt Pt)
    (htcur_ge : (esLoc.g.st P).tcur ≤ stLoc'.tcur)
    (htcur_max : stLoc'.tcur = max (esLoc.g.st P).tcur pos.epoch)
    (hvp' : VPAlign q qep rem' tL par ssMap rsMap' P stLoc' stM')
    (hvp_other : ∀ Q, Q ≠ P → VPAlign q qep rem' tL par ssMap rsMap' Q (esLoc.g.st Q) (esM.g.st Q))
    (htbl' : HookTableInv Pt q qep rem' tL par ks hLoc' hM')
    (hrs_fresh' : ∀ t1 idx1, isTargetEp qep tL par t1 = true → idx1 < q →
      (∀ R, R.sendsIn t1 = false → ((esLoc.g.accept P stLoc' pos).st R).tcur < t1) →
      rsMap' (sIdxForged q tL t1 idx1) = (fsF).initReceiver (ks (sIdxForged q tL t1 idx1)))
    (hsess' : ∀ s, ActiveSessInv C ℓ encT idOf true (ks s) (ssMap s) (rsMap' s)
      ((hM'.book s).getD {}) (tblM' s) (tblL' s)) :
    PInv rem' tL par ks ssMap rsMap'
      { esLoc with g := esLoc.g.accept P stLoc' pos, h := hLoc' }
      { esM with g := esM.g.accept P stM' pos, h := hM' } tblM' tblL' where
  not_abort := hinv.not_abort
  not_win := by simpa [GameState.accept, GameState.delete] using hinv.not_win
  not_pl := by simpa [GameState.accept, GameState.delete, postLeak] using hinv.not_pl
  ctx_eq := eraseSt_accept hinv.ctx_eq P stM' stLoc' pos
  loc_epoch := locEpochInv_accept hinv.loc_epoch (hvp'.id_loc.trans (hinv.vp_align P).id_loc.symm) htcur_max
  comp_unhealed := compUnhealed_accept hinv.comp_unhealed
  leaks_tL := fun cur hcur => by
    simpa [GameState.accept, GameState.delete] using hinv.leaks_tL cur
      (by simpa [GameState.accept, GameState.delete] using hcur)
  vp_align := fun Q => by
    by_cases hQP : Q = P
    · subst hQP; simpa [GameState.accept, GameState.delete] using hvp'
    · simpa [GameState.accept, GameState.delete, Function.update_of_ne hQP] using hvp_other Q hQP
  htbl := htbl'
  ss_fresh := fun t1 idx1 htar1 hi1 hall =>
    hinv.ss_fresh t1 idx1 htar1 hi1 (tcur_lt_of_upd htcur_ge (pred := (·.sendsIn t1)) hall)
  rs_fresh := hrs_fresh'
  sess_inv := hsess'

local notation "rTailL" => vRecvTail (hkLocF)
local notation "rTailM" => fun la => vRecvTail (hkMF la)

private theorem startRecv_miss_loc {gLoc : LocCtx Pt ℓ} {P : Party} {t0 : ℕ}
    {γ0 : Fig8Γ Pt} {σ0 : Fig8Sig} {Tn : Pt} {hLoc : LocHSt Pt}
    (hmiss : hLoc.loc.cache t0 = none ∨ ∃ Tc σc kV, hLoc.loc.cache t0 = some (Tc, σc, kV) ∧ Tc ≠ Tn) :
    ((hkLocF).startRecv gLoc P t0 γ0 σ0 Tn).run hLoc =
      (if !(qep + 1 < t0) && lastLeakGuessAdmissible 3 tL t0 then
        if tL.isSome && decide (t0 = healEpoch tL) then pure none
        else if postLeak tL gLoc then
          let kk := (dhScheme Dh).receive γ0 Tn; let p := (rootPRNG C.F encPt).up σ0 kk.2
          pure (some (some (kk.1, p.1, (fsF).initReceiver p.2)))
        else if !(t0 < healEpoch tL) then
          let kk := (dhScheme Dh).receive γ0 Tn
          let reg := decide (1 ≤ t0) && !postLeak tL gLoc && !(decide (qep + 1 < t0)) &&
            validGuessBucketParAuth 1 tL par t0
          lookupLocalForgedSlotF (sIdxForged q tL) (mSessMain q qep tL) reg t0 kk.2 >>= fun kOut =>
            pure (some (some (kk.1, ((rootPRNG C.F encPt).up σ0 kk.2).1, (fsF).initReceiver kOut)))
        else pure (some none)
      else pure (some none)).run hLoc := by
  dsimp only [hooksLocalForgedSlot, hooksLocalSlot, lookupLocalForgedSlotF]
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  rcases hmiss with hc | ⟨Tc, σc, kV, hc, hTc⟩ <;> simp [(show 2 + 1 = 3 from rfl), *]

private theorem startRecv_miss_M (la : Bool) {gM : SideCtx Pt ℓ} {P : Party} {t0 : ℕ}
    {γ0 : Fig8Γ Pt} {σ0 : Fig8Sig} {Tn : Pt} {hM : MultiHSt Pt}
    (hmiss : hM.cache t0 = none ∨ ∃ Tc σc kV optIdx, hM.cache t0 = some (Tc, σc, kV, optIdx) ∧ Tc ≠ Tn) :
    ((hkMF la).startRecv gM P t0 γ0 σ0 Tn).run hM =
      (if !(qep + 1 < t0) && lastLeakGuessAdmissible 3 tL t0 then
        if tL.isSome && (t0 == healEpoch tL) then pure none
        else if postLeak tL gM then
          let kk := (dhScheme Dh).receive γ0 Tn; let p := (rootPRNG C.F encPt).up σ0 kk.2
          pure (some (some (kk.1, p.1, .inl ((fsF).initReceiver p.2))))
        else if validGuessBucketParAuth 1 tL par t0 then
          let kk := (dhScheme Dh).receive γ0 Tn
          hmTargetM ℓ (q + 1) tL t0 kk.2 >>= fun ⟨_, sIdx⟩ =>
            pure (some (some (kk.1, ((rootPRNG C.F encPt).up σ0 kk.2).1, .inr sIdx)))
        else if !(t0 < healEpoch tL) then
          let kk := (dhScheme Dh).receive γ0 Tn
          lookupMultiBucketF (SS := Fig8SS) (RS := Fig8RS) (M := Pl ℓ) t0 kk.2 >>= fun k' =>
            pure (some (some (kk.1, ((rootPRNG C.F encPt).up σ0 kk.2).1, .inl ((fsF).initReceiver k'))))
        else pure (some none)
      else pure (some none)).run hM := by
  dsimp only [hooksFSMultiBucketAuth, hmTargetM]
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  rcases hmiss with hc | ⟨Tc, σc, kV, optIdx, hc, hTc⟩ <;> simp [(show 2 + 1 = 3 from rfl), *]

private theorem fsRecv_tail_coupled (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (hinv : PInv (rem' + 1) tL par ks ssMap rsMap esLoc esM tblM tblL)
    (P : Party) (c : Fig8C Pt) (rec : Option (Record (Pl ℓ) (Fig8C Pt)))
    (s₁Loc : LocVP Pt) (s₁M : SideVP Pt) (hLoc1 : LocHSt Pt) (hM1 : MultiHSt Pt)
    (ht0_le : c.1.1 ≤ s₁Loc.tcur) (htcur_ge : (esLoc.g.st P).tcur ≤ s₁Loc.tcur)
    (htcur_max : s₁Loc.tcur = max (esLoc.g.st P).tcur c.1.1)
    (hvp1 : VPAlign q qep rem' tL par ssMap rsMap P s₁Loc s₁M)
    (htbl1 : HookTableInv Pt q qep rem' tL par ks hLoc1 hM1) (hbook1 : hM1.book = esM.h.book)
    (kLoc : Option (Option (LocVP Pt × ℕ × ℕ × Pl ℓ)) × LocHSt Pt → ProbComp Bool)
    (kSide : Bool → (Option (Option (SideVP Pt × ℕ × ℕ × Pl ℓ)) × MultiHSt Pt) × PubSt Pt ℓ → ProbComp Bool)
    (habort_lf : ∀ lhs rhsF hL' tblL', hL'.lfWin = true →
      LeAdd lhs rhsF (kSide true ((none, hL'), (fun _ => false, tblL'))))
    (hnone : ∀ rsMap' hLoc' hM' tblM' tblL',
      PInv rem' tL par ks ssMap rsMap' { esLoc with h := hLoc' } { esM with h := hM' } tblM' tblL' →
      LeAdd (kLoc (some none, hLoc'))
        (kSide false ((some none, hM'), (fun _ => false, tblM')))
        (kSide true ((some none, hM'), (fun _ => false, tblL'))))
    (hsome : ∀ stLoc' stM' idxOut pmOut rsMap' hLoc' hM' tblM' tblL',
      (∀ pos : Pos, pos.epoch = c.1.1 →
        PInv rem' tL par ks ssMap rsMap'
          { esLoc with g := esLoc.g.accept P stLoc' pos, h := hLoc' }
          { esM with g := esM.g.accept P stM' pos, h := hM' } tblM' tblL') →
      (isTargetEp qep tL par c.1.1 = false →
        PInv rem' tL par ks ssMap rsMap' { esLoc with h := hLoc' } { esM with h := hM' } tblM' tblL') →
      LeAdd (kLoc (some (some (stLoc', c.1.1, idxOut, pmOut)), hLoc'))
        (kSide false ((some (some (stM', c.1.1, idxOut, pmOut)), hM'), (fun _ => false, tblM')))
        (kSide true ((some (some (stM', c.1.1, idxOut, pmOut)), hM'), (fun _ => false, tblL')))) :
    LeAdd
      (simulateQ (keySlotFixedImpl ks) ((rTailL esLoc.g P c rec s₁Loc).run hLoc1) >>= kLoc)
      ((simulateQ (pubIF false) ((rTailM false esM.g P c rec s₁M).run hM1)).run (fun _ => false, tblM) >>= kSide false)
      ((simulateQ (pubIF true) ((rTailM true esM.g P c rec s₁M).run hM1)).run (fun _ => false, tblL) >>= kSide true) := by
  have hinv_unchanged : PInv rem' tL par ks ssMap rsMap { esLoc with h := hLoc1 } { esM with h := hM1 } tblM tblL :=
    { (forgedPhase1Inv_mono_rem (Nat.le_succ rem') hinv) with
      htbl := htbl1, sess_inv := fun s => by rw [hbook1]; exact hinv.sess_inv s }
  have hvR_gt_upd : ∀ rs' rsm' t, s₁Loc.tcur < t →
      Function.update s₁Loc.vR c.1.1 (some rs') t = none ∧
      Function.update s₁M.vR c.1.1 (some rsm') t = none := fun _ _ t ht => by
    have hne : t ≠ c.1.1 := by omega
    simpa [Function.update_of_ne hne] using hvp1.vR_gt t ht
  dsimp only [vRecvTail]
  rcases hvp1.vR_align c.1.1 with ⟨hvLoc, hvM⟩ | ⟨rs, hvLoc, hvM⟩ |
      ⟨idx, hidx_q, hhe_t0, htar_t0, hsendsF_t0, hvLoc, hvM⟩
  · simp only [hvLoc, hvM, StateT.run_pure, simulateQ_pure, pure_bind]
    exact hnone rsMap hLoc1 hM1 tblM tblL hinv_unchanged
  · simp only [hvLoc, hvM]; dsimp only [hooksLocalForgedSlot, hooksLocalSlot, hooksFSMultiBucketAuth]
    cases hrec : (fsF).receive rs c.1 c.2 with
    | none =>
      dsimp only [Option.map]; simp only [StateT.run_pure, simulateQ_pure, pure_bind]
      exact hnone rsMap hLoc1 hM1 tblM tblL hinv_unchanged
    | some trio =>
      rcases trio with ⟨rs', idxOut, pmOut⟩
      dsimp only [Option.map]; simp only [StateT.run_pure, simulateQ_pure, pure_bind]
      refine hsome { s₁Loc with vR := Function.update s₁Loc.vR c.1.1 (some rs') }
        { s₁M with vR := Function.update s₁M.vR c.1.1 (some (.inl rs')) }
        idxOut pmOut rsMap hLoc1 hM1 tblM tblL
        (fun pos hpos_ep => accept_forgedPhase1Inv hinv P pos
          _ _ hLoc1 hM1 htcur_ge (by rw [hpos_ep]; exact htcur_max)
          { hvp1 with
            vR_gt := hvR_gt_upd rs' (.inl rs')
            vR_align := fun t => by
              by_cases ht : t = c.1.1
              · subst ht; exact Or.inr (Or.inl ⟨rs', by simp, by simp⟩)
              · simpa [Function.update_of_ne ht] using hvp1.vR_align t }
          (fun Q _ => let hv := hinv.vp_align Q; { hv with tcur_rem := by have := hv.tcur_rem; omega })
          htbl1
          (fun t1 idx1 htar1 hi1 hall => hinv.rs_fresh t1 idx1 htar1 hi1
            (fun R hR => tcur_lt_of_upd (st' := { s₁Loc with vR := Function.update s₁Loc.vR c.1.1 (some rs') })
              htcur_ge (pred := (!·.sendsIn t1))
              (fun R' hR' => by simpa [GameState.accept, GameState.delete] using hall R' (by simpa using hR')) R (by simp [hR])))
          (fun s => by rw [hbook1]; exact hinv.sess_inv s))
        (fun _ => hinv_unchanged)
  · simp only [hvLoc, hvM]
    let sIdx := sIdxForged q tL c.1.1 idx
    rcases isTargetEp_imp htar_t0 with ⟨h1_t0, _, _, _, _, hh_t0, _, _, _, _⟩
    have hplM : postLeak tL esM.g = false := (eraseSt_postLeak hinv.ctx_eq).trans hinv.not_pl
    have hhealed := healedBy_of_not_postLeak tL esM.g c.1.1 hplM hh_t0
    have hsess1 : ∀ s, ActiveSessInv C ℓ encT idOf true (ks s) (ssMap s) (rsMap s)
        ((hM1.book s).getD {}) (tblM s) (tblL s) := fun s => by rw [hbook1]; exact hinv.sess_inv s
    have hSideB : ∀ (la : Bool) (tbl tbl' : ℕ → SessHSt Pt ℓ) (hM' : MultiHSt Pt) res
        (f : Option (Option ((Fig8RS ⊕ ℕ) × ℕ × Pl ℓ)) →
          _root_.CryptoGames.SM.Engine.HM (FSMultiSpec Fig8SS Fig8RS Pt (Pl ℓ) Fig8E) (MultiHSt Pt)
            (Option (Option (SideVP Pt × ℕ × ℕ × Pl ℓ)))),
        (simulateQ (pubIF la) (((hkMF la).fsRecv esM.g P c.1.1 (.inr sIdx) c.1 c.2 rec).run hM1)).run (fun _ => false, tbl) =
          pure ((res, hM'), (fun _ => false, tbl')) →
        (simulateQ (pubIF la) (((hkMF la).fsRecv esM.g P c.1.1 (.inr sIdx) c.1 c.2 rec >>= f).run hM1)).run (fun _ => false, tbl) =
          (simulateQ (pubIF la) ((f res).run hM')).run (fun _ => false, tbl') := fun _ _ _ _ _ _ h => by
      rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, h, pure_bind]
    rcases fsRecv_inr_slot C encT idOf Dh hD encPt hℓ q qep false true tL par ks (ssMap sIdx)
        (rsMap sIdx) esM.g P c.1.1 sIdx c.1 c.2 rec hM1 tblM tblL (hsess1 sIdx)
        (fun _ => ⟨rfl, hhealed⟩) with ⟨_, _, sL', hrunL⟩ | hstep
    · rw [hSideB true tblL _ _ none _ hrunL]
      simp only [StateT.run_pure, simulateQ_pure, pure_bind]
      exact habort_lf _ _ { hM1 with lfWin := true } (Function.update tblL sIdx sL') rfl
    · cases hrec : (fsF).receive (rsMap sIdx) c.1 c.2 with
      | none =>
        rw [hrec] at hstep; rcases hstep with ⟨tblM', tblL', hne, hrunM, hrunL, hi'⟩
        dsimp only [hooksLocalForgedSlot, hooksLocalSlot]
        rw [hrec, pure_bind, hSideB false tblM tblM' hM1 (some none) _ hrunM,
          hSideB true tblL tblL' hM1 (some none) _ (hrunL rfl)]
        simp only [StateT.run_pure, simulateQ_pure, pure_bind]
        exact hnone rsMap hLoc1 hM1 tblM' tblL'
          { (forgedPhase1Inv_mono_rem (Nat.le_succ rem') hinv) with
            htbl := htbl1
            sess_inv := fun s => by
              by_cases hs : s = sIdx
              · subst hs; exact hi'
              · rw [(hne s hs).1, (hne s hs).2 rfl]; exact hsess1 s }
      | some trio =>
        rcases trio with ⟨rsLoc', idxOut, pmOut⟩; rw [hrec] at hstep
        rcases hstep with ⟨sM', sL', _, hrunM, hrunL, hi'⟩
        let bk := (hM1.book sIdx).getD {}
        let bk' : FSMultiBook Pt Fig8E := { bk with fsTrans := bk.fsTrans.filter (·.1 != idxOut) }
        let hM' : MultiHSt Pt := { hM1 with book := Function.update hM1.book sIdx (some bk') }
        let tblM' := Function.update tblM sIdx sM'; let tblL' := Function.update tblL sIdx sL'
        dsimp only [hooksLocalForgedSlot, hooksLocalSlot]
        rw [hrec, pure_bind, hSideB false tblM tblM' hM' _ _ hrunM,
          hSideB true tblL tblL' hM' _ _ (hrunL rfl)]
        simp only [StateT.run_pure, simulateQ_pure, pure_bind]
        let rsMap' := Function.update rsMap sIdx rsLoc'
        have hsess' : ∀ s, ActiveSessInv C ℓ encT idOf true (ks s) (ssMap s) (rsMap' s)
            ((hM'.book s).getD {}) (tblM' s) (tblL' s) := fun s => by
          by_cases hs : s = sIdx
          · subst hs; simpa [rsMap', hM', bk', tblM', tblL'] using hi'
          · simpa [rsMap', hM', tblM', tblL', Function.update_of_ne hs] using hsess1 s
        have hVR_upd : ∀ {Q t vL vM}, t ≠ c.1.1 → VRAlign q qep tL par rsMap Q t vL vM →
            VRAlign q qep tL par rsMap' Q t vL vM := fun {Q t _ _} ht h => by
          rcases h with h1 | h2 | ⟨idx1, hi1, hhe1, htar1, hs1, hv1, hv2⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · have hne_s : sIdxForged q tL t idx1 ≠ sIdx := fun heq =>
              ht (sIdxForged_inj hhe1 hhe_t0 hi1 hidx_q heq).1
            exact Or.inr (Or.inr ⟨idx1, hi1, hhe1, htar1, hs1,
              by simpa [rsMap', Function.update_of_ne hne_s] using hv1, hv2⟩)
        refine hsome { s₁Loc with vR := Function.update s₁Loc.vR c.1.1 (some rsLoc') }
          { s₁M with vR := Function.update s₁M.vR c.1.1 (some (.inr sIdx)) }
          idxOut pmOut rsMap' hLoc1 hM' tblM' tblL'
          (fun pos hpos_ep => accept_forgedPhase1Inv hinv P pos
            _ _ hLoc1 hM' htcur_ge (by rw [hpos_ep]; exact htcur_max)
            { hvp1 with
              vR_gt := hvR_gt_upd rsLoc' (.inr sIdx)
              vR_align := fun t => by
                by_cases ht : t = c.1.1
                · subst ht; exact Or.inr (Or.inr ⟨idx, hidx_q, hhe_t0, htar_t0, hsendsF_t0,
                    by simp [rsMap', sIdx], by simp [sIdx]⟩)
                · simpa [Function.update_of_ne ht] using hVR_upd ht (hvp1.vR_align t) }
            (fun Q hQP => let hv := hinv.vp_align Q; { hv with
              tcur_rem := by have := hv.tcur_rem; omega
              vR_align := fun t => by
                by_cases ht : t = c.1.1
                · subst ht; rcases hv.vR_align c.1.1 with h1 | h2 | ⟨_, _, _, _, hs1, _, _⟩
                  · exact Or.inl h1
                  · exact Or.inr (Or.inl h2)
                  · exact absurd (sendsIn_false_unique h1_t0 hsendsF_t0 hs1) hQP
                · exact hVR_upd ht (hv.vR_align t) })
            { htbl1 with }
            (fun t1 idx1 htar1 hi1 hall => by
              rcases isTargetEp_imp htar1 with ⟨_, _, _, _, _, _, hhe1, _, _, _⟩
              have hne_s : sIdxForged q tL t1 idx1 ≠ sIdx := fun heq => by
                have ht_eq := (sIdxForged_inj hhe1 hhe_t0 hi1 hidx_q heq).1
                subst ht_eq; have hP_lt := hall P hsendsF_t0
                simp only [GameState.accept, GameState.delete, Function.update_self] at hP_lt; omega
              dsimp only [rsMap']; rw [Function.update_of_ne hne_s]
              exact hinv.rs_fresh t1 idx1 htar1 hi1 (fun R hR => tcur_lt_of_upd
                (st' := { s₁Loc with vR := Function.update s₁Loc.vR c.1.1 (some rsLoc') }) htcur_ge
                (pred := (!·.sendsIn t1))
                (fun R' hR' => by simpa [GameState.accept, GameState.delete] using hall R' (by simpa using hR')) R (by simp [hR])))
            hsess')
          (fun hoff => by rw [htar_t0] at hoff; cases hoff)

private theorem vRecv_forged_coupled (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (hinv : PInv (rem' + 1) tL par ks ssMap rsMap esLoc esM tblM tblL)
    (P : Party) (c : Fig8C Pt) (rec : Option (Record (Pl ℓ) (Fig8C Pt)))
    (kLoc : Option (Option (LocVP Pt × ℕ × ℕ × Pl ℓ)) × LocHSt Pt → ProbComp Bool)
    (kSide : Bool → (Option (Option (SideVP Pt × ℕ × ℕ × Pl ℓ)) × MultiHSt Pt) × PubSt Pt ℓ → ProbComp Bool)
    (habort_both : ∀ hLoc' hM' tblM' tblL',
      LeAdd (kLoc (none, hLoc'))
        (kSide false ((none, hM'), (fun _ => false, tblM')))
        (kSide true ((none, hM'), (fun _ => false, tblL'))))
    (habort_lf : ∀ lhs rhsF hL' tblL', hL'.lfWin = true →
      LeAdd lhs rhsF (kSide true ((none, hL'), (fun _ => false, tblL'))))
    (hnone : ∀ rsMap' hLoc' hM' tblM' tblL',
      PInv rem' tL par ks ssMap rsMap' { esLoc with h := hLoc' } { esM with h := hM' } tblM' tblL' →
      LeAdd (kLoc (some none, hLoc'))
        (kSide false ((some none, hM'), (fun _ => false, tblM')))
        (kSide true ((some none, hM'), (fun _ => false, tblL'))))
    (hsome : ∀ stLoc' stM' idxOut pmOut rsMap' hLoc' hM' tblM' tblL',
      (∀ pos : Pos, pos.epoch = c.1.1 →
        PInv rem' tL par ks ssMap rsMap'
          { esLoc with g := esLoc.g.accept P stLoc' pos, h := hLoc' }
          { esM with g := esM.g.accept P stM' pos, h := hM' } tblM' tblL') →
      (isTargetEp qep tL par c.1.1 = false →
        PInv rem' tL par ks ssMap rsMap' { esLoc with h := hLoc' } { esM with h := hM' } tblM' tblL') →
      LeAdd (kLoc (some (some (stLoc', c.1.1, idxOut, pmOut)), hLoc'))
        (kSide false ((some (some (stM', c.1.1, idxOut, pmOut)), hM'), (fun _ => false, tblM')))
        (kSide true ((some (some (stM', c.1.1, idxOut, pmOut)), hM'), (fun _ => false, tblL')))) :
    LeAdd
      (simulateQ (keySlotFixedImpl ks) ((vRecv (hkLocF) esLoc.g P (esLoc.g.st P) c rec).run esLoc.h) >>= kLoc)
      ((simulateQ (pubIF false) ((vRecv (hkMF false) esM.g P (esM.g.st P) c rec).run esM.h)).run (fun _ => false, tblM) >>= kSide false)
      ((simulateQ (pubIF true) ((vRecv (hkMF true) esM.g P (esM.g.st P) c rec).run esM.h)).run (fun _ => false, tblL) >>= kSide true) := by
  let vpLoc := esLoc.g.st P; let vpM := esM.g.st P
  have hvp := hinv.vp_align P
  have hidL : vpLoc.id = P := hvp.id_loc
  have hidM : vpM.id = P := hvp.id_m
  have htcur_vp : vpM.tcur = vpLoc.tcur := hvp.tcur_eq
  have hγ_vp : vpM.γ = vpLoc.γ := hvp.γ_eq
  have hroot_vp : vpM.root = vpLoc.root := hvp.root_eq
  have hplM : postLeak tL esM.g = false := (eraseSt_postLeak hinv.ctx_eq).trans hinv.not_pl
  have hinv_mono := forgedPhase1Inv_mono_rem (Nat.le_succ rem') hinv
  change LeAdd (simulateQ (keySlotFixedImpl ks) ((vRecv (hkLocF) esLoc.g P vpLoc c rec).run esLoc.h) >>= kLoc)
    ((simulateQ (pubIF false) ((vRecv (hkMF false) esM.g P vpM c rec).run esM.h)).run (fun _ => false, tblM) >>= kSide false)
    ((simulateQ (pubIF true) ((vRecv (hkMF true) esM.g P vpM c rec).run esM.h)).run (fun _ => false, tblL) >>= kSide true)
  rw [vRecv_eq_tail _ _ _ _ _ _ hidL, vRecv_eq_tail _ _ _ _ _ _ hidM, vRecv_eq_tail _ _ _ _ _ _ hidM, htcur_vp]
  by_cases hg : (P.sendsIn c.1.1 || decide (vpLoc.tcur + 1 < c.1.1)) = true
  · simp only [hg, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind]
    exact hnone rsMap esLoc.h esM.h tblM tblL hinv_mono
  · have hgF := Bool.eq_false_iff.mpr hg
    have hsendsF : P.sendsIn c.1.1 = false := (Bool.or_eq_false_iff.mp hgF).1
    have hnlt_succ : ¬(vpLoc.tcur + 1 < c.1.1) := by simpa using (Bool.or_eq_false_iff.mp hgF).2
    simp only [hgF, Bool.false_eq_true, ↓reduceIte]
    by_cases ht_next : c.1.1 = vpLoc.tcur + 1
    · have ht0_pos : 1 ≤ c.1.1 := by omega
      have hvs_t0 : VSAlign q qep tL par ssMap P c.1.1 vpLoc.vS vpM.vS := by
        rcases hvp.vS_align with h1 | h2 | ⟨tS, idxS, hidxS, htS_le, hheS, htarS, hsendsS, _, hvSL, hvSM⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨tS, idxS, hidxS,
            Nat.le_trans htS_le (by change vpLoc.tcur ≤ c.1.1; omega), hheS, htarS, hsendsS,
            (fun h => by rw [hsendsF] at h; cases h), hvSL, hvSM⟩)
      have hall_recv : ∀ R, R.sendsIn c.1.1 = false → (esLoc.g.st R).tcur < c.1.1 := fun R hR => by
        have hRP : R = P := sendsIn_false_unique ht0_pos hsendsF hR
        subst hRP; change vpLoc.tcur < c.1.1; omega
      simp only [ht_next, ↓reduceIte]; rw [← ht_next]
      cases hc2 : c.1.2 with
      | none =>
        simp only [StateT.run_pure, simulateQ_pure, pure_bind]
        exact hnone rsMap esLoc.h esM.h tblM tblL hinv_mono
      | some Tn =>
        let tailLoc := startRecvTail (hkLocF) esLoc.g P c rec vpLoc
        let tailM (la : Bool) := startRecvTail (hkMF la) esM.g P c rec vpM
        let goalSR := LeAdd
          (simulateQ (keySlotFixedImpl ks) (((hkLocF).startRecv esLoc.g P c.1.1 vpLoc.γ vpLoc.root Tn >>= tailLoc).run esLoc.h) >>= kLoc)
          ((simulateQ (pubIF false) (((hkMF false).startRecv esM.g P c.1.1 vpM.γ vpM.root Tn >>= tailM false).run esM.h)).run (fun _ => false, tblM) >>= kSide false)
          ((simulateQ (pubIF true) (((hkMF true).startRecv esM.g P c.1.1 vpM.γ vpM.root Tn >>= tailM true).run esM.h)).run (fun _ => false, tblL) >>= kSide true)
        change goalSR
        have hrecv_finish : ∀ γ' σ' rsL rsM hLoc1 hM1 (hbook1 : hM1.book = esM.h.book)
            (htbl1 : HookTableInv Pt q qep rem' tL par ks hLoc1 hM1),
            VRAlign q qep tL par rsMap P c.1.1 (some rsL) (some rsM) →
            LeAdd (simulateQ (keySlotFixedImpl ks) ((tailLoc (some (some (γ', σ', rsL)))).run hLoc1) >>= kLoc)
              ((simulateQ (pubIF false) ((tailM false (some (some (γ', σ', rsM)))).run hM1)).run (fun _ => false, tblM) >>= kSide false)
              ((simulateQ (pubIF true) ((tailM true (some (some (γ', σ', rsM)))).run hM1)).run (fun _ => false, tblL) >>= kSide true) :=
          fun γ' σ' rsL rsM hLoc1 hM1 hbook1 htbl1 hvra =>
            fsRecv_tail_coupled hD hℓ hinv P c rec
              { vpLoc with tcur := c.1.1, γ := γ', root := σ', vR := Function.update vpLoc.vR c.1.1 (some rsL) }
              { vpM with tcur := c.1.1, γ := γ', root := σ', vR := Function.update vpM.vR c.1.1 (some rsM) }
              hLoc1 hM1 le_rfl (by dsimp only [vpLoc] at ht_next ⊢; omega)
                (by dsimp only [vpLoc] at ht_next ⊢; omega)
              { id_loc := hidL, id_m := hidM, γ_eq := rfl, root_eq := rfl, cka_eq := hvp.cka_eq, tcur_eq := rfl
                tcur_rem := by have := hvp.tcur_rem; dsimp only [vpLoc] at *; omega
                vR_gt := fun t ht => by
                  dsimp at ht; have hne : t ≠ c.1.1 := by omega
                  simpa [Function.update_of_ne hne] using hvp.vR_gt t (by dsimp only [vpLoc] at *; omega)
                vS_align := hvs_t0
                vR_align := fun t => by
                  by_cases ht : t = c.1.1
                  · subst ht; simpa using hvra
                  · simpa [Function.update_of_ne ht] using hvp.vR_align t }
              htbl1 hbook1 kLoc kSide habort_lf hnone hsome
        have hstart_hit : ∀ σc kL kM optIdx rsM,
            esLoc.h.loc.cache c.1.1 = some (Tn, σc, kL) → esM.h.cache c.1.1 = some (Tn, σc, kM, optIdx) →
            rsM = (match optIdx with | none => .inl ((fsF).initReceiver kM) | some sIdx => .inr sIdx) →
            VRAlign q qep tL par rsMap P c.1.1 (some ((fsF).initReceiver kL)) (some rsM) → goalSR :=
          fun σc kL kM optIdx rsM hcL hcM hrsM hvra => by
            dsimp only [goalSR]
            have hL : ((hkLocF).startRecv esLoc.g P c.1.1 vpLoc.γ vpLoc.root Tn).run esLoc.h =
                pure (some (some (((dhScheme Dh).receive vpLoc.γ Tn).1, σc, (fsF).initReceiver kL)), esLoc.h) := by
              dsimp only [hooksLocalForgedSlot, hooksLocalSlot]; simp [hcL, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind]
            have hM : ∀ la, ((hkMF la).startRecv esM.g P c.1.1 vpM.γ vpM.root Tn).run esM.h =
                pure (some (some (((dhScheme Dh).receive vpLoc.γ Tn).1, σc, rsM)), esM.h) := fun _ => by
              dsimp only [hooksFSMultiBucketAuth]; subst hrsM
              cases optIdx <;> simp [hcM, hγ_vp, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind]
            rw [StateT.run_bind, hL, StateT.run_bind, hM false, StateT.run_bind, hM true]
            exact hrecv_finish _ σc _ rsM esLoc.h esM.h rfl (hookTableInv_mono_rem (Nat.le_succ rem') hinv.htbl) hvra
        by_cases htar : isTargetEp qep tL par c.1.1 = true
        · rcases isTargetEp_imp htar with ⟨h1_t0, _, hqepF, hv, hlga, _, hhe, hnot1, hnot2, hntlt⟩
          have hqep_lt : ¬(qep + 1 < c.1.1) := by simpa using hqepF
          have ht0_lt_he : ¬(c.1.1 < healEpoch tL) := by simpa using hntlt
          have hvra_tar : ∀ idx (hidx_q : idx < q),
              VRAlign q qep tL par rsMap P c.1.1
                (some ((fsF).initReceiver (ks (sIdxForged q tL c.1.1 idx))))
                (some (.inr (sIdxForged q tL c.1.1 idx))) := fun idx hidx_q =>
            Or.inr (Or.inr ⟨idx, hidx_q, hhe, htar, hsendsF,
              by simp [hinv.rs_fresh c.1.1 idx htar hidx_q hall_recv], rfl⟩)
          have hmiss_target :
              (esLoc.h.loc.cache c.1.1 = none ∨ ∃ Tc σc kV, esLoc.h.loc.cache c.1.1 = some (Tc, σc, kV) ∧ Tc ≠ Tn) →
              (esM.h.cache c.1.1 = none ∨ ∃ Tc σc kV optIdx, esM.h.cache c.1.1 = some (Tc, σc, kV, optIdx) ∧ Tc ≠ Tn) →
              goalSR := fun hhonLoc hhonM => by
            dsimp only [goalSR]; let kk := (dhScheme Dh).receive vpLoc.γ Tn
            rw [StateT.run_bind, startRecv_miss_loc hhonLoc,
              StateT.run_bind, startRecv_miss_M false hhonM,
              StateT.run_bind, startRecv_miss_M true hhonM]
            simp only [hγ_vp, hroot_vp, hinv.not_pl, hplM, h1_t0, hqep_lt, hv, hlga, hnot1, hnot2,
              ht0_lt_he, decide_true, decide_false, Bool.not_false, Bool.and_true,
              ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_pure, bind_assoc,
              simulateQ_bind, pure_bind]
            refine lookup_target_step (C := C) (encT := encT) (idOf := idOf) (tblM := tblM) (tblL := tblL)
              htar kk.2 hinv.htbl
              (fun p => simulateQ (keySlotFixedImpl ks)
                ((tailLoc (some (some (kk.1, ((rootPRNG C.F encPt).up vpLoc.root kk.2).1, (fsF).initReceiver p.1)))).run p.2) >>= kLoc)
              (fun la p => (simulateQ (pubIF la)
                ((tailM la (some (some (kk.1, ((rootPRNG C.F encPt).up vpLoc.root kk.2).1, .inr p.1.1.2)))).run p.1.2)).run p.2 >>= kSide la)
              fun idx _ hLoc' hM' _ hidx_q hbook' _ _ htbl' =>
              hrecv_finish kk.1 _ _ _ hLoc' hM' hbook' htbl' (hvra_tar idx hidx_q)
          rcases hinv.htbl.cache_on c.1.1 htar with ⟨hcL, hcM⟩ | ⟨Tc, σc, kD, idx, _, hcL, hcM⟩
          · exact hmiss_target (Or.inl hcL) (Or.inl hcM)
          · by_cases hTc : Tc = Tn
            · subst hTc
              exact hstart_hit σc _ kD _ _ hcL hcM rfl
                (hvra_tar idx (by have := hinv.htbl.sess_rem c.1.1; omega))
            · exact hmiss_target (Or.inr ⟨Tc, σc, _, hcL, hTc⟩) (Or.inr ⟨Tc, σc, _, _, hcM, hTc⟩)
        · have hoff := Bool.eq_false_iff.mpr htar
          have hcache_off := hinv.htbl.cache_off c.1.1 hoff
          have hmiss_off :
              (esLoc.h.loc.cache c.1.1 = none ∨ ∃ Tc σc kV, esLoc.h.loc.cache c.1.1 = some (Tc, σc, kV) ∧ Tc ≠ Tn) →
              (esM.h.cache c.1.1 = none ∨ ∃ Tc σc kV optIdx, esM.h.cache c.1.1 = some (Tc, σc, kV, optIdx) ∧ Tc ≠ Tn) →
              goalSR := fun hhonLoc hhonM => by
            dsimp only [goalSR]
            rw [StateT.run_bind, startRecv_miss_loc hhonLoc,
              StateT.run_bind, startRecv_miss_M false hhonM,
              StateT.run_bind, startRecv_miss_M true hhonM]
            by_cases hadm_g : (!(decide (qep + 1 < c.1.1)) && lastLeakGuessAdmissible 3 tL c.1.1) = true
            · have hqep_lt : ¬(qep + 1 < c.1.1) := by intro hlt; simp [hlt] at hadm_g
              have hlga : lastLeakGuessAdmissible 3 tL c.1.1 = true := by simp [hqep_lt] at hadm_g; exact hadm_g
              have hvgF : validGuessBucketParAuth 1 tL par c.1.1 = false := by
                unfold isTargetEp at hoff; simp [ht0_pos, hqep_lt] at hoff; exact hoff
              by_cases hisH : (tL.isSome && decide (c.1.1 = healEpoch tL)) = true
              · have hisH_beq : (tL.isSome && (c.1.1 == healEpoch tL)) = true := by simpa using hisH
                simp only [hqep_lt, hlga, hisH, hisH_beq, decide_false, Bool.not_false, Bool.true_and,
                  ↓reduceIte, StateT.run_pure, pure_bind]
                exact habort_both esLoc.h esM.h tblM tblL
              · have hisHF := Bool.eq_false_iff.mpr hisH
                have hisH_beqF : (tL.isSome && (c.1.1 == healEpoch tL)) = false := by simpa using hisHF
                by_cases htlt : c.1.1 < healEpoch tL
                · simp only [hqep_lt, hlga, hisHF, hisH_beqF, hinv.not_pl, hplM, hvgF, htlt,
                    decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_and,
                    Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
                  exact hnone rsMap esLoc.h esM.h tblM tblL hinv_mono
                · let kk := (dhScheme Dh).receive vpLoc.γ Tn
                  simp only [hγ_vp, hroot_vp, hqep_lt, hlga, hisHF, hisH_beqF, hinv.not_pl, hplM,
                    hvgF, htlt, decide_false, Bool.not_false, Bool.true_and, Bool.and_false,
                    Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure, bind_assoc,
                    simulateQ_bind, pure_bind]
                  refine lookup_off_step (C := C) (encT := encT) (idOf := idOf) (tblM := tblM) (tblL := tblL)
                    hoff kk.2 (hookTableInv_mono_rem (Nat.le_succ rem') hinv.htbl)
                    (fun p => simulateQ (keySlotFixedImpl ks)
                      ((tailLoc (some (some (kk.1, ((rootPRNG C.F encPt).up vpLoc.root kk.2).1, (fsF).initReceiver p.1)))).run p.2) >>= kLoc)
                    (fun la p => (simulateQ (pubIF la)
                      ((tailM la (some (some (kk.1, ((rootPRNG C.F encPt).up vpLoc.root kk.2).1, .inl ((fsF).initReceiver p.1.1))))).run p.1.2)).run p.2 >>= kSide la)
                    fun kVal hLoc' hM' hbook' _ _ htbl' =>
                      hrecv_finish kk.1 _ _ _ hLoc' hM' hbook' htbl' (Or.inr (Or.inl ⟨_, rfl, rfl⟩))
            · simp only [Bool.eq_false_iff.mpr hadm_g, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
              exact hnone rsMap esLoc.h esM.h tblM tblL hinv_mono
          cases hcL : esLoc.h.loc.cache c.1.1 with
          | none => exact hmiss_off (Or.inl hcL) (Or.inl (by rw [hcache_off, hcL]; rfl))
          | some triple =>
            rcases triple with ⟨Tc, σc, kVal⟩
            have hcM : esM.h.cache c.1.1 = some (Tc, σc, kVal, none) := by rw [hcache_off, hcL]; rfl
            by_cases hTc : Tc = Tn
            · subst hTc
              exact hstart_hit σc kVal kVal none _ hcL hcM rfl (Or.inr (Or.inl ⟨_, rfl, rfl⟩))
            · exact hmiss_off (Or.inr ⟨Tc, σc, kVal, hcL, hTc⟩) (Or.inr ⟨Tc, σc, kVal, none, hcM, hTc⟩)
    · have ht0_le : c.1.1 ≤ vpLoc.tcur := by omega
      simp only [ht_next, ↓reduceIte]
      exact fsRecv_tail_coupled hD hℓ hinv P c rec
        vpLoc vpM esLoc.h esM.h ht0_le le_rfl (Nat.max_eq_left ht0_le).symm
        { hvp with tcur_rem := by have := hvp.tcur_rem; dsimp only [vpLoc] at *; omega }
        (hookTableInv_mono_rem (Nat.le_succ rem') hinv.htbl) rfl kLoc kSide habort_lf hnone hsome

private def sendPostLoc (esLoc : SlotES Pt ℓ) (s₁Loc : LocCtx Pt ℓ) (P : Party) (m : Pl ℓ)
    (k : Option (Fig8C Pt) → Fig8Adv Pt ℓ) (p : Option (LocVP Pt × Fig8C Pt) × LocHSt Pt) : ProbComp Bool :=
  match p.1 with
  | none => rLocF (k none) { esLoc with h := p.2, abort := true } none
  | some (st', ct) =>
    rLocF (k (some ct))
      { esLoc with g := s₁Loc.record 3 P st' ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, ct⟩ false, h := p.2 } none

private def sendPostSide (la : Bool) (esM : MultiES Pt ℓ) (s₁M : SideCtx Pt ℓ) (P : Party) (m : Pl ℓ)
    (k : Option (Fig8C Pt) → Fig8Adv Pt ℓ) (q0 : (Option (SideVP Pt × Fig8C Pt) × MultiHSt Pt) × PubSt Pt ℓ) :
    ProbComp Bool :=
  match q0.1.1 with
  | none => sCont la (k none) { esM with h := q0.1.2, abort := true } none q0.2
  | some (st', ct) =>
    sCont la (k (some ct))
      { esM with g := s₁M.record 3 P st' ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, ct⟩ false, h := q0.1.2 } none q0.2

private def sendStartM (vpM : SideVP Pt) (t0 : ℕ) (γ0 : Fig8Γ Pt) (σ0 : Fig8Sig) (c0 : BitVec 256) :
    _root_.CryptoGames.SM.Engine.HM (FSMultiSpec Fig8SS Fig8RS Pt (Pl ℓ) Fig8E) (MultiHSt Pt) (SideVP Pt) := do
  let cOut := (dhScheme Dh).send γ0 c0
  let (σ', kVal, sid) ← rootFSMultiBucketAuth (rootPRNG C.F encPt) 1 qep tL par t0 false cOut.2.2 σ0
  let s1 ← get
  let (optIdx, s2) := regSessOptMultiBucket (q + 1) false tL t0 sid s1
  set { s2 with cache := Function.update s2.cache t0 (some (cOut.2.1, σ', kVal, optIdx)) }
  let ssv : Fig8SS ⊕ ℕ := match optIdx with | none => .inl ((fsF).initSender kVal) | some sIdx => .inr sIdx
  return { vpM with tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1, root := σ', vS := some ssv }

local notation "sStepL" => vSendTail (hkLocF)
local notation "sStepM" => fun la => vSendTail (hkMF la)
local notation "sPostL" => sendPostLoc (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
  (idOf := idOf) (ℓ := ℓ) (q := q) (qep := qep) (tL := tL) (par := par) (ks := ks)
local notation "sPostM" => sendPostSide (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
  (idOf := idOf) (ℓ := ℓ) (q := q) (qep := qep) (tL := tL) (par := par)
local notation "sStartM" => sendStartM (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
  (idOf := idOf) (ℓ := ℓ) (q := q) (qep := qep) (tL := tL) (par := par)

private theorem fsSend_record_coupled (hℓ : ℓ < 10 ^ 6)
    (hinv : PInv (rem' + 1) tL par ks ssMap rsMap esLoc esM tblM tblL)
    (P : Party) (m : Pl ℓ) (r : Option (BitVec 256)) (hshort : m.1.shortB = true)
    {s₁Loc : LocCtx Pt ℓ} {s₁M : SideCtx Pt ℓ}
    (hepLoc : esLoc.g.epMgmt 3 qep P r.isSome = some s₁Loc)
    (hctx₁ : eraseSt s₁M = eraseSt s₁Loc) (hstLoc1 : s₁Loc.st = esLoc.g.st)
    (hstM1 : s₁M.st = esM.g.st) (hpl₁ : postLeak tL s₁Loc = false)
    (vpLoc1 : LocVP Pt) (vpM1 : SideVP Pt) (hLoc1 : LocHSt Pt) (hM1 : MultiHSt Pt)
    (hvp1 : VPAlign q qep rem' tL par ssMap rsMap P vpLoc1 vpM1)
    (htcur_ep : vpLoc1.tcur = s₁Loc.epoch P) (hsends1 : P.sendsIn vpLoc1.tcur = true)
    (htcur_ge : (esLoc.g.st P).tcur ≤ vpLoc1.tcur)
    (htcur_form : vpLoc1.tcur =
      if P.sendsIn ((s₁Loc.st P).tcur + 1) then (s₁Loc.st P).tcur + 1 else (s₁Loc.st P).tcur)
    (htbl1 : HookTableInv Pt q qep rem' tL par ks hLoc1 hM1) (hbook1 : hM1.book = esM.h.book)
    (k : Option (Fig8C Pt) → Fig8Adv Pt ℓ) (ih : FIH' rem' k) :
    LeAdd
      (simulateQ (keySlotFixedImpl ks) ((sStepL s₁Loc P m vpLoc1).run hLoc1) >>= sPostL esLoc s₁Loc P m k)
      ((simulateQ (pubIF false) ((sStepM false s₁M P m vpM1).run hM1)).run (fun _ => false, tblM) >>= sPostM false esM s₁M P m k)
      ((simulateQ (pubIF true) ((sStepM true s₁M P m vpM1).run hM1)).run (fun _ => false, tblL) >>= sPostM true esM s₁M P m k) := by
  have hepM_ep : s₁M.epoch = s₁Loc.epoch := eraseSt_epoch hctx₁
  have hidxM_eq : s₁M.idx = s₁Loc.idx := eraseSt_idx hctx₁
  have hwin1 : s₁Loc.win = false := by
    unfold GameState.epMgmt GameState.leak at hepLoc
    split_ifs at hepLoc <;> injection hepLoc with hs <;> subst hs <;> exact hinv.not_win
  let hdr : Header Pt := (vpLoc1.tcur, vpLoc1.curCkaMsg)
  have hhdrM : (vpM1.tcur, vpM1.curCkaMsg) = hdr := by simp [hdr, hvp1.tcur_eq, hvp1.cka_eq]
  have htcur_rec : ∀ (stL' : LocVP Pt) (ct : Fig8C Pt), stL'.tcur = vpLoc1.tcur →
      ∀ {t1 : ℕ} {pred : Party → Bool},
      (∀ R, pred R = true → ((s₁Loc.record 3 P stL' ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, ct⟩ false).st R).tcur < t1) →
      ∀ R, pred R = true → (esLoc.g.st R).tcur < t1 := fun stL' _ htL _ _ hall => by
    have hge' : (esLoc.g.st P).tcur ≤ stL'.tcur := htL ▸ htcur_ge
    exact tcur_lt_of_upd hge' (by simpa [GameState.record, hstLoc1] using hall)
  have hrec_base : ∀ (ssMap' : ℕ → Fig8SS) (stL' : LocVP Pt) (stM' : SideVP Pt) (ct : Fig8C Pt)
      (hM' : MultiHSt Pt) (tblM' tblL' : ℕ → SessHSt Pt ℓ),
      stL'.id = P → stL'.tcur = vpLoc1.tcur → ct.1.1 = stL'.tcur →
      VPAlign q qep rem' tL par ssMap' rsMap P stL' stM' →
      (∀ Q, Q ≠ P → VPAlign q qep rem' tL par ssMap' rsMap Q (esLoc.g.st Q) (esM.g.st Q)) →
      HookTableInv Pt q qep rem' tL par ks hLoc1 hM' →
      (∀ t1 idx1, isTargetEp qep tL par t1 = true → idx1 < q →
        (∀ R, R.sendsIn t1 = true → ((s₁Loc.record 3 P stL' ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, ct⟩ false).st R).tcur < t1) →
        ssMap' (sIdxForged q tL t1 idx1) = (fsF).initSender (ks (sIdxForged q tL t1 idx1))) →
      (∀ s1, ActiveSessInv C ℓ encT idOf true (ks s1) (ssMap' s1) (rsMap s1)
        ((hM'.book s1).getD {}) (tblM' s1) (tblL' s1)) →
      PInv rem' tL par ks ssMap' rsMap
        { esLoc with g := s₁Loc.record 3 P stL' ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, ct⟩ false, h := hLoc1 }
        { esM with g := s₁M.record 3 P stM' ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, ct⟩ false, h := hM' }
        tblM' tblL' :=
    fun ssMap' stL' stM' ct hM' tblM' tblL' hidL htcurL hctEp hvpP hvpO hhtbl hssF hsess =>
      { not_abort := hinv.not_abort, not_win := by simp [GameState.record, hwin1]
        not_pl := by simpa [GameState.record, postLeak] using hpl₁
        ctx_eq := eraseSt_record hctx₁ 3 P stM' stL' _ false
        loc_epoch := locEpochInv_send m hinv.loc_epoch hepLoc hidL (htcurL.trans htcur_form) hctEp
        comp_unhealed := compUnhealed_record (compUnhealed_epMgmt hinv.comp_unhealed hepLoc) ⟨rfl, rfl⟩
        leaks_tL := fun cur hcur => by
          simpa [GameState.record] using epMgmt_leaks_tL hinv.leaks_tL hepLoc cur (by simpa [GameState.record] using hcur)
        vp_align := fun Q => by
          simp only [GameState.record]; by_cases hQ : Q = P
          · subst hQ; simpa using hvpP
          · simpa [Function.update_of_ne hQ, hstLoc1, hstM1] using hvpO Q hQ
        htbl := hhtbl, ss_fresh := hssF
        rs_fresh := fun t1 idx1 htar1 hi1 hall => hinv.rs_fresh t1 idx1 htar1 hi1
          (fun R hR => htcur_rec stL' ct htcurL (pred := (!·.sendsIn t1))
            (fun R' hR' => hall R' (by simpa using hR')) R (by simp [hR]))
        sess_inv := hsess }
  have hss_same : ∀ (stL' : LocVP Pt) (ct : Fig8C Pt), stL'.tcur = vpLoc1.tcur →
      ∀ t1 idx1, isTargetEp qep tL par t1 = true → idx1 < q →
      (∀ R, R.sendsIn t1 = true → ((s₁Loc.record 3 P stL' ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, ct⟩ false).st R).tcur < t1) →
      ssMap (sIdxForged q tL t1 idx1) = (fsF).initSender (ks (sIdxForged q tL t1 idx1)) :=
    fun stL' ct htL t1 idx1 htar1 hi1 hall =>
      hinv.ss_fresh t1 idx1 htar1 hi1 (htcur_rec stL' ct htL (pred := (·.sendsIn t1)) hall)
  have hvpO_same : ∀ Q, Q ≠ P → VPAlign q qep rem' tL par ssMap rsMap Q (esLoc.g.st Q) (esM.g.st Q) :=
    fun Q _ => let hv := hinv.vp_align Q; { hv with tcur_rem := by have := hv.tcur_rem; omega }
  rcases hvp1.vS_align with ⟨hv1, hv2⟩ | ⟨ss, hv1, hv2⟩ |
      ⟨tS, idx, hidx, htS_le, hheS, htarS, hsendsS, htS_eq_fn, hv1, hv2⟩
  · dsimp only [vSendTail]
    simp only [hhdrM, hv1, hv2, StateT.run_pure, simulateQ_pure, pure_bind, sendPostLoc, sendPostSide, hepM_ep, hidxM_eq]
    exact ih (some (hdr, default)) (hrec_base ssMap vpLoc1 vpM1 (hdr, default) hM1 tblM tblL hvp1.id_loc rfl rfl
      hvp1 hvpO_same htbl1 (hss_same vpLoc1 _ rfl) (fun s1 => by rw [hbook1]; exact hinv.sess_inv s1))
  · let o := (fsF).send ss hdr m
    dsimp only [vSendTail, hooksLocalForgedSlot, hooksLocalSlot, hooksFSMultiBucketAuth]
    simp only [hhdrM, hv1, hv2, StateT.run_pure, simulateQ_pure, pure_bind, sendPostLoc, sendPostSide, hepM_ep, hidxM_eq]
    exact ih (some (hdr, o.2)) (hrec_base ssMap { vpLoc1 with vS := some o.1 } { vpM1 with vS := some (.inl o.1) } (hdr, o.2)
      hM1 tblM tblL hvp1.id_loc rfl rfl { hvp1 with vS_align := Or.inr (Or.inl ⟨o.1, rfl, rfl⟩) }
      hvpO_same htbl1 (hss_same _ _ rfl) (fun s1 => by rw [hbook1]; exact hinv.sess_inv s1))
  · have htS : tS = vpLoc1.tcur := htS_eq_fn hsends1
    let sIdx := sIdxForged q tL tS idx
    rcases isTargetEp_imp htarS with ⟨_, _, _, _, _, hhS, _, _, _, _⟩
    have hsafeM : s₁M.safeCh 3 P = true := (eraseSt_safeCh hctx₁ 3 P).trans (by
      unfold GameState.safeCh; rw [← htcur_ep, ← htS]; exact healedBy_of_not_postLeak tL s₁Loc tS hpl₁ hhS)
    let o := (fsF).send (ssMap sIdx) hdr m
    let bk := (esM.h.book sIdx).getD {}
    let bk' : FSMultiBook Pt Fig8E := { bk with fsCount := bk.fsCount + 1, fsTrans := (bk.fsCount + 1, hdr, o.2) :: bk.fsTrans }
    have hℓ_bound : ℓ + 16 < rustLenBound := by unfold rustLenBound; omega
    rcases activeSessInv_transmit C signalRoundTripShort_proto ℓ hℓ_bound encT idOf
        (hinv.sess_inv sIdx) hdr m hshort with ⟨sM', sL', htrM, htrL, hsinv'⟩
    have hSlot_run : simulateQ (keySlotFixedImpl ks) ((sStepL s₁Loc P m vpLoc1).run hLoc1) =
        pure (some ({ vpLoc1 with vS := some o.1 }, (hdr, o.2)), hLoc1) := by
      dsimp only [vSendTail, hooksLocalForgedSlot, hooksLocalSlot]
      simp only [hv1, StateT.run_pure, simulateQ_pure, pure_bind]; rfl
    let hM2 : MultiHSt Pt := { hM1 with book := Function.update hM1.book sIdx (some bk') }
    have hSide_run : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) (s' : SessHSt Pt ℓ),
        (CryptoGames.FSAEAD.Thm5.transmitHWith (lIdeal C protoSignalCodec ℓ encT)
          (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) (hp 0 0 la)
          (CryptoGames.FSAEAD.Thm5.DG (lChainPRG C.F)) none ((hdr, m.1), m.2)).run (tbl sIdx) =
          pure (some o.2, s') →
        (simulateQ (pubIF la) ((sStepM la s₁M P m vpM1).run hM1)).run (fun _ => false, tbl) =
        pure ((some ({ vpM1 with vS := some (.inr sIdx) }, (hdr, o.2)), hM2),
          (fun _ => false, Function.update tbl sIdx s')) := fun la tbl s' htr => by
      dsimp only [vSendTail, hooksFSMultiBucketAuth]
      simp only [(show 2 + 1 = 3 from rfl), hhdrM, hv2, StateT.run_bind, StateT.run_get, pure_bind,
        hsafeM, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, bind_assoc]
      rw [run_lift_transmit C encT idOf la sIdx hdr m hM1 tbl htr]
      simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure,
        hM2, bk', bk, hbook1]; rfl
    rw [hSlot_run, hSide_run false tblM sM' htrM, hSide_run true tblL sL' (htrL rfl)]
    simp only [pure_bind, sendPostLoc, sendPostSide, hepM_ep, hidxM_eq]
    exact ih (some (hdr, o.2)) (hrec_base (Function.update ssMap sIdx o.1)
      { vpLoc1 with vS := some o.1 } { vpM1 with vS := some (.inr sIdx) } (hdr, o.2) hM2
      (Function.update tblM sIdx sM') (Function.update tblL sIdx sL') hvp1.id_loc rfl rfl
      { hvp1 with vS_align := Or.inr (Or.inr ⟨tS, idx, hidx, htS_le, hheS, htarS, hsendsS, htS_eq_fn, by simp [sIdx], rfl⟩) }
      (fun Q hQ => let hv := hinv.vp_align Q; { hv with
        tcur_rem := by have := hv.tcur_rem; omega
        vS_align := by
          rcases hv.vS_align with h1 | h2 | ⟨tQ, idxQ, hiQ, htQ_le, hheQ, htarQ, hsendsQ, hfnQ, hvQ1, hvQ2⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · have hne_t : tQ ≠ tS := fun he => hQ (sendsIn_exclusive hsendsQ (he ▸ hsendsS))
            have hne_s : sIdxForged q tL tQ idxQ ≠ sIdx := fun hs => hne_t (sIdxForged_inj hheQ hheS hiQ hidx hs).1
            exact Or.inr (Or.inr ⟨tQ, idxQ, hiQ, htQ_le, hheQ, htarQ, hsendsQ, hfnQ,
              by simpa [Function.update_of_ne hne_s] using hvQ1, hvQ2⟩) })
      { htbl1 with }
      (fun t1 idx1 htar1 hi1 hall => by
        rcases isTargetEp_imp htar1 with ⟨_, _, _, _, _, _, hhe1, _, _, _⟩
        have hne_t : t1 ≠ tS := by intro he; subst he; have hlt := hall P hsendsS; simp [GameState.record, htS] at hlt
        have hne_s : sIdxForged q tL t1 idx1 ≠ sIdx := fun hs => hne_t (sIdxForged_inj hhe1 hheS hi1 hidx hs).1
        rw [Function.update_of_ne hne_s]; exact hss_same { vpLoc1 with vS := some o.1 } (hdr, o.2) rfl t1 idx1 htar1 hi1 hall)
      (fun s1 => by
        by_cases hs : s1 = sIdx
        · subst hs; simpa [hM2] using hsinv'
        · simpa [hM2, Function.update_of_ne hs, hbook1] using hinv.sess_inv s1))

attribute [local irreducible] sideCont vSendTail sendPostLoc sendPostSide in
private theorem vSend_start_coins_forged (hℓ : ℓ < 10 ^ 6)
    (hinv : PInv (rem' + 1) tL par ks ssMap rsMap esLoc esM tblM tblL)
    (P : Party) (m : Pl ℓ) (r : Option (BitVec 256)) (hshort : m.1.shortB = true)
    {s₁Loc : LocCtx Pt ℓ} {s₁M : SideCtx Pt ℓ}
    (hepLoc : esLoc.g.epMgmt 3 qep P r.isSome = some s₁Loc)
    (hctx₁ : eraseSt s₁M = eraseSt s₁Loc) (hstLoc1 : s₁Loc.st = esLoc.g.st)
    (hstM1 : s₁M.st = esM.g.st) (hpl₁ : postLeak tL s₁Loc = false)
    (hsends : P.sendsIn ((esLoc.g.st P).tcur + 1) = true)
    (hep_t0 : s₁Loc.epoch P = (esLoc.g.st P).tcur + 1)
    (k : Option (Fig8C Pt) → Fig8Adv Pt ℓ) (ih : FIH' rem' k) (c0 : BitVec 256) :
    let vpLoc := esLoc.g.st P; let vpM := esM.g.st P; let t0 := vpLoc.tcur + 1
    let cOut := (dhScheme Dh).send vpLoc.γ c0
    LeAdd
      (simulateQ (keySlotFixedImpl ks)
        ((rootLocalForgedSlot (rootPRNG C.F encPt) (sIdxForged q tL) 1 qep
          (mSessMain q qep tL) tL par t0 false cOut.2.2 vpLoc.root).run esLoc.h) >>= fun r0 =>
          simulateQ (keySlotFixedImpl ks)
            ((sStepL s₁Loc P m
              { vpLoc with
                tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1,
                root := r0.1.1, vS := some ((fsF).initSender r0.1.2) }).run
              { r0.2 with loc := { r0.2.loc with cache := Function.update r0.2.loc.cache t0 (some (cOut.2.1, r0.1.1, r0.1.2)) } }) >>=
          sPostL esLoc s₁Loc P m k)
      ((simulateQ (pubIF false) ((sStartM vpM t0 vpLoc.γ vpLoc.root c0).run esM.h)).run (fun _ => false, tblM) >>=
        fun p1 => (simulateQ (pubIF false) ((sStepM false s₁M P m p1.1.1).run p1.1.2)).run p1.2 >>= sPostM false esM s₁M P m k)
      ((simulateQ (pubIF true) ((sStartM vpM t0 vpLoc.γ vpLoc.root c0).run esM.h)).run (fun _ => false, tblL) >>=
        fun p1 => (simulateQ (pubIF true) ((sStepM true s₁M P m p1.1.1).run p1.1.2)).run p1.2 >>= sPostM true esM s₁M P m k) := by
  intro vpLoc vpM t0 cOut
  have hvp := hinv.vp_align P; have ht0_pos : 1 ≤ t0 := Nat.succ_le_succ (Nat.zero_le _)
  let T' := cOut.2.1; let ik0 := cOut.2.2; let σ0 := vpLoc.root
  let up0 := (rootPRNG C.F encPt).up σ0 ik0
  let kLocStep (σ' : Fig8Sig) (p0 : Fig8K × LocHSt Pt) : ProbComp Bool :=
    simulateQ (keySlotFixedImpl ks)
      ((sStepL s₁Loc P m
        { vpLoc with tcur := t0, γ := cOut.1, curCkaMsg := some T', root := σ', vS := some ((fsF).initSender p0.1) }).run
        { p0.2 with loc := { p0.2.loc with cache := Function.update p0.2.loc.cache t0 (some (T', σ', p0.1)) } }) >>=
      sPostL esLoc s₁Loc P m k
  let kSideStep (la : Bool) (σ' : Fig8Sig) (ssv : Fig8SS ⊕ ℕ) (kM : Fig8K) (opt : Option ℕ)
      (hM : MultiHSt Pt) (pSt : PubSt Pt ℓ) : ProbComp Bool :=
    (simulateQ (pubIF la)
      ((sStepM la s₁M P m { vpM with tcur := t0, γ := cOut.1, curCkaMsg := some T', root := σ', vS := some ssv }).run
        { hM with cache := Function.update hM.cache t0 (some (T', σ', kM, opt)) })).run pSt >>=
      sPostM la esM s₁M P m k
  have hfin_call : ∀ (σ' : Fig8Sig) (kL : Fig8K) (ssvM : Fig8SS ⊕ ℕ) (kM : Fig8K) (optIdx : Option ℕ)
      (hLoc' : LocHSt Pt) (hM' : MultiHSt Pt) (hbook' : hM'.book = esM.h.book)
      (_ : VSAlign q qep tL par ssMap P t0 (some ((fsF).initSender kL)) (some ssvM))
      (_ : HookTableInv Pt q qep rem' tL par ks
        { hLoc' with loc := { hLoc'.loc with cache := Function.update hLoc'.loc.cache t0 (some (T', σ', kL)) } }
        { hM' with cache := Function.update hM'.cache t0 (some (T', σ', kM, optIdx)) }),
      LeAdd (kLocStep σ' (kL, hLoc'))
        (kSideStep false σ' ssvM kM optIdx hM' (fun _ => false, tblM))
        (kSideStep true σ' ssvM kM optIdx hM' (fun _ => false, tblL)) :=
    fun σ' kL ssvM kM optIdx hLoc' hM' hbook' hvs htbl_upd =>
      fsSend_record_coupled hℓ hinv P m r hshort
        hepLoc hctx₁ hstLoc1 hstM1 hpl₁
        { vpLoc with tcur := t0, γ := cOut.1, curCkaMsg := some T', root := σ', vS := some ((fsF).initSender kL) }
        { vpM with tcur := t0, γ := cOut.1, curCkaMsg := some T', root := σ', vS := some ssvM }
        { hLoc' with loc := { hLoc'.loc with cache := Function.update hLoc'.loc.cache t0 (some (T', σ', kL)) } }
        { hM' with cache := Function.update hM'.cache t0 (some (T', σ', kM, optIdx)) }
        { id_loc := hvp.id_loc, id_m := hvp.id_m, γ_eq := rfl, root_eq := rfl, cka_eq := rfl, tcur_eq := rfl
          tcur_rem := by have := hvp.tcur_rem; dsimp only [vpLoc, t0] at *; omega
          vR_gt := fun t ht => hvp.vR_gt t (by dsimp only [vpLoc, t0] at *; omega)
          vS_align := hvs, vR_align := hvp.vR_align }
        hep_t0.symm hsends (Nat.le_succ _) (by rw [hstLoc1]; dsimp only [vpLoc, t0]; simp only [hsends, ↓reduceIte])
        htbl_upd hbook' k ih
  have hoff_fin : ∀ (hoff : isTargetEp qep tL par t0 = false) (σ' : Fig8Sig) (kVal : Fig8K)
      (hLoc' : LocHSt Pt) (hM' : MultiHSt Pt) (hbook' : hM'.book = esM.h.book)
      (htbl' : HookTableInv Pt q qep rem' tL par ks hLoc' hM'),
      LeAdd (kLocStep σ' (kVal, hLoc'))
        (kSideStep false σ' (.inl ((fsF).initSender kVal)) kVal none hM' (fun _ => false, tblM))
        (kSideStep true σ' (.inl ((fsF).initSender kVal)) kVal none hM' (fun _ => false, tblL)) :=
    fun hoff σ' kVal hLoc' hM' hbook' htbl' =>
      hfin_call σ' kVal (.inl ((fsF).initSender kVal)) kVal none hLoc' hM' hbook'
        (Or.inr (Or.inl ⟨(fsF).initSender kVal, rfl, rfl⟩))
        { htbl' with
          cache_off := fun t1 h1 => by
            by_cases heq : t1 = t0
            · subst heq; simp
            · simpa [Function.update_of_ne heq] using htbl'.cache_off t1 h1
          cache_on := fun t1 h1 => by
            have hne : t1 ≠ t0 := fun heq => by rw [heq, hoff] at h1; cases h1
            simpa [Function.update_of_ne hne] using htbl'.cache_on t1 h1 }
  by_cases htar : isTargetEp qep tL par t0 = true
  · rcases isTargetEp_imp htar with ⟨h1_dec, _, hqepF, hv, _, _, hhe, hnot1, hnot2, hntlt⟩
    have hqep_lt : ¬(qep + 1 < t0) := by simpa using hqepF
    have ht0_lt_he : ¬(t0 < healEpoch tL) := by omega
    have hrootL : (rootLocalForgedSlot (rootPRNG C.F encPt) (sIdxForged q tL) 1 qep
        (mSessMain q qep tL) tL par t0 false ik0 σ0).run esLoc.h =
        ((lookupLocalForgedSlotF (sIdxForged q tL) (mSessMain q qep tL) true t0 ik0).run esLoc.h >>=
          fun p0 => pure ((up0.1, p0.1), p0.2)) := by
      dsimp only [rootLocalForgedSlot, rootLocalSlot, lookupLocalForgedSlotF, up0]
      simp [h1_dec, hqep_lt, hv, hnot1, ht0_lt_he]
    have hrootM : (sStartM vpM t0 vpLoc.γ vpLoc.root c0).run esM.h =
        ((hmTargetM ℓ (q + 1) tL t0 ik0).run esM.h >>= fun p0 =>
          pure ({ vpM with tcur := t0, γ := cOut.1, curCkaMsg := some T', root := up0.1, vS := some (.inr p0.1.2) },
                { p0.2 with cache := Function.update p0.2.cache t0 (some (T', up0.1, p0.1.1, some p0.1.2)) })) := by
      unfold sendStartM rootFSMultiBucketAuth hmTargetM regSessOptMultiBucket
      simp [T', ik0, σ0, cOut, up0, hqep_lt, hv, hnot2, StateT.run_bind, StateT.run_get, StateT.run_set]
    rw [hrootL, hrootM, simulateQ_bind, bind_assoc, simulateQ_bind, StateT.run_bind, bind_assoc,
      simulateQ_bind, StateT.run_bind, bind_assoc]; simp only [StateT.run_pure, simulateQ_pure, pure_bind]
    refine lookup_target_step (C := C) (encT := encT) (idOf := idOf) (tblM := tblM) (tblL := tblL) htar ik0 hinv.htbl
      (kLocStep up0.1) (fun la p1 => kSideStep la up0.1 (.inr p1.1.1.2) p1.1.1.1 (some p1.1.1.2) p1.1.2 p1.2) ?_
    intro idx kD hLoc' hM' hidx_len hidx_q hbook' _ _ htbl'
    let sIdx := sIdxForged q tL t0 idx
    have hss_eq : (fsF).initSender (ks sIdx) = ssMap sIdx :=
      (hinv.ss_fresh t0 idx htar hidx_q fun R hR => by
        have hRP : R = P := sendsIn_exclusive hR hsends; subst hRP; dsimp only [vpLoc, t0]; omega).symm
    exact hfin_call up0.1 (ks sIdx) (.inr sIdx) kD (some sIdx) hLoc' hM' hbook'
      (Or.inr (Or.inr ⟨t0, idx, hidx_q, le_rfl, hhe, htar, hsends, fun _ => rfl, by simp [hss_eq, sIdx], rfl⟩))
      { htbl' with
        cache_off := fun t1 h1 => by
          have hne : t1 ≠ t0 := fun heq => by rw [heq, htar] at h1; cases h1
          simpa [Function.update_of_ne hne] using htbl'.cache_off t1 h1
        cache_on := fun t1 h1 => by
          by_cases heq : t1 = t0
          · subst heq; exact Or.inr ⟨T', up0.1, kD, idx, hidx_len, by simp [sIdx], by simp [sIdx]⟩
          · simpa [Function.update_of_ne heq] using htbl'.cache_on t1 h1 }
  · have hoff := Bool.eq_false_iff.mpr htar
    have htbl_mono := hookTableInv_mono_rem (Nat.le_succ rem') hinv.htbl
    let goalCoins := LeAdd
      (simulateQ (keySlotFixedImpl ks)
        ((rootLocalForgedSlot (rootPRNG C.F encPt) (sIdxForged q tL) 1 qep
          (mSessMain q qep tL) tL par t0 false ik0 σ0).run esLoc.h) >>= fun r0 => kLocStep r0.1.1 (r0.1.2, r0.2))
      ((simulateQ (pubIF false) ((sStartM vpM t0 vpLoc.γ vpLoc.root c0).run esM.h)).run (fun _ => false, tblM) >>=
        fun p1 => (simulateQ (pubIF false) ((sStepM false s₁M P m p1.1.1).run p1.1.2)).run p1.2 >>= sPostM false esM s₁M P m k)
      ((simulateQ (pubIF true) ((sStartM vpM t0 vpLoc.γ vpLoc.root c0).run esM.h)).run (fun _ => false, tblL) >>=
        fun p1 => (simulateQ (pubIF true) ((sStepM true s₁M P m p1.1.1).run p1.1.2)).run p1.2 >>= sPostM true esM s₁M P m k)
    change goalCoins
    have hpure_off :
        (rootLocalForgedSlot (rootPRNG C.F encPt) (sIdxForged q tL) 1 qep
          (mSessMain q qep tL) tL par t0 false ik0 σ0).run esLoc.h = pure (up0, esLoc.h) →
        (sStartM vpM t0 vpLoc.γ vpLoc.root c0).run esM.h =
          pure ({ vpM with tcur := t0, γ := cOut.1, curCkaMsg := some T',
                           root := up0.1, vS := some (.inl ((fsF).initSender up0.2)) },
                { esM.h with cache := Function.update esM.h.cache t0 (some (T', up0.1, up0.2, none)) }) →
        goalCoins := fun hL hM => by
      dsimp only [goalCoins]; rw [hL, hM]; simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      exact hoff_fin hoff up0.1 up0.2 esLoc.h esM.h rfl htbl_mono
    by_cases hqep : qep + 1 < t0
    · exact hpure_off (by unfold rootLocalForgedSlot rootLocalSlot; simp [hqep, StateT.run_pure, up0])
        (by unfold sendStartM rootFSMultiBucketAuth regSessOptMultiBucket; simp [T', ik0, σ0, cOut, up0, hqep, StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind])
    · have hqep_dec := decide_eq_false hqep
      have hvF : validGuessBucketParAuth 1 tL par t0 = false := by
        unfold isTargetEp at hoff; simp [ht0_pos, hqep] at hoff; exact hoff
      by_cases hisH : (tL.isSome && decide (t0 = healEpoch tL)) = true
      · have hisH_beq : (tL.isSome && (t0 == healEpoch tL)) = true := by simpa using hisH
        have hrootL_h : (rootLocalForgedSlot (rootPRNG C.F encPt) (sIdxForged q tL) 1 qep
            (mSessMain q qep tL) tL par t0 false ik0 σ0).run esLoc.h =
            (StateT.lift (sampleT (tspec := multiSessSpec (keySlotSpec Fig8K)) Pt) >>= fun ir =>
              sampleOrSlot (mSessMain q qep tL) false (sIdxForged q tL t0 0) >>= fun kSample =>
              pure (((rootPRNG C.F encPt).up σ0 ir).1, kSample)).run esLoc.h := by
          unfold rootLocalForgedSlot rootLocalSlot
          simp only [hqep_dec, hvF, Bool.and_false, hisH, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        have hrootM_h : (sStartM vpM t0 vpLoc.γ vpLoc.root c0).run esM.h =
            ((StateT.lift (sampleT (tspec := FSMultiSpec Fig8SS Fig8RS Pt (Pl ℓ) Fig8E) Pt) :
              _root_.CryptoGames.SM.Engine.HM _ _ Pt).run esM.h >>= fun pIr =>
              ((StateT.lift (sampleT (tspec := FSMultiSpec Fig8SS Fig8RS Pt (Pl ℓ) Fig8E) Fig8K) :
                _root_.CryptoGames.SM.Engine.HM _ _ Fig8K).run pIr.2 >>= fun pK =>
                pure ({ vpM with tcur := t0, γ := cOut.1, curCkaMsg := some T',
                                 root := ((rootPRNG C.F encPt).up σ0 pIr.1).1, vS := some (.inl ((fsF).initSender pK.1)) },
                      { pK.2 with cache := Function.update pK.2.cache t0 (some (T', ((rootPRNG C.F encPt).up σ0 pIr.1).1, pK.1, none)) }))) := by
          unfold sendStartM rootFSMultiBucketAuth regSessOptMultiBucket
          simp [T', σ0, cOut, hqep, hvF, hisH_beq, StateT.run_bind, StateT.run_get, StateT.run_set, bind_assoc]
        dsimp only [goalCoins]
        rw [hrootL_h, hrootM_h, StateT.run_bind, simulateQ_bind, simulateQ_bind, StateT.run_bind,
          simulateQ_bind, StateT.run_bind, run_sampleT_fixedF,
          run_sampleT_inl_gen (pubIF false) (pubFsMultiImpl_inl_run _),
          run_sampleT_inl_gen (pubIF true) (pubFsMultiImpl_inl_run _)]
        simp only [bind_assoc, pure_bind]
        refine leAdd_bind ($ᵗ Pt : ProbComp Pt) fun ir _ => ?_
        rw [StateT.run_bind, simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind,
          sampleOrSlot_false_run, run_sampleT_inl_gen (pubIF false) (pubFsMultiImpl_inl_run _),
          run_sampleT_inl_gen (pubIF true) (pubFsMultiImpl_inl_run _)]
        simp only [bind_assoc, pure_bind]
        refine leAdd_bind ($ᵗ Fig8K : ProbComp Fig8K) fun kSample _ => ?_
        simp only [StateT.run_pure, simulateQ_pure, pure_bind]
        exact hoff_fin hoff ((rootPRNG C.F encPt).up σ0 ir).1 kSample esLoc.h esM.h rfl htbl_mono
      · have hisHF := Bool.eq_false_iff.mpr hisH
        have hisH_beqF : (tL.isSome && (t0 == healEpoch tL)) = false := by simpa using hisHF
        by_cases htlt : t0 < healEpoch tL
        · exact hpure_off
            (by unfold rootLocalForgedSlot rootLocalSlot
                simp only [hqep_dec, hisHF, decide_eq_true htlt, Bool.false_or, Bool.not_true,
                  Bool.false_eq_true, ↓reduceIte, StateT.run_pure]; rfl)
            (by unfold sendStartM rootFSMultiBucketAuth regSessOptMultiBucket
                simp [T', ik0, σ0, cOut, up0, hqep, hvF, hisH_beqF, htlt, StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind])
        · have hrootL_off : (rootLocalForgedSlot (rootPRNG C.F encPt) (sIdxForged q tL) 1 qep
              (mSessMain q qep tL) tL par t0 false ik0 σ0).run esLoc.h =
              ((lookupLocalForgedSlotF (sIdxForged q tL) (mSessMain q qep tL) false t0 ik0).run esLoc.h >>=
                fun p0 => pure ((up0.1, p0.1), p0.2)) := by
            unfold rootLocalForgedSlot rootLocalSlot lookupLocalForgedSlotF
            simp only [hqep_dec, hvF, Bool.and_false, hisHF, decide_eq_false htlt, Bool.false_or, Bool.not_false,
              Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure]; rfl
          have hrootM_off : (sStartM vpM t0 vpLoc.γ vpLoc.root c0).run esM.h =
              ((lookupMultiBucketF (SS := Fig8SS) (RS := Fig8RS) (M := Pl ℓ) t0 ik0).run esM.h >>= fun p0 =>
                pure ({ vpM with tcur := t0, γ := cOut.1, curCkaMsg := some T', root := up0.1, vS := some (.inl ((fsF).initSender p0.1)) },
                      { p0.2 with cache := Function.update p0.2.cache t0 (some (T', up0.1, p0.1, none)) })) := by
            unfold sendStartM rootFSMultiBucketAuth regSessOptMultiBucket
            simp [T', ik0, σ0, cOut, up0, hqep, hvF, hisH_beqF, htlt, StateT.run_bind, StateT.run_get, StateT.run_set]
          dsimp only [goalCoins]
          rw [hrootL_off, hrootM_off, simulateQ_bind, bind_assoc, simulateQ_bind, StateT.run_bind, bind_assoc,
            simulateQ_bind, StateT.run_bind, bind_assoc]; simp only [StateT.run_pure, simulateQ_pure, pure_bind]
          refine lookup_off_step (C := C) (encT := encT) (idOf := idOf) (tblM := tblM) (tblL := tblL) hoff ik0 htbl_mono
            (kLocStep up0.1) (fun la p1 => kSideStep la up0.1 (.inl ((fsF).initSender p1.1.1)) p1.1.1 none p1.1.2 p1.2) ?_
          intro kVal hLoc' hM' hbook' _ _ htbl'
          exact hoff_fin hoff up0.1 kVal hLoc' hM' hbook' htbl'

private theorem step_corrupt_forged (hinv : PInv (rem' + 1) tL par ks ssMap rsMap esLoc esM tblM tblL)
    (P : Party) (k : Option (PartyState (Fig8Γ Pt) Pt Fig8Sig Fig8SS Fig8RS) → Fig8Adv Pt ℓ)
    (ih : FIH' rem' k) :
    LeAdd (rLocF (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inr P))) >>= k) esLoc none)
      (rSideF false (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inr P))) >>= k) esM none tblM)
      (rSideF true (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inr P))) >>= k) esM none tblL) := by
  have hwinM : esM.g.win = false := (eraseSt_win hinv.ctx_eq).trans hinv.not_win
  have hcorrM : esM.g.corrAllowed P = esLoc.g.corrAllowed P := eraseSt_corrAllowed hinv.ctx_eq P
  have hepM : esM.g.epoch = esLoc.g.epoch := eraseSt_epoch hinv.ctx_eq
  have hvp := hinv.vp_align P
  rw [rLocF_step_bind, rSideF_step_bind, rSideF_step_bind]
  have hS_step : (iLocF (.inr (.inr P))).run (esLoc, none) =
      if !(esLoc.g.corrAllowed P) then pure (none, (esLoc, none))
      else ((hkLocF).reveal esLoc.g P (esLoc.g.st P)).run esLoc.h >>= fun ⟨res, h'⟩ =>
        match res with
        | none => pure (none, ({ esLoc with h := h', abort := true }, none))
        | some stOut => pure (some stOut, ({ esLoc with g := esLoc.g.afterCorr P, h := h' }, none)) := by
    simp only [implLocalForgedSlot, implLocalSlot, QueryImpl.add_apply_inr, hinv.not_abort.1, hinv.not_win,
      Bool.or_self, Bool.false_or, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_pure]
    · simp only [StateT.run_bind, StateT.run_lift, pure_bind, bind_assoc]
      congr 1; funext ⟨res, _⟩; cases res <;> rfl
  have hM_step : ∀ la : Bool, (iMF la (.inr (.inr P))).run (esM, none) =
      if !(esLoc.g.corrAllowed P) then pure (none, (esM, none))
      else ((hkMF la).reveal esM.g P (esM.g.st P)).run esM.h >>= fun ⟨res, h'⟩ =>
        match res with
        | none => pure (none, ({ esM with h := h', abort := true }, none))
        | some stOut => pure (some stOut, ({ esM with g := esM.g.afterCorr P, h := h' }, none)) := fun _ => by
    simp only [implFSMultiBucketAuth, QueryImpl.add_apply_inr, hinv.not_abort.2, hwinM,
      Bool.or_self, Bool.false_or, hcorrM, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_pure]
    · simp only [StateT.run_bind, StateT.run_lift, pure_bind, bind_assoc]
      congr 1; funext ⟨res, _⟩; cases res <;> rfl
  rw [hS_step, hM_step false, hM_step true]
  cases hca : esLoc.g.corrAllowed P with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]
    exact ih none (forgedPhase1Inv_mono_rem (Nat.le_succ rem') hinv)
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hguard : (!(esLoc.g.st P).tcur < healEpoch tL ||
        !(max (esLoc.g.epoch .A) (esLoc.g.epoch .B) < healEpoch tL)) = true
    · have hguardM : (!(esM.g.st P).tcur < healEpoch tL ||
          !(max (esM.g.epoch .A) (esM.g.epoch .B) < healEpoch tL)) = true := by simpa [hvp.tcur_eq, hepM] using hguard
      have hrevL : ((hkLocF).reveal esLoc.g P (esLoc.g.st P)).run esLoc.h = pure (none, esLoc.h) := by
        dsimp only [hooksLocalForgedSlot, hooksLocalSlot]; simp only [hguard, ↓reduceIte, StateT.run_pure]
      have hrevM : ∀ la : Bool, ((hkMF la).reveal esM.g P (esM.g.st P)).run esM.h = pure (none, esM.h) := fun _ => by
        dsimp only [hooksFSMultiBucketAuth]; simp only [Bool.not_false, Bool.true_and, hguardM, ↓reduceIte, StateT.run_pure]
      rw [hrevL, hrevM false, hrevM true]; simp only [pure_bind, simulateQ_pure, StateT.run_pure]
      exact exit_halted_forged (k none) { esLoc with abort := true } { esM with abort := true }
        { esM with abort := true } none none tblM tblL (by simp) rfl hinv.ctx_eq
    · have hguardF := Bool.eq_false_iff.mpr hguard
      have htcur_lt : (esLoc.g.st P).tcur < healEpoch tL := by simpa using (Bool.or_eq_false_iff.mp hguardF).1
      have hguardMF : (!(esM.g.st P).tcur < healEpoch tL ||
          !(max (esM.g.epoch .A) (esM.g.epoch .B) < healEpoch tL)) = false := by simpa [hvp.tcur_eq, hepM] using hguardF
      have hrp_eq : realParty (esM.g.st P) (esM.g.st P).γ (esM.g.st P).root (esLoc.g.st P).vS (esLoc.g.st P).vR =
          realParty (esLoc.g.st P) (esLoc.g.st P).γ (esLoc.g.st P).root (esLoc.g.st P).vS (esLoc.g.st P).vR := by
        unfold realParty; simp [hvp.id_loc, hvp.id_m, hvp.γ_eq, hvp.root_eq, hvp.cka_eq, hvp.tcur_eq]
      let stOut := realParty (esLoc.g.st P) (esLoc.g.st P).γ (esLoc.g.st P).root (esLoc.g.st P).vS (esLoc.g.st P).vR
      have hrevL : ((hkLocF).reveal esLoc.g P (esLoc.g.st P)).run esLoc.h = pure (some stOut, esLoc.h) := by
        dsimp only [hooksLocalForgedSlot, hooksLocalSlot]; simp only [hguardF, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, stOut]
      have hvR_inl : ∀ t, (esM.g.st P).vR t = ((esLoc.g.st P).vR t).map Sum.inl := fun t => by
        by_cases hgt : (esLoc.g.st P).tcur < t
        · simp [(hvp.vR_gt t hgt).1, (hvp.vR_gt t hgt).2]
        · rcases hvp.vR_align t with ⟨h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, _, hhe_le, _⟩ <;> [simp [h1, h2]; simp [h1, h2]; omega]
      have hrevM : ∀ la : Bool, ((hkMF la).reveal esM.g P (esM.g.st P)).run esM.h = pure (some stOut, esM.h) := fun _ => by
        dsimp only [hooksFSMultiBucketAuth]
        simp only [Bool.not_false, Bool.true_and, hguardMF, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
        refine Eq.trans (congrArg (· >>= _) (show _ = pure (some (esLoc.g.st P).vS, esM.h) from by
          rcases hvp.vS_align with ⟨h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, _, _, _, hhe_le, _⟩ <;> [simp [h1, h2]; simp [h1, h2]; omega])) ?_
        simp only [pure_bind]
        rw [ite_eq_right (by
          rw [Bool.not_eq_true, List.any_eq_false]; intro t _
          rw [hvR_inl t]; cases (esLoc.g.st P).vR t <;> simp)]
        simp only [StateT.run_pure, stOut, ← hrp_eq]
        refine congrArg (fun vR' => pure (some (realParty (esM.g.st P) (esM.g.st P).γ (esM.g.st P).root (esLoc.g.st P).vS vR'), esM.h)) ?_
        funext t; by_cases hlt : t < q + 1
        · simp only [hlt, ↓reduceIte, hvR_inl t]; cases (esLoc.g.st P).vR t <;> rfl
        · simp only [hlt, ↓reduceIte]; exact ((hvp.vR_gt t (by have := hvp.tcur_rem; omega)).1).symm
      rw [hrevL, hrevM false, hrevM true]; simp only [pure_bind, simulateQ_pure, StateT.run_pure]
      have hloc_ep' : LocEpochInv (esLoc.g.afterCorr P) := ⟨fun Q => hinv.loc_epoch.1 Q, fun r hr => hinv.loc_epoch.2 r hr⟩
      have htL_wit : ∀ cur, (esLoc.g.afterCorr P).tL = some cur → ∃ lk ∈ (esLoc.g.afterCorr P).leaks, cur = lk := fun cur hcur => by
        simp only [GameState.afterCorr, GameState.leak, Option.some.injEq] at hcur ⊢
        exact ⟨cur, List.mem_cons.mpr (Or.inl hcur.symm), rfl⟩
      cases hpl' : postLeak tL (esLoc.g.afterCorr P) with
      | true =>
        exact forgedPhase1_exit_postLeak ℓ Pt C Dh encPt encT idOf q qep tL par ks (k (some stOut)) (g₀ := esLoc.g)
          { esLoc with g := esLoc.g.afterCorr P } { esM with g := esM.g.afterCorr P } { esM with g := esM.g.afterCorr P }
          none none tblM tblL hloc_ep' hinv.not_pl hpl' (fun cur hcur => Or.inr (htL_wit cur hcur))
      | false =>
        exact ih (some stOut)
          { not_abort := hinv.not_abort, not_win := hinv.not_win, not_pl := hpl'
            ctx_eq := eraseSt_afterCorr hinv.ctx_eq P, loc_epoch := hloc_ep'
            comp_unhealed := compUnhealed_afterCorr hinv.comp_unhealed, leaks_tL := htL_wit
            vp_align := fun Q => let hv := hinv.vp_align Q; { hv with tcur_rem := by have := hv.tcur_rem; dsimp only [GameState.afterCorr, GameState.leak]; omega }
            htbl := hookTableInv_mono_rem (Nat.le_succ rem') hinv.htbl
            ss_fresh := hinv.ss_fresh, rs_fresh := hinv.rs_fresh, sess_inv := hinv.sess_inv }

private theorem vSend_forged_loc_eq (s₁Loc : LocCtx Pt ℓ) (P : Party) (vpLoc : LocVP Pt)
    (m : Pl ℓ) (r : Option (BitVec 256)) (hLoc : LocHSt Pt)
    (hid : vpLoc.id = P) (hpl₁ : postLeak tL s₁Loc = false) :
    (vSend (hkLocF) s₁Loc P vpLoc m none r).run hLoc =
      if P.sendsIn (vpLoc.tcur + 1) then
        (r.elim (StateT.lift (sampleT (tspec := multiSessSpec (keySlotSpec Fig8K)) (BitVec 256))) pure :
          ForgedSlotHM Pt Fig8Sig Fig8K Pt (BitVec 256)).run hLoc >>= fun cPair =>
          (rootLocalForgedSlot (rootPRNG C.F encPt) (sIdxForged q tL) 1 qep (mSessMain q qep tL) tL par
            (vpLoc.tcur + 1) false ((dhScheme Dh).send vpLoc.γ cPair.1).2.2 vpLoc.root).run cPair.2 >>= fun r0 =>
            (sStepL s₁Loc P m
              { vpLoc with
                tcur := vpLoc.tcur + 1, γ := ((dhScheme Dh).send vpLoc.γ cPair.1).1,
                curCkaMsg := some ((dhScheme Dh).send vpLoc.γ cPair.1).2.1, root := r0.1.1,
                vS := some ((fsF).initSender r0.1.2) }).run
              { r0.2 with loc := { r0.2.loc with
                  cache := Function.update r0.2.loc.cache (vpLoc.tcur + 1)
                    (some (((dhScheme Dh).send vpLoc.γ cPair.1).2.1, r0.1.1, r0.1.2)) } }
      else (sStepL s₁Loc P m vpLoc).run hLoc := by
  subst hid; rw [vSend_eq_bind_tail]; dsimp only [vSendStep1]; split_ifs with hs
  · dsimp only [hooksLocalForgedSlot, hooksLocalSlot]
    cases r with
    | none =>
      simp only [Option.elim, hpl₁, StateT.run_bind, StateT.run_modify, pure_bind, bind_assoc]
    | some _ =>
      simp only [Option.elim, hpl₁, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, bind_assoc]
  · simp only [pure_bind]

private theorem vSend_forged_side_eq (la : Bool) (s₁M : SideCtx Pt ℓ) (P : Party) (vpM : SideVP Pt)
    (m : Pl ℓ) (r : Option (BitVec 256)) (hM : MultiHSt Pt)
    (hid : vpM.id = P) (hplM : postLeak tL s₁M = false) :
    (vSend (hkMF la) s₁M P vpM m none r).run hM =
      if P.sendsIn (vpM.tcur + 1) then
        (r.elim (StateT.lift (sampleT (tspec := FSMultiSpec Fig8SS Fig8RS Pt (Pl ℓ) Fig8E) (BitVec 256))) pure :
          _root_.CryptoGames.SM.Engine.HM _ _ (BitVec 256)).run hM >>= fun cPair =>
          (sStartM vpM (vpM.tcur + 1) vpM.γ vpM.root cPair.1).run cPair.2 >>= fun p1 =>
            (sStepM la s₁M P m p1.1).run p1.2
      else (sStepM la s₁M P m vpM).run hM := by
  subst hid; rw [vSend_eq_bind_tail]; dsimp only [vSendStep1]; split_ifs with hs
  · dsimp only [hooksFSMultiBucketAuth, sendStartM]
    cases r with
    | none =>
      simp only [Option.elim, hplM, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]
      refine bind_congr fun _ => bind_congr fun ⟨⟨_, _, sid⟩, s1⟩ => ?_
      rcases regSessOptMultiBucket (q + 1) false tL (vpM.tcur + 1) sid s1 with ⟨_ | _, _⟩ <;> rfl
    | some _ =>
      simp only [Option.elim, hplM, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]
      refine bind_congr fun ⟨⟨_, _, sid⟩, s1⟩ => ?_
      rcases regSessOptMultiBucket (q + 1) false tL (vpM.tcur + 1) sid s1 with ⟨_ | _, _⟩ <;> rfl
  · simp only [pure_bind]

private theorem step_vSend_forged (hℓ : ℓ < 10 ^ 6)
    (hinv : PInv (rem' + 1) tL par ks ssMap rsMap esLoc esM tblM tblL)
    (P : Party) (m : Pl ℓ) (r : Option (BitVec 256)) (hshort : m.1.shortB = true)
    (k : Option (Fig8C Pt) → Fig8Adv Pt ℓ) (ih : FIH' rem' k) :
    LeAdd (rLocF (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inl (.inl (.inl (P, m, r))))))) >>= k) esLoc none)
      (rSideF false (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inl (.inl (.inl (P, m, r))))))) >>= k) esM none tblM)
      (rSideF true (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inl (.inl (.inl (P, m, r))))))) >>= k) esM none tblL) := by
  have hwinM : esM.g.win = false := (eraseSt_win hinv.ctx_eq).trans hinv.not_win
  rcases epMgmt_align (Δ := 3) (qep := qep) (P := P) (bad := r.isSome) hinv.ctx_eq with
    ⟨hepM_none, hepLoc_none⟩ | ⟨s₁M, s₁Loc, hepM, hepLoc, hctx₁, hstM1, hstLoc1, hep1_eq⟩
  · exact step_noop_forged none hinv ih
      (by simp only [implLocalForgedSlot, implLocalSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        hinv.not_abort.1, hinv.not_win, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hepLoc_none,
        StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind])
      fun _ => by simp only [implFSMultiBucketAuth, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        hinv.not_abort.2, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hepM_none,
        StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind]
  · rw [rLocF_step_bind, rSideF_step_bind, rSideF_step_bind]
    have hS : (iLocF (.inr (.inl (.inl (.inl (.inl (P, m, r))))))).run (esLoc, none) =
        (vSend (hkLocF) s₁Loc P (s₁Loc.st P) m none r).run esLoc.h >>= fun p =>
          match p.1 with
          | none => pure (none, ({ esLoc with h := p.2, abort := true }, none))
          | some (st', ct) => pure (some ct,
              ({ esLoc with g := s₁Loc.record 3 P st' ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, ct⟩ false, h := p.2 }, none)) := by
      simp only [implLocalForgedSlot, implLocalSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        hinv.not_abort.1, hinv.not_win, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hepLoc,
        StateT.run_bind, StateT.run_get, StateT.run_lift, pure_bind, bind_assoc]
      congr 1; funext ⟨res, _⟩; cases res <;> rfl
    have hM : ∀ la : Bool, (iMF la (.inr (.inl (.inl (.inl (.inl (P, m, r))))))).run (esM, none) =
        (vSend (hkMF la) s₁M P (s₁M.st P) m none r).run esM.h >>= fun p =>
          match p.1 with
          | none => pure (none, ({ esM with h := p.2, abort := true }, none))
          | some (st', ct) => pure (some ct,
              ({ esM with g := s₁M.record 3 P st' ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, ct⟩ false, h := p.2 }, none)) := fun _ => by
      simp only [implFSMultiBucketAuth, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        hinv.not_abort.2, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hepM,
        StateT.run_bind, StateT.run_get, StateT.run_lift, pure_bind, bind_assoc]
      congr 1; funext ⟨res, _⟩; cases res <;> rfl
    rw [hS, hM false, hM true, simulateQ_bind, bind_assoc, simulateQ_bind, StateT.run_bind, bind_assoc,
      simulateQ_bind, StateT.run_bind, bind_assoc]
    have hS_post : ∀ p, (simulateQ (keySlotFixedImpl ks) (match p.1 with
          | none => pure (none, ({ esLoc with h := p.2, abort := true }, none))
          | some (st', ct) => pure (some ct, ({ esLoc with g := s₁Loc.record 3 P st' ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, ct⟩ false, h := p.2 }, none))) >>=
          fun y => rLocF (k y.1) y.2.1 y.2.2) = sPostL esLoc s₁Loc P m k p := fun ⟨res, _⟩ => by
      rcases res with _ | ⟨_, _⟩ <;> simp only [sendPostLoc, simulateQ_pure, pure_bind]
    have hM_post : ∀ la q0, ((simulateQ (pubIF la) (match q0.1.1 with
          | none => pure (none, ({ esM with h := q0.1.2, abort := true }, none))
          | some (st', ct) => pure (some ct, ({ esM with g := s₁M.record 3 P st' ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, ct⟩ false, h := q0.1.2 }, none)))).run q0.2 >>=
          fun a => sCont la (k a.1.1) a.1.2.1 a.1.2.2 a.2) = sPostM la esM s₁M P m k q0 := fun _ ⟨⟨res, _⟩, _⟩ => by
      rcases res with _ | ⟨_, _⟩ <;> simp [sendPostSide]
    refine (congr (congr (congrArg LeAdd (bind_congr hS_post)) (bind_congr (hM_post false)))
      (bind_congr (hM_post true))).mpr ?_
    cases hpl₁ : postLeak tL s₁Loc with
    | true =>
      apply leAdd_of_lhs_zero
      refine _root_.CryptoGames.SM.Construction.AuthL11.evalDist_bind_eq_zero _ _ fun ⟨res, h'⟩ hz => ?_
      have hZeroDead : ∀ oa (g : LocCtx Pt ℓ) ab,
          (ab = true ∨ postLeak tL g = true) →
          BucketFSAuthBridgeForgedAux.LocDeadForged tL { g, h := h'.loc, abort := ab } none →
          𝒟[rLocF oa { g, h := h', abort := ab } none] {true} = 0 := fun oa g ab hcond hdead => by
        dsimp only [runLocForged]
        erw [forgedSlot_fixed_eq_localGen_of_halted_or_postLeak (dhScheme Dh) (rootPRNG C.F encPt) (fsF)
          (sIdxForged q tL) ks 1 qep (mSessMain q qep tL) tL par oa { g, h := h', abort := ab } none
          (hcond.elim (fun ha => Or.inl (by simp [ha])) Or.inr)]
        exact evalDist_locForged_eq_zero_of_dead
          (hooksLocalBucketAuthForgedHdr (dhScheme Dh) (rootPRNG C.F encPt) (fsF) 1 qep tL)
          (fun _ _ _ _ => rfl) qep maxForwardJumps tL par oa { g, h := h'.loc, abort := ab } none hdead
      cases res with
      | none => exact hZeroDead (k none) esLoc.g true (Or.inl rfl) (Or.inl rfl)
      | some sc =>
        rcases sc with ⟨st', ct⟩; dsimp only [sendPostLoc]
        let recE : Record (Pl ℓ) (Fig8C Pt) := ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, ct⟩
        rcases vSend_support_id_tcur (keySlotFixedImpl ks) (hkLocF) s₁Loc P m r esLoc.h h' st' ct
          (by rw [hstLoc1]; exact (hinv.loc_epoch.1 P).1) hz with ⟨hid', htcur', hct'⟩
        have hpl_rec : postLeak tL (s₁Loc.record 3 P st' recE false) = true := by simpa [GameState.record, postLeak] using hpl₁
        exact hZeroDead (k (some ct)) (s₁Loc.record 3 P st' recE false) esLoc.abort (Or.inr hpl_rec)
          (locDeadForged_of_postLeak (locEpochInv_send m hinv.loc_epoch hepLoc hid' htcur' hct') hinv.not_pl hpl_rec
            fun cur hcur => Or.inr (by
              simpa [GameState.record] using epMgmt_leaks_tL hinv.leaks_tL hepLoc cur
                (by simpa [GameState.record] using hcur)))
    | false =>
      have hplM : postLeak tL s₁M = false := (eraseSt_postLeak hctx₁).trans hpl₁
      have hvp := hinv.vp_align P
      rw [hstLoc1, hstM1,
        vSend_forged_loc_eq s₁Loc P (esLoc.g.st P) m r esLoc.h hvp.id_loc hpl₁,
        vSend_forged_side_eq false s₁M P (esM.g.st P) m r esM.h hvp.id_m hplM,
        vSend_forged_side_eq true s₁M P (esM.g.st P) m r esM.h hvp.id_m hplM,
        hvp.tcur_eq, hvp.γ_eq, hvp.root_eq]
      by_cases hsends : P.sendsIn ((esLoc.g.st P).tcur + 1) = true
      · simp only [hsends, ↓reduceIte]
        have hep_t0 : s₁Loc.epoch P = (esLoc.g.st P).tcur + 1 := by
          rw [hep1_eq, ← (hinv.loc_epoch.1 P).2, hsends]; simp
        have hcoins := fun c0 => vSend_start_coins_forged hℓ hinv
          P m r hshort hepLoc hctx₁ hstLoc1 hstM1 hpl₁ hsends hep_t0 k ih c0
        cases r with
        | some c0 =>
          simp only [Option.elim, StateT.run_pure, pure_bind, simulateQ_bind, StateT.run_bind, bind_assoc]
          exact hcoins c0
        | none =>
          simp only [Option.elim]
          rw [simulateQ_bind, bind_assoc, run_sampleT_fixedF, bind_assoc,
            simulateQ_bind, StateT.run_bind, bind_assoc, run_sampleT_inl_gen (pubIF false) (pubFsMultiImpl_inl_run _), bind_assoc,
            simulateQ_bind, StateT.run_bind, bind_assoc, run_sampleT_inl_gen (pubIF true) (pubFsMultiImpl_inl_run _), bind_assoc]
          simp only [pure_bind, simulateQ_bind, StateT.run_bind, bind_assoc]
          exact leAdd_bind ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) fun c0 _ => hcoins c0
      · have hsendsF := Bool.eq_false_iff.mpr hsends
        simp only [hsendsF, Bool.false_eq_true, ↓reduceIte]
        have hsends_cur := sendsIn_succ_false_imp P hsendsF
        have hep_cur : (esLoc.g.st P).tcur = s₁Loc.epoch P := by rw [hep1_eq, ← (hinv.loc_epoch.1 P).2, hsendsF]; simp
        exact fsSend_record_coupled hℓ hinv P m r hshort
          hepLoc hctx₁ hstLoc1 hstM1 hpl₁ (esLoc.g.st P) (esM.g.st P) esLoc.h esM.h
          { hvp with tcur_rem := Nat.le_trans (Nat.add_le_add_left (Nat.le_succ rem') _) hvp.tcur_rem }
          hep_cur hsends_cur le_rfl (by rw [hstLoc1]; simp only [hsendsF, Bool.false_eq_true, ↓reduceIte])
          (hookTableInv_mono_rem (Nat.le_succ rem') hinv.htbl) rfl k ih

private theorem lfWin_exit_forged {lhs rhsF : ProbComp Bool} (oa : Fig8Adv Pt ℓ)
    (esM : MultiES Pt ℓ) (hL' : MultiHSt Pt) (tblL' : ℕ → SessHSt Pt ℓ) (hlf : hL'.lfWin = true) :
    LeAdd lhs rhsF (sCont true oa { esM with h := hL', abort := true } none (fun _ => false, tblL')) :=
  leAdd_of_la_one (by
    dsimp only [sideCont]; simp only [↓reduceIte]
    exact lfWin_aborted_eq_one (hkMF true) 1 qep maxForwardJumps false tL (pubIF true)
      (fun n s => pubFsMultiImpl_inl_run _ n s) oa { esM with h := hL', abort := true }
      none (fun _ => false, tblL') rfl hlf)

private theorem step_deliver_forged (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (hinv : PInv (rem' + 1) tL par ks ssMap rsMap esLoc esM tblM tblL)
    (P : Party) (c : Fig8C Pt) (k : Option (RecvResult (Pl ℓ)) → Fig8Adv Pt ℓ) (ih : FIH' rem' k) :
    LeAdd (rLocF (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inl (.inr (P, c)))))) >>= k) esLoc none)
      (rSideF false (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inl (.inr (P, c)))))) >>= k) esM none tblM)
      (rSideF true (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inl (.inr (P, c)))))) >>= k) esM none tblL) := by
  have hwinM : esM.g.win = false := (eraseSt_win hinv.ctx_eq).trans hinv.not_win
  have hinTr_eq := eraseSt_inTransit hinv.ctx_eq P.other c
  have hchall_eq := eraseSt_chall hinv.ctx_eq
  cases hinLoc : esLoc.g.inTransit P.other c with
  | none =>
    have hinM := hinTr_eq.trans hinLoc
    exact step_noop_forged none hinv ih
      (by dsimp only [implLocalForgedSlot, implLocalSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, deliverE]
          simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_lift,
            pure_bind, hinv.not_abort.1, hinv.not_win, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinLoc])
      fun _ => by dsimp only [implFSMultiBucketAuth, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, deliverE]
                  simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_lift,
                    pure_bind, hinv.not_abort.2, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinM]
  | some r =>
    rw [rLocF_step_bind, rSideF_step_bind, rSideF_step_bind]
    have hinM := hinTr_eq.trans hinLoc
    have hr_ep : r.pos.epoch = c.1.1 :=
      (hinv.loc_epoch.2 r (List.mem_of_find?_eq_some hinLoc)).trans (congrArg (fun x : Fig8C Pt => x.1.1) (by
        have hf := List.find?_some hinLoc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hf; exact hf.2))
    let mkPost {V HS : Type} (es : EState V (Pl ℓ) (Fig8C Pt) HS)
        (p : Option (Option (V × ℕ × ℕ × Pl ℓ)) × HS) :
        Option (RecvResult (Pl ℓ)) × (EState V (Pl ℓ) (Fig8C Pt) HS × Option ℕ) := match p.1 with
      | none => (none, ({ es with h := p.2, abort := true }, none))
      | some none => (some RecvResult.rejected, ({ es with h := p.2 }, none))
      | some (some (st', t', i', m')) =>
        (some (RecvResult.accepted t' i' (if esLoc.g.chall.contains r.pos then none else some m')),
          ({ es with g := es.g.accept P st' r.pos, h := p.2 }, none))
    have hS : (iLocF (.inr (.inl (.inl (.inr (P, c)))))).run (esLoc, none) =
        (vRecv (hkLocF) esLoc.g P (esLoc.g.st P) c (some r)).run esLoc.h >>= fun p => pure (mkPost esLoc p) := by
      dsimp only [implLocalForgedSlot, implLocalSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
      simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, pure_bind, bind_assoc,
        deliverE_run_vRecv (hkLocF) (fun _ _ _ _ => rfl) maxForwardJumps tL P c esLoc r hinv.not_abort.1 hinv.not_win hinLoc]
      exact bind_congr fun ⟨res, _⟩ => by rcases res with _ | (_ | ⟨_, _, _, _⟩) <;> rfl
    have hM : ∀ la : Bool, (iMF la (.inr (.inl (.inl (.inr (P, c)))))).run (esM, none) =
        (vRecv (hkMF la) esM.g P (esM.g.st P) c (some r)).run esM.h >>= fun p => pure (mkPost esM p) := fun la => by
      dsimp only [implFSMultiBucketAuth, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
      simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, pure_bind, bind_assoc,
        deliverE_run_vRecv (hkMF la) (fun _ _ _ _ => rfl) maxForwardJumps tL P c esM r hinv.not_abort.2 hwinM hinM, hchall_eq]
      exact bind_congr fun ⟨res, _⟩ => by rcases res with _ | (_ | ⟨_, _, _, _⟩) <;> rfl
    rw [hS, hM false, hM true, simulateQ_bind, bind_assoc, simulateQ_bind, StateT.run_bind, bind_assoc,
      simulateQ_bind, StateT.run_bind, bind_assoc]; simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact vRecv_forged_coupled hD hℓ hinv P c (some r)
      (fun p => rLocF (k (mkPost esLoc p).1) (mkPost esLoc p).2.1 (mkPost esLoc p).2.2)
      (fun la x => sCont la (k (mkPost esM x.1).1) (mkPost esM x.1).2.1 (mkPost esM x.1).2.2 x.2)
      (fun hLoc' hM' tblM' tblL' => exit_halted_forged (k none)
        { esLoc with h := hLoc', abort := true } { esM with h := hM', abort := true } { esM with h := hM', abort := true }
        none none tblM' tblL' rfl rfl hinv.ctx_eq)
      (fun _ _ hL' tblL' hlf => lfWin_exit_forged (k none) esM hL' tblL' hlf)
      (fun _ _ _ _ _ hinv' => ih (some .rejected) hinv')
      (fun _ _ idxOut pmOut _ _ _ _ _ hacc _ =>
        ih (some (.accepted c.1.1 idxOut (if esLoc.g.chall.contains r.pos then none else some pmOut))) (hacc r.pos hr_ep))

private theorem step_inject_forged (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (hinv : PInv (rem' + 1) tL par ks ssMap rsMap esLoc esM tblM tblL)
    (P : Party) (c : Fig8C Pt) (k : Option (RecvResult (Pl ℓ)) → Fig8Adv Pt ℓ) (ih : FIH' rem' k) :
    LeAdd (rLocF (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inr (P, c))))) >>= k) esLoc none)
      (rSideF false (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inr (P, c))))) >>= k) esM none tblM)
      (rSideF true (liftM (OracleSpec.query (spec := Fig8Dom Pt ℓ) (.inr (.inl (.inr (P, c))))) >>= k) esM none tblL) := by
  have hwinM : esM.g.win = false := (eraseSt_win hinv.ctx_eq).trans hinv.not_win
  have hinTr_eq := eraseSt_inTransit hinv.ctx_eq P.other c
  have hsafe_eq := eraseSt_safeInj hinv.ctx_eq 3
  have htcur_eq := (hinv.vp_align P).tcur_eq
  have hhon_eq := isHonestHdr_eq_of_inv hinv.htbl c.1
  let isNF : Bool := decide (c.1.1 = (esLoc.g.st P).tcur + 1) && !isHonestHdrLocalBucket esLoc.h.loc c.1
  by_cases hguard : ((esLoc.g.inTransit P.other c).isSome || !(esLoc.g.safeInj 3)) = true
  · exact step_noop_forged none hinv ih
      (by dsimp only [implLocalForgedSlot, implLocalSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, injectE, bucketAuthCfg]
          simp only [(show 2 + 1 = 3 from rfl), StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
            StateT.run_lift, pure_bind, bind_assoc, hinv.not_abort.1, hinv.not_win, Bool.false_or, hguard,
            ↓reduceIte, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_eq_true])
      fun _ => by dsimp only [implFSMultiBucketAuth, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, injectE, bucketAuthCfg]
                  simp only [(show 2 + 1 = 3 from rfl), StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
                    StateT.run_lift, pure_bind, bind_assoc, hinv.not_abort.2, hwinM, hinTr_eq, hsafe_eq, Bool.false_or,
                    hguard, ↓reduceIte, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_eq_true]
  · rw [rLocF_step_bind, rSideF_step_bind, rSideF_step_bind]
    have hguardF := Bool.eq_false_iff.mpr hguard
    have hguardMF : ((esM.g.inTransit P.other c).isSome || !(esM.g.safeInj 3)) = false := by
      rw [hinTr_eq, hsafe_eq]; exact hguardF
    let mkPostInj {V HS : Type} (es : EState V (Pl ℓ) (Fig8C Pt) HS)
        (p : Option (Option (V × ℕ × ℕ × Pl ℓ)) × HS) := match p.1 with
      | none => (none, ({ es with h := p.2, abort := true }, none))
      | some none => (some RecvResult.rejected, ({ es with h := p.2 }, none))
      | some (some (st', t', i', m')) =>
        if qep + 1 < t' then (some RecvResult.rejected, ({ es with h := p.2 }, none))
        else if esLoc.g.trivial 3 ⟨P.other, t', i'⟩ then
          (some (RecvResult.accepted t' i' (some m')), ({ es with g := es.g.accept P st' ⟨P.other, t', i'⟩, h := p.2 }, none))
        else if lastLeakGuessAdmissible 3 tL t' then
          (some RecvResult.rejected, ({ es with g := { es.g with win := true }, h := p.2 }, if isNF then some c.1.1 else none))
        else (some RecvResult.rejected, ({ es with h := p.2 }, none))
    have hS : (iLocF (.inr (.inl (.inr (P, c))))).run (esLoc, none) =
        (vRecv (hkLocF) esLoc.g P (esLoc.g.st P) c none).run esLoc.h >>= fun p => pure (mkPostInj esLoc p) := by
      dsimp only [implLocalForgedSlot, implLocalSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
      simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, pure_bind, bind_assoc,
        injectE_run_vRecv (hkLocF) (fun _ _ _ _ => rfl) qep tL P c esLoc hinv.not_abort.1 hinv.not_win hguardF]
      refine bind_congr fun ⟨res, _⟩ => ?_; rcases res with _ | (_ | ⟨st', t', i', m'⟩)
      · simp [mkPostInj, hinv.not_win]
      · simp [mkPostInj, hinv.not_win]
      · dsimp only [mkPostInj, isNF]; split_ifs <;> simp [GameState.accept, GameState.delete, hinv.not_win, *]
    have hM : ∀ la : Bool, (iMF la (.inr (.inl (.inr (P, c))))).run (esM, none) =
        (vRecv (hkMF la) esM.g P (esM.g.st P) c none).run esM.h >>= fun p => pure (mkPostInj esM p) := fun la => by
      dsimp only [implFSMultiBucketAuth, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
      simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, pure_bind, bind_assoc,
        injectE_run_vRecv (hkMF la) (fun _ _ _ _ => rfl) qep tL P c esM hinv.not_abort.2 hwinM hguardMF, htcur_eq, hhon_eq]
      refine bind_congr fun ⟨res, _⟩ => ?_; rcases res with _ | (_ | ⟨st', t', i', m'⟩)
      · simp [mkPostInj, hwinM]
      · simp [mkPostInj, hwinM]
      · dsimp only [mkPostInj, isNF]; simp only [eraseSt_trivial hinv.ctx_eq 3 ⟨P.other, t', i'⟩]
        split_ifs <;> simp [GameState.accept, GameState.delete, *]
    rw [hS, hM false, hM true, simulateQ_bind, bind_assoc, simulateQ_bind, StateT.run_bind, bind_assoc,
      simulateQ_bind, StateT.run_bind, bind_assoc]; simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    refine vRecv_forged_coupled hD hℓ hinv P c none
      (fun p => rLocF (k (mkPostInj esLoc p).1) (mkPostInj esLoc p).2.1 (mkPostInj esLoc p).2.2)
      (fun la x => sCont la (k (mkPostInj esM x.1).1) (mkPostInj esM x.1).2.1 (mkPostInj esM x.1).2.2 x.2)
      (fun hLoc' hM' tblM' tblL' => exit_halted_forged (k none)
        { esLoc with h := hLoc', abort := true } { esM with h := hM', abort := true } { esM with h := hM', abort := true }
        none none tblM' tblL' rfl rfl hinv.ctx_eq)
      (fun _ _ hL' tblL' hlf => lfWin_exit_forged (k none) esM hL' tblL' hlf)
      (fun _ _ _ _ _ hinv' => ih (some .rejected) hinv')
      (fun stLoc' stM' idxOut pmOut _ hLoc' hM' tblM' tblL' hacc hoff_inv => by
        dsimp only [mkPostInj]
        by_cases hqep_gt : qep + 1 < c.1.1
        · have hoff : isTargetEp qep tL par c.1.1 = false := by
            by_contra htar; have hle := (isTargetEp_imp (Bool.eq_true_of_not_eq_false htar)).2.1; omega
          simp only [hqep_gt, ↓reduceIte]; exact ih (some .rejected) (hoff_inv hoff)
        · simp only [hqep_gt, ↓reduceIte]
          by_cases htriv : esLoc.g.trivial 3 ⟨P.other, c.1.1, idxOut⟩ = true
          · simp only [htriv, ↓reduceIte]
            exact ih (some (.accepted c.1.1 idxOut (some pmOut))) (hacc ⟨P.other, c.1.1, idxOut⟩ rfl)
          · simp only [Bool.eq_false_iff.mpr htriv, Bool.false_eq_true, ↓reduceIte]
            by_cases hadm : lastLeakGuessAdmissible 3 tL c.1.1 = true
            · simp only [hadm, ↓reduceIte]
              exact exit_halted_forged (k (some .rejected))
                { esLoc with g := { esLoc.g with win := true }, h := hLoc' }
                { esM with g := { esM.g with win := true }, h := hM' }
                { esM with g := { esM.g with win := true }, h := hM' }
                (if isNF then some c.1.1 else none) (if isNF then some c.1.1 else none)
                tblM' tblL' (by simp) (hinv.not_abort.2.trans hinv.not_abort.1.symm) (eraseSt_win_true hinv.ctx_eq)
            · have hadmF := Bool.eq_false_iff.mpr hadm
              have hoff : isTargetEp qep tL par c.1.1 = false := by
                by_contra htar; have hlga := (isTargetEp_imp (Bool.eq_true_of_not_eq_false htar)).2.2.2.2.1
                rw [hadmF] at hlga; cases hlga
              simp only [hadmF, Bool.false_eq_true, ↓reduceIte]; exact ih (some .rejected) (hoff_inv hoff))

private theorem forgedPhase1_sim (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (oa : Fig8Adv Pt ℓ) {rem : ℕ} (hq : _root_.CryptoGames.SM.MakesAtMostQueries oa rem)
    (hsh : _root_.CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed.SendMsgsOk
      (fun m : Pl ℓ => atomicShortPubB m.1) oa)
    (hinv : PInv rem tL par ks ssMap rsMap esLoc esM tblM tblL) :
    LeAdd (rLocF oa esLoc none) (rSideF false oa esM none tblM) (rSideF true oa esM none tblL) := by
  induction oa using OracleComp.inductionOn generalizing rem ssMap rsMap esLoc esM tblM tblL with
  | pure _ =>
    have hlf : esM.h.lfWin = false := hinv.htbl.not_lfWin
    unfold runLocForged runSideForged LeAdd
    simp [simulateQ_pure, StateT.run_pure, mainParOut, hlf]
  | query_bind qy k ih =>
    unfold _root_.CryptoGames.SM.MakesAtMostQueries at hq
    unfold _root_.CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed.SendMsgsOk at hsh
    rw [isQueryBoundP_query_bind_iff] at hq hsh
    have hbad0 : _root_.CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed.badSendMsg
        (fun m : Pl ℓ => atomicShortPubB m.1) qy = false :=
      hsh.1.elim Bool.eq_false_iff.mpr fun h0 => absurd h0 (Nat.not_lt_zero _)
    have hsh_k : ∀ u, _root_.CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed.SendMsgsOk
        (fun m : Pl ℓ => atomicShortPubB m.1) (k u) := fun u => by
      unfold _root_.CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed.SendMsgsOk
      simpa [hbad0] using hsh.2 u
    rcases qy with n | sm_q
    · have hq_k : ∀ u, _root_.CryptoGames.SM.MakesAtMostQueries (k u) rem := fun u => by
        unfold _root_.CryptoGames.SM.MakesAtMostQueries; simpa using hq.2 u
      rw [rLocF_step_bind, rSideF_step_bind, rSideF_step_bind]
      have hLoc_inl : simulateQ (keySlotFixedImpl ks) ((iLocF (.inl n)).run (esLoc, none)) =
          ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) >>= fun u => pure (u, (esLoc, none))) := by
        dsimp only [implLocalForgedSlot, implLocalSlot, QueryImpl.add_apply_inl, StateT.run_lift]
        simp only [simulateQ_bind, simulateQ_pure, keySlotFixedImpl]; rfl
      have hM_inl : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ),
          (simulateQ (pubIF la) ((iMF la (.inl n)).run (esM, none))).run (fun _ => false, tbl) =
          ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) >>= fun u =>
            pure ((u, (esM, none)), (fun _ => false, tbl))) := fun la tbl => by
        dsimp only [implFSMultiBucketAuth, QueryImpl.add_apply_inl, StateT.run_lift]
        simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]; rfl
      rw [hLoc_inl, hM_inl false tblM, hM_inl true tblL, bind_assoc, bind_assoc, bind_assoc]
      exact leAdd_bind (liftM (OracleSpec.query (spec := unifSpec) n)) fun u _ => ih u (hq_k u) (hsh_k u) hinv
    · have hpos : 0 < rem := hq.1.resolve_left (by simp)
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hq_k : ∀ u, _root_.CryptoGames.SM.MakesAtMostQueries (k u) rem' := fun u => by
        unfold _root_.CryptoGames.SM.MakesAtMostQueries; simpa using hq.2 u
      rcases sm_q with ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
      · have hshort : m.1.shortB = true := by
          simp only [_root_.CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed.badSendMsg,
            Bool.not_eq_false'] at hbad0
          exact atomicShortPubB_imp_shortB hbad0
        exact step_vSend_forged hℓ hinv P m r hshort k (fun u => ih u (hq_k u) (hsh_k u))
      · exact step_noop_forged none hinv (fun u => ih u (hq_k u) (hsh_k u))
          (by simp only [implLocalForgedSlot, implLocalSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_pure])
          fun _ => by simp only [implFSMultiBucketAuth, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_pure]
      · exact step_deliver_forged hD hℓ hinv P c k (fun u => ih u (hq_k u) (hsh_k u))
      · exact step_inject_forged hD hℓ hinv P c k (fun u => ih u (hq_k u) (hsh_k u))
      · exact step_corrupt_forged hinv P k (fun u => ih u (hq_k u) (hsh_k u))

private def locCont (oa : Fig8Adv Pt ℓ) (es : SlotES Pt ℓ) (we : Option ℕ) : ProbComp Bool :=
  rLocF oa es we

attribute [local irreducible] locCont sideCont in
private theorem localAuthBucketForgedHdrSlot_leAdd_pubFs (hD : ∀ k x, C.D k (C.E k x) = x)
    (lam : Pt) (hℓ : ℓ < 10 ^ 6) (A : Fig8Adv Pt ℓ)
    (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hsh : CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed.SendMsgsOk
      (fun m : Pl ℓ => atomicShortPubB m.1) A) (bs : ℕ → Bool) :
    let side := fun (la : Bool) =>
      Prod.fst <$> (simulateQ (pubIF la)
        (redFSAuthMultiBucket (q + 1) (dhScheme Dh) (rootPRNG C.F encPt) (fsF) lam 1 qep false la tL par A)).run
        (fun _ => false, fun i => hInit (bs i) (.seed (ks i)))
    LeAdd
      (simulateQ (keySlotFixedImpl ks)
        (localAuthBucketForgedSlot (dhScheme Dh) (rootPRNG C.F encPt) (fsF) lam
          (sIdxForged q tL) 1 qep (mSessMain q qep tL) tL par A))
      (side false) (side true) := by
  intro side
  let tbl0 : ℕ → SessHSt Pt ℓ := fun i => hInit (bs i) (.seed (ks i))
  let mkG {V : Type} (vA vB : V) : GameState V (Pl ℓ) (Fig8C Pt) :=
    { st := fun P => match P with | .A => vA | .B => vB, b := false }
  have hInitL : simulateQ (keySlotFixedImpl ks)
        (localAuthBucketForgedSlot (dhScheme Dh) (rootPRNG C.F encPt) (fsF) lam
          (sIdxForged q tL) 1 qep (mSessMain q qep tL) tL par A) =
      (($ᵗ _) >>= fun kr => ($ᵗ _) >>= fun kc =>
        simulateQ (keySlotFixedImpl ks)
          ((rootLocalForgedSlot (rootPRNG C.F encPt) (sIdxForged q tL) 1 qep (mSessMain q qep tL) tL par 0 false lam
            ((rootPRNG C.F encPt).init kr)).run {}) >>= fun ⟨⟨σ, k0⟩, h0⟩ =>
          let ps := mkParties ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc) σ ((fsF).initSender k0) ((fsF).initReceiver k0)
          locCont (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf)
            (ℓ := ℓ) (q := q) (qep := qep) (tL := tL) (par := par) (ks := ks) A
            { g := mkG ps.1 ps.2, h := h0, abort := false } none) := by
    unfold localAuthBucketForgedSlot localAuthBucketSlot initLocalSlot locCont runLocForged
    simp only [StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure, run_sampleT_fixedF, bind_assoc, pure_bind]
    refine bind_congr fun _ => bind_congr fun _ => bind_congr fun ⟨⟨_, _⟩, _⟩ =>
      bind_congr fun ⟨_, _, we⟩ => by cases we <;> rfl
  have hInitM : ∀ la : Bool, side la =
      (($ᵗ _) >>= fun kr => ($ᵗ _) >>= fun kc =>
        (simulateQ (pubIF la) ((rootFSMultiBucketAuth (rootPRNG C.F encPt) 1 qep tL par 0 false lam
            ((rootPRNG C.F encPt).init kr)).run {})).run (fun _ => false, tbl0) >>= fun ⟨⟨⟨σ, k0, _⟩, h0⟩, pSt⟩ =>
          let ps := mkParties ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc) σ
            (Sum.inl ((fsF).initSender k0) : Fig8SS ⊕ ℕ) (Sum.inl ((fsF).initReceiver k0) : Fig8RS ⊕ ℕ)
          sCont la A { g := mkG ps.1 ps.2, h := h0, abort := false } none pSt) := fun la => by
    unfold side redFSAuthMultiBucket initFSMultiBucketAuth sideCont
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
      simulateQ_bind, run_sampleT_inl_gen (pubIF la) (pubFsMultiImpl_inl_run _),
      bind_assoc, pure_bind, map_bind]
    refine bind_congr fun _ => bind_congr fun _ => bind_congr fun ⟨⟨⟨_, _, _⟩, _⟩, _⟩ => ?_
    cases la
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact bind_congr fun ⟨⟨_, _, we⟩, _⟩ => by cases we <;> rfl
    · rfl
  rw [hInitL, hInitM false, hInitM true]
  refine leAdd_bind ($ᵗ _) fun kr _ => leAdd_bind ($ᵗ _) fun kc _ => ?_
  let up0 := (rootPRNG C.F encPt).up ((rootPRNG C.F encPt).init kr) lam
  cases tL with
  | some l =>
    have hvF : validGuessBucketParAuth 1 (some l) par 0 = false := by simp [validGuessBucketParAuth, lastLeakGuessAdmissible, healedBy]
    have hrootL : (rootLocalForgedSlot (T := Pt) (rootPRNG C.F encPt) (sIdxForged q (some l)) 1 qep
        (mSessMain q qep (some l)) (some l) par 0 false lam ((rootPRNG C.F encPt).init kr)).run {} = pure (up0, {}) := by
      unfold rootLocalForgedSlot rootLocalSlot; simp [healEpoch, up0]
    have hrootM : (rootFSMultiBucketAuth (rootPRNG C.F encPt) 1 qep (some l) par 0 false lam
        ((rootPRNG C.F encPt).init kr) : _root_.CryptoGames.SM.Engine.HM
          (FSMultiSpec Fig8SS Fig8RS Pt (Pl ℓ) Fig8E) (MultiHSt Pt) (Fig8Sig × Fig8K × Option Pt)).run {} =
        pure ((up0.1, up0.2, none), {}) := by
      unfold rootFSMultiBucketAuth; simp [healEpoch, hvF, up0]
    rw [hrootL, hrootM]; simp only [simulateQ_pure, StateT.run_pure, pure_bind, sCont_eq_rSideF]; unfold locCont
    exact forgedPhase1_sim hD hℓ A hq hsh
      (mkParties_forgedPhase1Inv C encT idOf ℓ q qep (some l) par ks bs ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc)
        up0.1 up0.2 {} {} rfl (hookTableInv_empty Pt q qep (some l) par ks))
  | none =>
    have hrootL : (rootLocalForgedSlot (T := Pt) (rootPRNG C.F encPt) (sIdxForged q none) 1 qep
        (mSessMain q qep none) none par 0 false lam ((rootPRNG C.F encPt).init kr)).run {} =
        ((lookupLocalForgedSlotF (T := Pt) (sIdxForged q none) (mSessMain q qep none) false 0 lam).run {} >>=
          fun p => pure ((up0.1, p.1), p.2)) := by
      dsimp only [rootLocalForgedSlot, rootLocalSlot, lookupLocalForgedSlotF, healEpoch, up0]
      simp only [Bool.false_or, Nat.not_lt_zero, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false]; rfl
    have hrootM0 : (rootFSMultiBucketAuth (rootPRNG C.F encPt) 1 qep none par 0 false lam
        ((rootPRNG C.F encPt).init kr) : _root_.CryptoGames.SM.Engine.HM
          (FSMultiSpec Fig8SS Fig8RS Pt (Pl ℓ) Fig8E) (MultiHSt Pt) (Fig8Sig × Fig8K × Option Pt)).run {} =
        ((lookupMultiBucketF (SS := Fig8SS) (RS := Fig8RS) (M := Pl ℓ) 0 lam).run {} >>=
          fun p => pure ((up0.1, p.1, if validGuessBucketParAuth 1 none par 0 then some lam else none), p.2)) := by
      unfold rootFSMultiBucketAuth; by_cases hv0 : validGuessBucketParAuth 1 none par 0 = true
      · simp [hv0, healEpoch, up0]
      · simp [Bool.eq_false_iff.mpr hv0, healEpoch, up0]
    rw [hrootL, hrootM0, simulateQ_bind, bind_assoc, simulateQ_bind, StateT.run_bind, bind_assoc,
      simulateQ_bind, StateT.run_bind, bind_assoc]; simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    let kL : Fig8K × LocHSt Pt → ProbComp Bool := fun p =>
      let ps := mkParties ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc) up0.1
        ((fsF).initSender p.1) ((fsF).initReceiver p.1)
      locCont (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf)
        (ℓ := ℓ) (q := q) (qep := qep) (tL := none) (par := par) (ks := ks) A
        { g := mkG ps.1 ps.2, h := p.2, abort := false } none
    let kS : Bool → (Fig8K × MultiHSt Pt) × PubSt Pt ℓ → ProbComp Bool := fun la p =>
      let ps := mkParties ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc) up0.1
        (Sum.inl ((fsF).initSender p.1.1) : Fig8SS ⊕ ℕ) (Sum.inl ((fsF).initReceiver p.1.1) : Fig8RS ⊕ ℕ)
      sideCont (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf)
        (ℓ := ℓ) (q := q) (qep := qep) (tL := none) (par := par) la A
        { g := mkG ps.1 ps.2, h := p.1.2, abort := false } none p.2
    refine lookup_off_step (C := C) (encT := encT) (idOf := idOf) (tblM := tbl0) (tblL := tbl0)
      (isTargetEp_zero qep none par) lam (hookTableInv_empty Pt q qep none par ks) kL kS ?_
    intro kVal hLoc' hM' hbook _ _ htbl'
    dsimp only [kL, kS]; unfold locCont; rw [sCont_eq_rSideF, sCont_eq_rSideF]
    exact forgedPhase1_sim hD hℓ A hq hsh
      (mkParties_forgedPhase1Inv C encT idOf ℓ q qep none par ks bs ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc)
        up0.1 kVal hLoc' hM' hbook htbl')

end ForgedCoupling

/-! ### 3. Top-Level Assembly -/

public theorem localAuthBucketForgedHdrPar_le_multiSessRealWinProb
    (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes)
    (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (idOf : Party → IdentityKey) (lam : Pt)
    (hℓ : ℓ < 10 ^ 6) (q B0 qep : ℕ)
    (hB0 : B0 = (q + 1) * (maxForwardJumps + 1))
    (tL : Option ℕ) (par : Bool)
    (A : OracleComp (unifSpec + CryptoGames.SM.spec (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) Bool)
    (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hsh : CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed.SendMsgsOk
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) :
    let AdvBr := fun la =>
      multiSessPubToAD protoSignalCodec
        ((redFSAuthMultiBucketShallow ℓ Pt C Dh encPt encT idOf lam (q + 1) B0 qep
            false la tL par).eval (fun _ => A) ())
    𝒟[localAuthBucketForgedHdrPar (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 qep tL par A] {true} ≤
      multiSessRealWinProb C ℓ encT idOf AdvBr false +
        multiSessRealWinProb C ℓ encT idOf AdvBr true := by
  have _ := hDh; have _ := hinj; have _ := hdum
  rw [localAuthBucketForgedHdrPar_eq_eager_ks (dhScheme Dh) (rootPRNG C.F encPt)
    (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam (0 : BitVec 256)
    (sIdxForged q tL) 1 qep (mSessMain q qep tL) tL par A]
  refine (leAdd_bind (sampleVec ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) 0 (mSessMain q qep tL))
    fun ks _ => leAdd_bind_dummy_loc (sampleVec ($ᵗ Bool : ProbComp Bool) false (mSessMain q qep tL))
      fun bs _ => localAuthBucketForgedHdrSlot_leAdd_pubFs (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (idOf := idOf) (ℓ := ℓ) (q := q) (qep := qep) (tL := tL) (par := par)
        (ks := ks) hD lam hℓ A hq hsh bs).trans (add_le_add
    (eager_pubFsMultiImpl_le_multiSessRealWinProb ℓ Pt C Dh encPt encT idOf lam q B0 qep hB0 false false tL par A hq hsh)
    (eager_pubFsMultiImpl_le_multiSessRealWinProb ℓ Pt C Dh encPt encT idOf lam q B0 qep hB0 false true tL par A hq hsh))

end Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedHop
