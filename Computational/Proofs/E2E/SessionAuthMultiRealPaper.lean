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
public import Computational.Proofs.HeadlineV1.DeliverForgePaperChallSim -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Fig8Atomic -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthBridge -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.TopAssembly -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthMultiRealBase -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedFS3 -- proof-setup: allow-public-import
import Computational.Proofs.E2E.SessionAuthMultiRealCore
import Computational.Proofs.E2E.SessionAuthMultiRealPaperAux
import Computational.Proofs.E2E.SessionAuthPubToAD
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.PubToAD
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11

/-!
# Real Multi-Session Hop-3 Coupling (`localAuthDFPaper ≤ multiSessRealWinProb`)

Couples the post-PRNG local game `AuthL11.localAuthDFPaper` to the two-mode
(`la = false` + `la = true`) real multi-session `FSMultiSpec` experiments (`multiSessRealWinProb`).-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Computational.Proofs.E2E.SessionAuthMultiRealPaper

public section

open scoped ENNReal MeasureTheory
open OracleSpec OracleComp
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme AEADScheme)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.Ratchet (RootKey rootPRNG)
open _root_.CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState ReceiveResult
  withPub transmitQuery corruptSenderQuery deliverQuery injectQuery)
open _root_.CryptoGames.FSAEAD.Thm5 (HSt hp hInit DG transmitHWith corruptSenderH deliverH
  injectH SpecialOps)
open _root_.CryptoGames.SM (Config GameState Pos Record RecvResult
  authLosingConditionsAvoided healedBy lastLeakGuessAdmissible ltOpt maxOpt)
open _root_.CryptoGames.SM.Engine (Ctx EState HM Hooks Policy TComp VP abortE authOut challE
  coinsE commitE corrE deliverE injectE liftH transmitE vRecv vSend)
open _root_.CryptoGames.SM.Construction (FSMultiBook FSMultiSpec FSMultiState Header Mode
  PartyState healEpoch hooksFSMulti initFSMultiRaw liftFSMulti lookupMultiF mkParties realParty
  regSessMulti regSessOptMulti redFSAuthDFPaperMulti redFSAuthDFPaperMultiBucket
  rootFSMulti runFSMultiDFPaper sampleT)
open _root_.CryptoGames.SM.Construction.AuthL11 (LState eraseSt lImpl nilSpec
  eraseSt_accept eraseSt_record eraseSt_tL eraseSt_safeCh eraseSt_leakDoom eraseSt_corrDoom
  hooksLocal initLocal rootL regSessOf lookupFL regSess)
open _root_.CryptoGames.SM.Construction.DeliverForge (AdversaryDF MakesAtMostQueriesDF
  SchemeAdversaryDF bucketAuthCfg corrEPaper deliverForgeE engRunDFPaperBucket
  hooksLocalBucket implEDFPaper initLocalBucket specDF)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalRoundTripShort
  maxForwardJumps rustLenBound)
open _root_.CryptoVerification.LibsignalSession (signalRoundTripShort_proto)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  dummyKey lAead lAeadR lChainPRG lFS lIdeal lPubOf)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 (SendMsgsOkDF badSendMsgDF)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB atomicShortPubB_imp_shortB)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (lazyInit multiSessSpec sessLift sessOffRange)
open _root_.CryptoVerification.E2E.Signed.SessionFS (fsInit fsImpl)
open Computational.Proofs.E2E.SessionAuthBridge (multiSessPubToAD)
open Computational.Proofs.SessionCostedFig8.TopAssembly (multiSessRealWinProb)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow (
  LeAdd LeOne leAdd_of_lhs_zero leAdd_of_le_main leAdd_of_la_one leOne_of_lhs_zero
  leAdd_bind leAdd_bind_dummy_loc leOne_bind leOne_bind_dummy_loc
  keySlotSpec pubFsMultiImpl
  pubFsMultiImpl_inl_run pubFsMultiImpl_transmit_run pubFsMultiImpl_corruptSender_run
  pubFsMultiImpl_deliver_some_run pubFsMultiImpl_inject_none_run pubFsMultiImpl_inject_some_run
  lFS_receive_eq)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt (
  SessHSt ActiveSessInv activeSessInv_init activeSessInv_to_phase2
  activeSessInv_matched_iff activeSessInv_corruptSender activeSessInv_transmit
  activeSessInv_deliver activeSessInv_inject_phase2 activeSessInv_inject_phase1)
open Computational.Proofs.E2E.SessionAuthMultiRealCore (
  OffZeroBound off_sampleT off_lift_sampleT EqDistRel lazyKeyImpl eqDist_sampleT_lazyKey
  eqDist_keySlot_fresh keySlotFixedImpl simulateQ_sessLift_keySlotImpl_fst LePhase
  HooksInRange HooksEqDist ESInv sim_sampleT_state_of_inl liftH_run_eq epMgmt_st_eq epMgmt_some_props
  epMgmt_some_sendsIn epMgmt_some_not_sendsIn sendsIn_iff_senderOf not_sendsIn_iff_receiverOf
  hrt_and_len_check)
open Computational.Proofs.E2E.SessionAuthMultiRealPaperAux (
  afterCorrOpt corrEOpt implEDFOpt hooksInRange_implEDFOpt_ok afterCorrOpt_props
  eraseSt_afterCorrOpt healedBy_afterCorrOpt_false_of_false healedBy_afterCorrOpt_false
  implEDFOpt_eqDist redFSAuthDFPaperMulti_offRange_gen redFSAuthDFShiftedPaperMulti_offRange_gen
  liftFSMulti_inr_run liftFSMulti_transmit_eval liftFSMulti_corruptSender_eval
  liftFSMulti_deliver_some_eval liftFSMulti_inject_none_eval liftFSMulti_inject_some_eval
  activeSessInv_mono_phase activeSessInv_false_set_sL challE_auth_run_gen accept_update_st_self
  commitE_trivial_run hdr_ct_beq_eq_decide)
open Computational.Proofs.E2E.SessionAuthMultiReal (le_multiSessRealWinProb_of_perKey)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (redFSAuthDFShiftedPaperMulti)

/-! ### 1. Policy & Healing Arithmetic Lemmas -/

private theorem ltOpt_of_validGuess_le (Δcka : ℕ) (tL : Option ℕ) (t ep : ℕ)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) tL t = true) (hle : t ≤ ep) :
    ltOpt tL ep = true := by
  cases tL with
  | none => rfl
  | some l =>
    unfold lastLeakGuessAdmissible healedBy at hvg
    simp only [decide_eq_true_eq] at hvg
    unfold ltOpt
    simp only [decide_eq_true_eq]
    omega

private theorem corrDoom_of_receiverOf_le {St M C : Type} (g : GameState St M C)
    (Δcka : ℕ) (tL : Option ℕ) (t : ℕ) (P : Party)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) tL t = true)
    (hP : P = Party.receiverOf t) (hle : t ≤ g.epoch P) :
    (⟨true, tL, t⟩ : Mode).policy.corrDoom g P = true := by
  subst hP
  have hlt := ltOpt_of_validGuess_le Δcka tL t (g.epoch (Party.receiverOf t)) hvg hle
  simp [Mode.policy, Policy.corrDoom, hlt]

private theorem healedBy_leak_mono_false {St M C : Type} (g : GameState St M C) (e Δ t : ℕ)
    (hfalse : healedBy g.tL Δ t = false) :
    healedBy (g.leak e).tL Δ t = false := by
  cases htL : g.tL with
  | none => rw [htL] at hfalse; simp [healedBy] at hfalse
  | some l =>
    rw [htL] at hfalse
    simp only [healedBy, decide_eq_false_iff_not] at hfalse
    simp only [GameState.leak, htL, maxOpt, healedBy, decide_eq_false_iff_not]
    omega

private theorem healedBy_epMgmt_false {St M C : Type} (g s₁ : GameState St M C)
    (Δ qep : ℕ) (P : Party) (fresh : Bool) (t : ℕ) (hep : g.epMgmt Δ qep P fresh = some s₁)
    (hfalse : healedBy g.tL Δ t = false) :
    healedBy s₁.tL Δ t = false := by
  unfold GameState.epMgmt at hep
  split_ifs at hep <;> simp only [Option.some.injEq] at hep
  all_goals subst hep; first | exact hfalse | exact healedBy_leak_mono_false g _ Δ t hfalse

private theorem healedBy_false_of_not_safeCh_le {St M C : Type} (g : GameState St M C)
    (Δ t : ℕ) (P : Party) (hle : t ≤ g.epoch P) (hnsafe : g.safeCh Δ P = false) :
    healedBy g.tL Δ t = false := by
  unfold GameState.safeCh at hnsafe
  cases htL : g.tL with
  | none => rw [htL] at hnsafe; simp [healedBy] at hnsafe
  | some l =>
    rw [htL] at hnsafe
    simp only [healedBy, decide_eq_false_iff_not] at hnsafe ⊢
    omega

/-! ### 2. Slot-Parameterized Local Game (`W6a` exact match) & Stateless Terminal Helpers -/

private structure LocalSlotState (T Sig K I : Type) where
  loc : LState T Sig K I := {}
  usedSlot : ℕ → Bool := fun _ => false

private abbrev SlotHM (T Sig K I : Type) :=
  HM (multiSessSpec (keySlotSpec K)) (LocalSlotState T Sig K I)

private def sampleOrSlot {T Sig K I : Type} [SampleableType K]
    (M_sess sIdx : ℕ) : SlotHM T Sig K I K := do
  let st ← get
  if decide (sIdx < M_sess) && !st.usedSlot sIdx then
    modify fun s => { s with usedSlot := Function.update s.usedSlot sIdx true }
    StateT.lift (query (spec := unifSpec + multiSessSpec (keySlotSpec K)) (.inr ⟨sIdx, ()⟩))
  else StateT.lift (sampleT K)

private def lookupSlotFL {T Sig K I : Type} [DecidableEq I] [SampleableType K]
    (M_sess : ℕ) (Ik : I) : SlotHM T Sig K I K := do
  let st ← get
  match st.loc.table.lookup Ik with
  | some k => return k
  | none =>
    let k ← sampleOrSlot M_sess st.loc.sessions.length
    modify fun s => { s with loc := { s.loc with table := (Ik, k) :: s.loc.table } }
    return k

private def regSessSlot {T Sig K I : Type} [DecidableEq I] (Ik : I) : SlotHM T Sig K I ℕ := do
  let st ← get
  if Ik ∈ st.loc.sessions then return st.loc.sessions.idxOf Ik
  else
    modify fun s => { s with loc := { s.loc with sessions := st.loc.sessions ++ [Ik] } }
    return st.loc.sessions.length

private def regSessOfSlot {T Sig K I : Type} [DecidableEq I]
    (sid : Option I) : SlotHM T Sig K I (Option ℕ) :=
  match sid with
  | none => pure none
  | some Ik => some <$> regSessSlot Ik

private def rootSlotL {KR T Sig K I : Type} [DecidableEq I] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (mo : Mode) (M_sess : ℕ) (ep : ℕ) (Ik : I) (σ : Sig) :
    SlotHM T Sig K I (Sig × K × Option I) := do
  if mo.tStar < ep then
    let p := prng.up σ Ik
    return (p.1, p.2, none)
  else if ep = mo.tStar then
    if mo.tL.isSome && ep = mo.tH then
      let Ir ← StateT.lift (sampleT I)
      let sIdx := (← get).loc.sessions.length
      let k ← sampleOrSlot M_sess sIdx
      return ((prng.up σ Ir).1, k, some Ir)
    else
      let k ← lookupSlotFL M_sess Ik
      return ((prng.up σ Ik).1, k, some Ik)
  else if mo.tL.isSome && ep = mo.tH then
    let Ir ← StateT.lift (sampleT I)
    let p := prng.up σ Ir
    return (p.1, p.2, none)
  else
    let p := prng.up σ Ik
    return (p.1, p.2, none)

private def hooksSlotLocal {KC KR Γ T Sig SS RS M E CCoins K I : Type}
    [DecidableEq T] [DecidableEq I] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (mo : Mode) (M_sess : ℕ) :
    Hooks (multiSessSpec (keySlotSpec K)) (LocalSlotState T Sig K I)
      Γ T Sig SS RS M E CCoins Γ Sig (SS × Option ℕ) (RS × Option ℕ) where
  startSend _ _ ep γ σ r := do
    let coins ← match r with
      | some c => pure c
      | none => StateT.lift (sampleT CCoins)
    let c := cka.send γ coins
    let (σ', k, sid) ← rootSlotL prng mo M_sess ep c.2.2 σ
    let idx? ← regSessOfSlot sid
    modify fun s => { s with loc := { s.loc with cache := Function.update s.loc.cache ep (some (c.2.1, σ', k, idx?)) } }
    return some (c.1, c.2.1, σ', (fs.initSender k, idx?))
  startRecv _ _ ep γ σ Tn := do
    let honest := match (← get).loc.cache ep with
      | some (Tc, σc, k, idx?) => if Tc = Tn then some (σc, k, idx?) else none
      | none => none
    match honest with
    | some (σc, k, idx?) =>
      return some (some ((cka.receive γ Tn).1, σc, (fs.initReceiver k, idx?)))
    | none =>
      if mo.auth && ep = mo.tStar then
        if mo.tL.isSome && mo.tStar = mo.tH then return none
        let kk := cka.receive γ Tn
        let k' ← lookupSlotFL M_sess kk.2
        let idx ← regSessSlot kk.2
        return some (some (kk.1, (prng.up σ kk.2).1, (fs.initReceiver k', some idx)))
      else return some none
  fsSend _ _ _ ssv h m _ := do
    let o := fs.send ssv.1 h m
    return some ((o.1, ssv.2), o.2)
  fsRecv _ _ _ rsv h e _ := do
    match fs.receive rsv.1 h e with
    | none => return some none
    | some (rs', i, m) =>
      modify fun s => { s with loc := { s.loc with lastIdx := rsv.2 } }
      return some (some ((rs', rsv.2), i, m))
  commit _ _ _ new := pure (some new)
  reveal _ _ vp := do
    return some (realParty vp vp.γ vp.root (vp.vS.map Prod.fst) (fun ep => (vp.vR ep).map Prod.fst))

private def initSlotLocal {KC KR Γ T Sig SS RS M E CCoins K I : Type}
    [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (mo : Mode) (M_sess : ℕ) :
    SlotHM T Sig K I (Option (PartyState Γ T Sig (SS × Option ℕ) (RS × Option ℕ) ×
      PartyState Γ T Sig (SS × Option ℕ) (RS × Option ℕ))) := do
  let kr ← StateT.lift (sampleT KR)
  let kc ← StateT.lift (sampleT KC)
  let (σ, k, sid) ← rootSlotL prng mo M_sess 0 lam (prng.init kr)
  let idx? ← regSessOfSlot sid
  return some (mkParties (cka.initA kc) (cka.initB kc) σ
    (fs.initSender k, idx?) (fs.initReceiver k, idx?))

private abbrev EStateSlot (Γ T Sig SS RS M E K I : Type) :=
  EState (PartyState Γ T Sig (SS × Option ℕ) (RS × Option ℕ)) M (Header T × E) (LocalSlotState T Sig K I)

private def localAuthDFPaperSlot {KC KR Γ T Sig SS RS M E CCoins K I : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K] (shift? : Option ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (lam : I) (Δcka qep M_sess : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    OracleComp (unifSpec + multiSessSpec (keySlotSpec K)) Bool := do
  let mo : Mode := ⟨true, tL, t⟩
  let (vs, h) ← (initSlotLocal cka prng fs lam mo M_sess).run {}
  match vs with
  | none => return false
  | some (vA, vB) =>
    let g : Ctx Γ T Sig (SS × Option ℕ) (RS × Option ℕ) M E :=
      { st := fun P => match P with | .A => vA | .B => vB, b := false }
    let (_, es) ← (simulateQ (implEDFOpt shift? (hooksSlotLocal cka prng fs mo M_sess)
      (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) A).run { g := g, h := h }
    return authOut (2 + Δcka) mo.policy es

private theorem implEDFPaper_inl_run {ι : Type} {S : OracleSpec ι} {H Γ T Sig SS RS M E CCoins Γ' Sig' SS' RS' : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E] (shift? : Option ℕ)
    (hk : Hooks S H Γ T Sig SS RS M E CCoins Γ' Sig' SS' RS')
    (Δ qep maxSkip : ℕ) (cfg : Config M) (pol : Policy) (n : ℕ)
    (es : EState (VP Γ' T Sig' SS' RS') M (Header T × E) H) :
    (implEDFOpt shift? hk Δ qep maxSkip cfg pol (.inl n)).run es =
      (liftM (OracleSpec.query (spec := unifSpec + S) (.inl n)) >>= fun u => pure (u, es)) := by
  cases shift? <;>
    simp [implEDFOpt, implEDFPaper, _root_.CryptoGames.SM.Construction.DeliverForge.implEDFShiftedPaper,
      QueryImpl.add_apply_inl, coinsE, StateT.lift, StateT.run]

private def haltAnsDF {St M CCoins C : Type} :
    (qry : (specDF St M CCoins C).Domain) → (specDF St M CCoins C).Range qry
  | .inl (.inl (.inl (.inl (.inl _)))) => none
  | .inl (.inl (.inl (.inl (.inr _)))) => none
  | .inl (.inl (.inl (.inr _))) => none
  | .inl (.inl (.inr _)) => none
  | .inl (.inr _) => none
  | .inr _ => none

private theorem implEDFPaper_inr_run_of_halt {ι : Type} {S : OracleSpec ι} {H Γ T Sig SS RS M E CCoins Γ' Sig' SS' RS' : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E] (shift? : Option ℕ)
    (hk : Hooks S H Γ T Sig SS RS M E CCoins Γ' Sig' SS' RS')
    (Δ qep maxSkip : ℕ) (cfg : Config M) (pol : Policy)
    (qry : (specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (es : EState (VP Γ' T Sig' SS' RS') M (Header T × E) H)
    (hhalt : (es.abort || es.g.win) = true) :
    (implEDFOpt shift? hk Δ qep maxSkip cfg pol (.inr qry)).run es = pure (haltAnsDF qry, es) := by
  have hhalt' := (Bool.or_eq_true _ _).mp hhalt
  cases shift? <;>
  · rcases qry with ((((⟨P, m, rc⟩ | ⟨P, m₀, m₁, rc⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
    · change (transmitE hk Δ qep pol (P, m, rc)).run es = _; simp [transmitE, haltAnsDF, hhalt']
    · change (challE hk Δ qep cfg pol (P, m₀, m₁, rc)).run es = _; simp [challE, haltAnsDF, hhalt']
    · change (deliverE hk maxSkip cfg (P, c)).run es = _; simp [deliverE, haltAnsDF, hhalt']
    · change (injectE hk Δ qep cfg (P, c)).run es = _; simp [injectE, haltAnsDF, hhalt']
    · simp [implEDFOpt, implEDFPaper,
        _root_.CryptoGames.SM.Construction.DeliverForge.implEDFShiftedPaper,
        corrEPaper, _root_.CryptoGames.SM.Construction.DeliverForge.corrEShiftedPaper,
        haltAnsDF, hhalt']
    · change (deliverForgeE hk Δ qep cfg (P, c, c')).run es = _; simp [deliverForgeE, haltAnsDF, hhalt']

private abbrev runSlotFixed {KC KR Γ T Sig SS RS M E CCoins K I : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K] (shift? : Option ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep M_sess : ℕ) (mo : Mode)
    (oa : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (esL : EStateSlot Γ T Sig SS RS M E K I) (ks : ℕ → K) : ProbComp Bool :=
  simulateQ (keySlotFixedImpl ks) do
    let (_, es) ← (simulateQ (implEDFOpt shift? (hooksSlotLocal cka prng fs mo M_sess)
      (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) oa).run esL
    return authOut (2 + Δcka) mo.policy es

private abbrev runMultiPaper {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
    (shift? : Option ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (Δcka qep : ℕ) (mo : Mode) (la : Bool)
    (oa : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (esM : EState (VP (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt RootKey
      (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ))
      (LibsignalMsgPublicPart × Plain ℓ) (Header Pt × ℕ × LibsignalCiphertextWithSalt32)
      (FSMultiState Pt RootKey (BitVec 256) Pt (ℕ × LibsignalCiphertextWithSalt32)))
    (stM : (ℕ → Bool) × (ℕ → SessHSt Pt ℓ)) : ProbComp Bool :=
  Prod.fst <$> (simulateQ (pubFsMultiImpl (fsImpl (lIdeal C protoSignalCodec ℓ encT)
      (lAeadR C protoSignalCodec ℓ encT idOf)
      (lChainPRG C.F) maxForwardJumps (hp 0 0 la))) do
    let (_, es) ← (simulateQ (implEDFOpt shift?
      (hooksFSMulti (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka mo false la)
      (2 + Δcka) qep maxForwardJumps mo.cfg mo.policy) oa).run esM
    return (if la then es.h.lfWin else authOut (2 + Δcka) mo.policy es)).run stM

private theorem leOne_both_halt_terminal {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
    (shift? : Option ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (Δcka qep M_sess : ℕ) (mo : Mode)
    (oa : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (esL : _) (esM : _) (ks : ℕ → BitVec 256) (stM : _)
    (hhaltL : (esL.abort || esL.g.win) = true)
    (hab : esL.abort = esM.abort) (hwin : esL.g.win = esM.g.win)
    (herase : eraseSt esL.g = eraseSt esM.g) :
    LeOne (runSlotFixed shift? (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka qep M_sess mo oa esL ks)
      (runMultiPaper shift? C Dh encPt encT idOf Δcka qep mo false oa esM stM) := by
  have hhaltM : (esM.abort || esM.g.win) = true := by rwa [← hab, ← hwin]
  induction oa using OracleComp.inductionOn generalizing stM with
  | pure _ =>
    simp only [runSlotFixed, runMultiPaper, simulateQ_pure, StateT.run_pure, pure_bind,
      Bool.false_eq_true, ↓reduceIte, map_pure, LeOne]
    have hauth : authOut (2 + Δcka) mo.policy esL = authOut (2 + Δcka) mo.policy esM := by
      simp only [authOut, hab, hwin, _root_.CryptoGames.SM.Construction.AuthL11.eraseSt_authOK herase]
    rw [hauth]
  | query_bind q cont ih =>
    unfold runSlotFixed runMultiPaper
    rw [simulateQ_query_bind, simulateQ_query_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
    rw [StateT.run_bind, StateT.run_bind, bind_assoc, bind_assoc,
      simulateQ_bind, simulateQ_bind, StateT.run_bind, map_bind]
    rcases q with n | qry
    · rw [implEDFPaper_inl_run, implEDFPaper_inl_run, simulateQ_query_bind, simulateQ_query_bind]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
        keySlotFixedImpl, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply,
        pubFsMultiImpl_inl_run, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        bind_assoc, pure_bind]
      exact leOne_bind (liftM (OracleSpec.query (spec := unifSpec) n)) fun u _ => ih u stM
    · rw [implEDFPaper_inr_run_of_halt shift? _ _ _ _ _ _ qry esL hhaltL,
          implEDFPaper_inr_run_of_halt shift? _ _ _ _ _ _ qry esM hhaltM]
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      exact ih (haltAnsDF qry) stM

private theorem evalDist_runMultiPaper_true_eq_one_of_lfWin
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
    (shift? : Option ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (Δcka qep : ℕ) (mo : Mode)
    (oa : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (esR : _) (stL : _) (hab : esR.abort = true) (hlf : esR.h.lfWin = true) :
    𝒟[runMultiPaper shift? C Dh encPt encT idOf Δcka qep mo true oa esR stL] {true} = 1 := by
  have hhalt : (esR.abort || esR.g.win) = true := by simp [hab]
  induction oa using OracleComp.inductionOn generalizing stL with
  | pure _ => simp [runMultiPaper, hlf]
  | query_bind q cont ih =>
    unfold runMultiPaper
    rw [simulateQ_query_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
    rw [StateT.run_bind, bind_assoc, simulateQ_bind, StateT.run_bind, map_bind]
    rcases q with n | qry
    · rw [implEDFPaper_inl_run, simulateQ_query_bind]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
        pubFsMultiImpl_inl_run, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        bind_assoc, pure_bind]
      rw [evalDist_bind_of_discrete, MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete
        Measurable.of_discrete.aemeasurable]
      trans ∫⁻ (_ : Fin (n + 1)), (1 : ℝ≥0∞) ∂𝒟[(liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1)))]
      · exact MeasureTheory.lintegral_congr fun u => ih u stL
      · rw [MeasureTheory.lintegral_const, MeasureTheory.IsProbabilityMeasure.measure_univ, mul_one]
    · rw [implEDFPaper_inr_run_of_halt shift? _ _ _ _ _ _ qry esR hhalt]
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      exact ih (haltAnsDF qry) stL

private theorem leOne_slot_abort_terminal {KC KR Γ T Sig SS RS M E CCoins K I : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {cM : ProbComp Bool} (shift? : Option ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep M_sess : ℕ) (mo : Mode)
    (oa : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (esL : EStateSlot Γ T Sig SS RS M E K I) (ks : ℕ → K) (habL : esL.abort = true) :
    LeOne (runSlotFixed shift? cka prng fs Δcka qep M_sess mo oa esL ks) cM := by
  have hhalt : (esL.abort || esL.g.win) = true := by simp [habL]
  refine leOne_of_lhs_zero ?_
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [runSlotFixed, authOut, habL]
  | query_bind q cont ih =>
    unfold runSlotFixed
    rw [simulateQ_query_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
    rw [StateT.run_bind, bind_assoc, simulateQ_bind]
    rcases q with n | qry
    · rw [implEDFPaper_inl_run]
      simp only [bind_assoc, simulateQ_bind, simulateQ_query, simulateQ_pure,
        OracleQuery.input_query, OracleQuery.cont_query, id_map, pure_bind,
        keySlotFixedImpl, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply]
      exact _root_.CryptoGames.SM.Construction.AuthL11.evalDist_bind_eq_zero _ _ fun u _ => by
        simpa [runSlotFixed, keySlotFixedImpl] using ih u
    · rw [implEDFPaper_inr_run_of_halt shift? _ _ _ _ _ _ qry esL hhalt]
      simp only [simulateQ_pure, pure_bind]
      exact ih (haltAnsDF qry)


private abbrev SlotVP (Pt : Type) :=
  VP (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt RootKey
    (RatchetSenderState (BitVec 256) × Option ℕ)
    (RatchetReceiverState (BitVec 256) (BitVec 256) × Option ℕ)

private abbrev MultiVP (Pt : Type) :=
  VP (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt RootKey
    (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)

private abbrev SlotES (Pt : Type) (ℓ : ℕ) :=
  EStateSlot (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt RootKey
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32) (BitVec 256) Pt

private abbrev MultiES (Pt : Type) (ℓ : ℕ) :=
  EState (VP (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt RootKey
    (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ))
    (LibsignalMsgPublicPart × Plain ℓ) (Header Pt × ℕ × LibsignalCiphertextWithSalt32)
    (FSMultiState Pt RootKey (BitVec 256) Pt (ℕ × LibsignalCiphertextWithSalt32))

private abbrev LocalHSt (Pt : Type) :=
  LocalSlotState Pt RootKey (BitVec 256) Pt

private abbrev MultiHSt (Pt : Type) :=
  FSMultiState Pt RootKey (BitVec 256) Pt (ℕ × LibsignalCiphertextWithSalt32)

private abbrev PaperCtxL (Pt : Type) (ℓ : ℕ) :=
  Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt RootKey
    (RatchetSenderState (BitVec 256) × Option ℕ)
    (RatchetReceiverState (BitVec 256) (BitVec 256) × Option ℕ)
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private abbrev PaperCtxM (Pt : Type) (ℓ : ℕ) :=
  Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt RootKey
    (RatchetSenderState (BitVec 256) ⊕ ℕ)
    (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private abbrev PaperFsImpl (Pt : Type) (ℓ : ℕ) :=
  QueryImpl (_root_.CryptoVerification.E2E.Signed.SessionFS.fsSpec (BitVec 256) (BitVec 256)
    (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32)
    (StateT (SessHSt Pt ℓ) ProbComp)

private abbrev PaperImpl {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (la : Bool) :=
  _root_.CryptoVerification.E2E.Signed.SessionFS.fsImpl
    (lIdeal C protoSignalCodec ℓ encT) (lAeadR C protoSignalCodec ℓ encT idOf)
    (lChainPRG C.F) maxForwardJumps (hp 0 0 la)

private abbrev PaperHkL {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (ℓ : ℕ)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (M_sess t : ℕ) (tL : Option ℕ) :=
  hooksSlotLocal (dhScheme Dh) (rootPRNG C.F encPt)
    (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) ⟨true, tL, t⟩ M_sess

private abbrev PaperHkM {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (ℓ : ℕ)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (Δcka t : ℕ) (tL : Option ℕ) (la : Bool) :=
  hooksFSMulti (dhScheme Dh) (rootPRNG C.F encPt)
    (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka ⟨true, tL, t⟩ false la

local notation "pSS" => RatchetSenderState (BitVec 256)
local notation "pRS" => RatchetReceiverState (BitVec 256) (BitVec 256)
local notation "pCt" => ℕ × LibsignalCiphertextWithSalt32

/-! ### 3. Synchronized State Invariant `SyncPaperMulti` -/

private structure SyncPaperMulti {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (ℓ : ℕ)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (Δcka M_sess t : ℕ) (tL : Option ℕ)
    (ks : ℕ → BitVec 256) (bs : ℕ → Bool)
    (phase1 : Bool) (rem : ℕ)
    (esL : SlotES Pt ℓ) (esM : MultiES Pt ℓ)
    (tblM tblL : ℕ → SessHSt Pt ℓ) : Prop where
  habL : esL.abort = false
  habM : esM.abort = false
  hwinL : esL.g.win = false
  hwinM : esM.g.win = false
  hbL : esL.g.b = false
  hbM : esM.g.b = false
  herase : eraseSt esL.g = eraseSt esM.g
  htrans_ep : ∀ r ∈ esL.g.trans, r.pos.epoch = r.ct.1.1
  hlf : phase1 = true → esM.h.lfWin = false
  hhealed : phase1 = false → healedBy esL.g.tL (2 + Δcka) t = false
  htbl_eq : phase1 = false → tblL = tblM
  hidL : ∀ P, (esL.g.st P).id = P
  hidM : ∀ P, (esM.g.st P).id = P
  htcurL : ∀ P, (esL.g.st P).tcur = esL.g.epoch P
  htcurM : ∀ P, (esM.g.st P).tcur = (esL.g.st P).tcur
  hγ : ∀ P, (esM.g.st P).γ = (esL.g.st P).γ
  hroot : ∀ P, (esM.g.st P).root = (esL.g.st P).root
  hckaMsg : ∀ P, (esM.g.st P).curCkaMsg = (esL.g.st P).curCkaMsg
  hvS : ∀ P,
    match (esL.g.st P).vS with
    | none => (esM.g.st P).vS = none
    | some (ss, none) => (esM.g.st P).vS = some (.inl ss)
    | some (_, some sIdx) =>
      (esM.g.st P).vS = some (.inr sIdx) ∧ sIdx < esM.h.sessions.length ∧
        P = Party.senderOf t ∧ t ≤ (esL.g.st P).tcur
  hvR_hi : ∀ P ep, ((esL.g.st P).tcur < ep ∨ P.sendsIn ep = true) →
    (esL.g.st P).vR ep = none ∧ (esM.g.st P).vR ep = none
  hvR_ne : ∀ P ep, ep ≠ t →
    match (esL.g.st P).vR ep with
    | none => (esM.g.st P).vR ep = none
    | some (rs, optIdx) => optIdx = none ∧ (esM.g.st P).vR ep = some (.inl rs)
  hvR_eq : ∀ P,
    match (esL.g.st P).vR t with
    | none => (esM.g.st P).vR t = none
    | some (_, optIdx) =>
      ∃ sIdx, optIdx = some sIdx ∧ (esM.g.st P).vR t = some (.inr sIdx) ∧
        sIdx < esM.h.sessions.length ∧ t ≤ (esL.g.st P).tcur ∧ P = Party.receiverOf t
  hsess : esM.h.sessions = esL.h.loc.sessions
  hnodup : esL.h.loc.sessions.Nodup
  hlen : esL.h.loc.sessions.length + rem ≤ M_sess
  hused : ∀ i, esL.h.usedSlot i = decide (i < esL.h.loc.sessions.length)
  htH_empty : (tL.isSome && decide (t = (⟨true, tL, t⟩ : Mode).tH)) = true →
    (esL.g.st (Party.senderOf t)).tcur < t →
    esL.h.loc.sessions = []
  htblL_lk : (tL.isSome && decide (t = (⟨true, tL, t⟩ : Mode).tH)) = false →
    ∀ Ik, esL.h.loc.table.lookup Ik =
      if Ik ∈ esL.h.loc.sessions then some (ks (esL.h.loc.sessions.idxOf Ik)) else none
  htblM_lk : (tL.isSome && decide (t = (⟨true, tL, t⟩ : Mode).tH)) = false →
    ∀ Ik, (esM.h.table.lookup Ik).isSome = decide (Ik ∈ esM.h.sessions)
  hcache_ne : ∀ ep, ep ≠ t →
    match esL.h.loc.cache ep with
    | none => esM.h.cache ep = none
    | some (Tc, σc, k, idx?) => idx? = none ∧ esM.h.cache ep = some (Tc, σc, k, none)
  hcache_lt : (esL.g.st (Party.senderOf t)).tcur < t →
    esL.h.loc.cache t = none ∧ esM.h.cache t = none
  hcache_eq :
    match esL.h.loc.cache t with
    | none => esM.h.cache t = none
    | some (Tc, σc, k, idx?) =>
      ∃ sIdx kM, idx? = some sIdx ∧ k = ks sIdx ∧ sIdx < esM.h.sessions.length ∧
        esM.h.cache t = some (Tc, σc, kM, some sIdx)
  hbook_out : ∀ i, esM.h.sessions.length ≤ i →
    esM.h.book i = none ∧ tblM i = hInit (bs i) (.seed (ks i)) ∧
      (phase1 = true → tblL i = hInit (bs i) (.seed (ks i)))
  hbook_in : ∀ i, i < esM.h.sessions.length →
    let fs := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
    let rs_i := match (esL.g.st (Party.receiverOf t)).vR t with
      | some (rs, some j) => if j = i then rs else fs.initReceiver (ks i)
      | _ => fs.initReceiver (ks i)
    ∃ ss_i, ActiveSessInv C ℓ encT idOf phase1 (ks i) ss_i rs_i
        ((esM.h.book i).getD {}) (tblM i) (tblL i) ∧
      ((esL.g.st (Party.senderOf t)).tcur < t → ss_i = fs.initSender (ks i)) ∧
      (∀ P ss, (esL.g.st P).vS = some (ss, some i) → ss_i = ss)

section SyncPaperHelpers

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {ℓ : ℕ}
  {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
  {Δcka M_sess t : ℕ} {tL : Option ℕ} {ks : ℕ → BitVec 256} {bs : ℕ → Bool}

private theorem syncPaperMulti_to_phase2 {rem : ℕ}
    {esL : SlotES Pt ℓ} {esM : MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hsync : SyncPaperMulti C Dh ℓ encPt encT idOf Δcka M_sess t tL ks bs true rem esL esM tblM tblL)
    (hheal : healedBy esL.g.tL (2 + Δcka) t = false) :
    SyncPaperMulti C Dh ℓ encPt encT idOf Δcka M_sess t tL ks bs false rem esL esM tblM tblM :=
  { hsync with
    hlf := fun h => Bool.noConfusion h
    hhealed := fun _ => hheal
    htbl_eq := fun _ => rfl
    hbook_out := fun i hi => let ⟨hb, hm, _⟩ := hsync.hbook_out i hi; ⟨hb, hm, fun h => Bool.noConfusion h⟩
    hbook_in := fun i hi =>
      let ⟨ss_i, hinv, hss1, hss2⟩ := hsync.hbook_in i hi
      ⟨ss_i, activeSessInv_to_phase2 C ℓ encT idOf (sL' := tblM i) hinv, hss1, hss2⟩ }

private theorem SyncPaperMulti.inTransit_ep {phase1 : Bool} {rem : ℕ}
    {esL : SlotES Pt ℓ} {esM : MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hsync : SyncPaperMulti C Dh ℓ encPt encT idOf Δcka M_sess t tL ks bs phase1 rem esL esM tblM tblL)
    {P : Party} {c : Header Pt × pCt}
    {r : Record (LibsignalMsgPublicPart × Plain ℓ) (Header Pt × pCt)}
    (h : esL.g.inTransit P c = some r) : r.pos.epoch = c.1.1 := by
  unfold GameState.inTransit at h
  have hmem := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  rw [← hp.2]; exact hsync.htrans_ep r hmem

private theorem SyncPaperMulti.mono_rem {phase1 : Bool} {rem rem' : ℕ}
    {esL : SlotES Pt ℓ} {esM : MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hsync : SyncPaperMulti C Dh ℓ encPt encT idOf Δcka M_sess t tL ks bs phase1 rem esL esM tblM tblL)
    (hle : rem' ≤ rem) :
    SyncPaperMulti C Dh ℓ encPt encT idOf Δcka M_sess t tL ks bs phase1 rem' esL esM tblM tblL :=
  { hsync with hlen := Nat.le_trans (Nat.add_le_add_left hle _) hsync.hlen }

private theorem SyncPaperMulti.with_hL_eq {phase1 : Bool} {rem : ℕ}
    {esL : SlotES Pt ℓ} {esM : MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hsync : SyncPaperMulti C Dh ℓ encPt encT idOf Δcka M_sess t tL ks bs phase1 rem esL esM tblM tblL)
    {hL' : LocalHSt Pt} (hused : hL'.usedSlot = esL.h.usedSlot)
    (hcache : hL'.loc.cache = esL.h.loc.cache) (htable : hL'.loc.table = esL.h.loc.table)
    (hsess : hL'.loc.sessions = esL.h.loc.sessions) :
    SyncPaperMulti C Dh ℓ encPt encT idOf Δcka M_sess t tL ks bs phase1 rem
      { esL with h := hL' } esM tblM tblL :=
  { hsync with
    hsess := hsync.hsess.trans hsess.symm, hnodup := hsess ▸ hsync.hnodup, hlen := hsess ▸ hsync.hlen
    hused := fun i => by dsimp; rw [hused, hsess]; exact hsync.hused i
    htH_empty := fun htH hlt => by dsimp; rw [hsess]; exact hsync.htH_empty htH hlt
    htblL_lk := fun htH Ik => by dsimp; rw [htable, hsess]; exact hsync.htblL_lk htH Ik
    hcache_ne := fun ep hne => by dsimp; rw [hcache]; exact hsync.hcache_ne ep hne
    hcache_lt := fun hlt => by dsimp; rw [hcache]; exact hsync.hcache_lt hlt
    hcache_eq := by dsimp; rw [hcache]; exact hsync.hcache_eq }

end SyncPaperHelpers

/-! ### 4. Monadic `Coupled2` and `Coupled3` Combinators -/

private inductive Coupled2 {α β : Type} (R : α → β → Prop) : ProbComp α → ProbComp β → Prop where
  | pure {a : α} {b : β} (h : R a b) : Coupled2 R (Pure.pure a) (Pure.pure b)
  | bind_same {γ : Type} (c : ProbComp γ) {f : γ → ProbComp α} {g : γ → ProbComp β}
      (h : ∀ x, Coupled2 R (f x) (g x)) : Coupled2 R (c >>= f) (c >>= g)
  | bind_dummy_r {γ : Type} (c : ProbComp γ) {mL : ProbComp α} {g : γ → ProbComp β}
      (h : ∀ x, Coupled2 R mL (g x)) : Coupled2 R mL (c >>= g)
  | eq {mL mL' : ProbComp α} {mR mR' : ProbComp β}
      (hL : mL = mL') (hR : mR = mR') (h : Coupled2 R mL' mR') : Coupled2 R mL mR

private theorem Coupled2.bind {α β α' β' : Type} {R₁ : α → β → Prop} {R₂ : α' → β' → Prop}
    {mL : ProbComp α} {mR : ProbComp β} {fL : α → ProbComp α'} {fR : β → ProbComp β'}
    (hc : Coupled2 R₁ mL mR) (hk : ∀ a b, R₁ a b → Coupled2 R₂ (fL a) (fR b)) :
    Coupled2 R₂ (mL >>= fL) (mR >>= fR) := by
  induction hc with
  | pure h => simpa only [pure_bind] using hk _ _ h
  | bind_same c _ ih =>
    simpa only [bind_assoc] using Coupled2.bind_same c ih
  | bind_dummy_r c _ ih =>
    simpa only [bind_assoc] using Coupled2.bind_dummy_r c ih
  | eq hL hR _ ih =>
    exact Coupled2.eq (congrArg (· >>= fL) hL) (congrArg (· >>= fR) hR) ih

private theorem Coupled2.to_leOne {α β : Type} {R : α → β → Prop}
    {mL : ProbComp α} {mR : ProbComp β} {kL : α → ProbComp Bool} {kR : β → ProbComp Bool}
    (hc : Coupled2 R mL mR) (hk : ∀ a b, R a b → LeOne (kL a) (kR b)) :
    LeOne (mL >>= kL) (mR >>= kR) := by
  induction hc with
  | pure h => simpa only [pure_bind] using hk _ _ h
  | bind_same c _ ih =>
    simp only [bind_assoc]
    exact leOne_bind c fun x _ => ih x
  | bind_dummy_r c _ ih =>
    simp only [bind_assoc]
    exact leOne_bind_dummy_loc c fun x _ => ih x
  | eq hL hR _ ih =>
    rw [hL, hR]; exact ih

private theorem evalDist_bind_const_true_loc {α : Type} (oa : ProbComp α) (c : ProbComp Bool) :
    𝒟[oa >>= fun _ => c] {true} = 𝒟[c] {true} := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp only [pure_bind]
  | query_bind t k ih =>
    simp only [bind_assoc]
    rw [evalDist_bind_of_discrete, MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete
      Measurable.of_discrete.aemeasurable]
    have hcongr : (fun u => 𝒟[k u >>= fun _ => c] {true}) = fun _ => 𝒟[c] {true} := by
      funext u; exact ih u
    rw [hcongr, MeasureTheory.lintegral_const, MeasureTheory.IsProbabilityMeasure.measure_univ,
      mul_one]

private theorem leAdd_swap {mL m₁ m₂ : ProbComp Bool} (h : LeAdd mL m₁ m₂) :
    LeAdd mL m₂ m₁ := by
  unfold LeAdd at h ⊢
  rwa [add_comm]

private theorem leAdd_bind_same_m1 {γ : Type} (c : ProbComp γ)
    (f g₁ : γ → ProbComp Bool) (m₂ : ProbComp Bool) (h : ∀ x, LeAdd (f x) (g₁ x) m₂) :
    LeAdd (c >>= f) (c >>= g₁) m₂ := by
  have hloc : LeAdd (c >>= f) (c >>= g₁) (c >>= fun _ => m₂) :=
    leAdd_bind c fun x _ => h x
  unfold LeAdd at hloc ⊢
  rwa [evalDist_bind_const_true_loc c m₂] at hloc

private theorem leAdd_bind_dummy_m2 {γ : Type} (c : ProbComp γ)
    (mL : ProbComp Bool) (m₁ : ProbComp Bool) (g₂ : γ → ProbComp Bool)
    (h : ∀ x, LeAdd mL m₁ (g₂ x)) :
    LeAdd mL m₁ (c >>= g₂) := by
  have hloc : LeAdd mL (c >>= fun _ => m₁) (c >>= g₂) :=
    leAdd_bind_dummy_loc c fun x _ => h x
  unfold LeAdd at hloc ⊢
  rwa [evalDist_bind_const_true_loc c m₁] at hloc

private theorem leAdd_bind_dummy_m1 {γ : Type} (c : ProbComp γ)
    (mL : ProbComp Bool) (g₁ : γ → ProbComp Bool) (m₂ : ProbComp Bool)
    (h : ∀ x, LeAdd mL (g₁ x) m₂) :
    LeAdd mL (c >>= g₁) m₂ :=
  leAdd_swap (leAdd_bind_dummy_m2 c mL m₂ g₁ fun x => leAdd_swap (h x))

private inductive Coupled3 {α β₁ β₂ : Type} (R : α → β₁ → β₂ → Prop) :
    ProbComp α → ProbComp β₁ → ProbComp β₂ → Prop where
  | pure {a : α} {b₁ : β₁} {b₂ : β₂} (h : R a b₁ b₂) :
      Coupled3 R (Pure.pure a) (Pure.pure b₁) (Pure.pure b₂)
  | bind_same {γ : Type} (c : ProbComp γ)
      {f : γ → ProbComp α} {g₁ : γ → ProbComp β₁} {g₂ : γ → ProbComp β₂}
      (h : ∀ x, Coupled3 R (f x) (g₁ x) (g₂ x)) :
      Coupled3 R (c >>= f) (c >>= g₁) (c >>= g₂)
  | bind_same_m1 {γ : Type} (c : ProbComp γ)
      {f : γ → ProbComp α} {g₁ : γ → ProbComp β₁} {m₂ : ProbComp β₂}
      (h : ∀ x, Coupled3 R (f x) (g₁ x) m₂) :
      Coupled3 R (c >>= f) (c >>= g₁) m₂
  | bind_dummy_loc {γ : Type} (c : ProbComp γ) {mL : ProbComp α}
      {g₁ : γ → ProbComp β₁} {g₂ : γ → ProbComp β₂}
      (h : ∀ x, Coupled3 R mL (g₁ x) (g₂ x)) :
      Coupled3 R mL (c >>= g₁) (c >>= g₂)
  | bind_dummy_m1 {γ : Type} (c : ProbComp γ) {mL : ProbComp α}
      {g₁ : γ → ProbComp β₁} {m₂ : ProbComp β₂}
      (h : ∀ x, Coupled3 R mL (g₁ x) m₂) :
      Coupled3 R mL (c >>= g₁) m₂
  | bind_dummy_m2 {γ : Type} (c : ProbComp γ) {mL : ProbComp α}
      {m₁ : ProbComp β₁} {g₂ : γ → ProbComp β₂}
      (h : ∀ x, Coupled3 R mL m₁ (g₂ x)) :
      Coupled3 R mL m₁ (c >>= g₂)
  | eq {mL mL' : ProbComp α} {m₁ m₁' : ProbComp β₁} {m₂ m₂' : ProbComp β₂}
      (hL : mL = mL') (h₁ : m₁ = m₁') (h₂ : m₂ = m₂')
      (h : Coupled3 R mL' m₁' m₂') : Coupled3 R mL m₁ m₂

private theorem Coupled3.bind {α β₁ β₂ α' β₁' β₂' : Type}
    {R₁ : α → β₁ → β₂ → Prop} {R₂ : α' → β₁' → β₂' → Prop}
    {mL : ProbComp α} {m₁ : ProbComp β₁} {m₂ : ProbComp β₂}
    {fL : α → ProbComp α'} {f₁ : β₁ → ProbComp β₁'} {f₂ : β₂ → ProbComp β₂'}
    (hc : Coupled3 R₁ mL m₁ m₂)
    (hk : ∀ a b₁ b₂, R₁ a b₁ b₂ → Coupled3 R₂ (fL a) (f₁ b₁) (f₂ b₂)) :
    Coupled3 R₂ (mL >>= fL) (m₁ >>= f₁) (m₂ >>= f₂) := by
  induction hc with
  | pure h => simpa only [pure_bind] using hk _ _ _ h
  | bind_same c _ ih =>
    simpa only [bind_assoc] using Coupled3.bind_same c ih
  | bind_same_m1 c _ ih =>
    simpa only [bind_assoc] using Coupled3.bind_same_m1 c ih
  | bind_dummy_loc c _ ih =>
    simpa only [bind_assoc] using Coupled3.bind_dummy_loc c ih
  | bind_dummy_m1 c _ ih =>
    simpa only [bind_assoc] using Coupled3.bind_dummy_m1 c ih
  | bind_dummy_m2 c _ ih =>
    simpa only [bind_assoc] using Coupled3.bind_dummy_m2 c ih
  | eq hL h₁ h₂ _ ih =>
    exact Coupled3.eq (congrArg (· >>= fL) hL) (congrArg (· >>= f₁) h₁) (congrArg (· >>= f₂) h₂) ih

private theorem Coupled3.mono {α β₁ β₂ : Type} {R₁ R₂ : α → β₁ → β₂ → Prop}
    {mL : ProbComp α} {m₁ : ProbComp β₁} {m₂ : ProbComp β₂}
    (hc : Coupled3 R₁ mL m₁ m₂) (himp : ∀ a b₁ b₂, R₁ a b₁ b₂ → R₂ a b₁ b₂) :
    Coupled3 R₂ mL m₁ m₂ := by
  have heq : ∀ {T : Type} (x : ProbComp T), x = (x >>= Pure.pure) := fun x => (bind_pure x).symm
  exact Coupled3.eq (heq mL) (heq m₁) (heq m₂)
    (hc.bind fun a b₁ b₂ h => Coupled3.pure (himp a b₁ b₂ h))

private theorem probComp_nonempty {γ : Type} (c : ProbComp γ) : Nonempty γ := by
  induction c using OracleComp.inductionOn with
  | pure x => exact ⟨x⟩
  | query_bind n _ ih => exact ih ⟨0, Nat.zero_lt_succ n⟩

private theorem Coupled3.to_coupled2 {α β₁ β₂ : Type} {R : α → β₁ → β₂ → Prop}
    {mL : ProbComp α} {m₁ : ProbComp β₁} {m₂ : ProbComp β₂}
    (hc : Coupled3 R mL m₁ m₂) :
    Coupled2 (fun a b₁ => ∃ b₂, R a b₁ b₂) mL m₁ := by
  induction hc with
  | pure h => exact Coupled2.pure ⟨_, h⟩
  | bind_same c _ ih => exact Coupled2.bind_same c ih
  | bind_same_m1 c _ ih => exact Coupled2.bind_same c ih
  | bind_dummy_loc c _ ih => exact Coupled2.bind_dummy_r c ih
  | bind_dummy_m1 c _ ih => exact Coupled2.bind_dummy_r c ih
  | bind_dummy_m2 c _ ih =>
    rcases probComp_nonempty c with ⟨x₀⟩
    exact ih x₀
  | eq hL h₁ _ _ ih => exact Coupled2.eq hL h₁ ih

private theorem Coupled2.to_coupled3_m2 {α β₁ β₂ : Type}
    {R : α → β₁ → Prop} {R₃ : α → β₁ → β₂ → Prop}
    {mL : ProbComp α} {m₁ : ProbComp β₁} (m₂ : ProbComp β₂)
    (hc : Coupled2 R mL m₁) (himp : ∀ a b₁ b₂, R a b₁ → R₃ a b₁ b₂) :
    Coupled3 R₃ mL m₁ m₂ := by
  induction hc with
  | pure h =>
    exact Coupled3.eq rfl rfl (bind_pure m₂).symm
      (Coupled3.bind_dummy_m2 m₂ fun b₂ => Coupled3.pure (himp _ _ b₂ h))
  | bind_same c _ ih => exact Coupled3.bind_same_m1 c ih
  | bind_dummy_r c _ ih => exact Coupled3.bind_dummy_m1 c ih
  | eq hL hR _ ih => exact Coupled3.eq hL hR rfl ih

private theorem Coupled3.to_leAdd {α β₁ β₂ : Type} {R : α → β₁ → β₂ → Prop}
    {mL : ProbComp α} {m₁ : ProbComp β₁} {m₂ : ProbComp β₂}
    {kL : α → ProbComp Bool} {k₁ : β₁ → ProbComp Bool} {k₂ : β₂ → ProbComp Bool}
    (hc : Coupled3 R mL m₁ m₂) (hk : ∀ a b₁ b₂, R a b₁ b₂ → LeAdd (kL a) (k₁ b₁) (k₂ b₂)) :
    LeAdd (mL >>= kL) (m₁ >>= k₁) (m₂ >>= k₂) := by
  induction hc with
  | pure h => simpa only [pure_bind] using hk _ _ _ h
  | bind_same c _ ih =>
    simp only [bind_assoc]
    exact leAdd_bind c fun x _ => ih x
  | bind_same_m1 c _ ih =>
    simp only [bind_assoc]
    exact leAdd_bind_same_m1 c _ _ _ ih
  | bind_dummy_loc c _ ih =>
    simp only [bind_assoc]
    exact leAdd_bind_dummy_loc c fun x _ => ih x
  | bind_dummy_m1 c _ ih =>
    simp only [bind_assoc]
    exact leAdd_bind_dummy_m1 c _ _ _ ih
  | bind_dummy_m2 c _ ih =>
    simp only [bind_assoc]
    exact leAdd_bind_dummy_m2 c _ _ _ ih
  | eq hL h₁ h₂ _ ih =>
    rw [hL, h₁, h₂]; exact ih

/-! ### 5. `sampleT` Reductions, `HookBookInv`, `lookup_regSess_coupled`, and `root_regSessOpt_coupled` -/

private theorem sim_sampleT_fixed {K α : Type} [SampleableType α] (ks : ℕ → K) :
    simulateQ (keySlotFixedImpl ks)
      (sampleT (tspec := multiSessSpec (keySlotSpec K)) α) = ($ᵗ α : ProbComp α) := by
  suffices h : ∀ oa : ProbComp α, simulateQ (keySlotFixedImpl ks)
        (liftM oa : OracleComp (unifSpec + multiSessSpec (keySlotSpec K)) α) = oa from
    h ($ᵗ α : ProbComp α)
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind n k ih =>
    change simulateQ (keySlotFixedImpl ks)
      ((liftM (OracleSpec.query (spec := unifSpec + multiSessSpec (keySlotSpec K)) (.inl n)) :
        OracleComp (unifSpec + multiSessSpec (keySlotSpec K)) _) >>=
      fun u => (liftM (k u) : OracleComp (unifSpec + multiSessSpec (keySlotSpec K)) α)) = _
    rw [simulateQ_query_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
      keySlotFixedImpl, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply]
    congr 1; funext u; exact ih u

private theorem StateT_lift_run {m : Type → Type} [Monad m] {σ α : Type}
    (c : m α) (s : σ) : (StateT.lift c : StateT σ m α).run s = (c >>= fun a => pure (a, s)) := rfl

private theorem simulateQ_keySlotFixedImpl_query_inr {K α : Type}
    (sIdx : ℕ) (f : K → OracleComp (unifSpec + multiSessSpec (keySlotSpec K)) α) (ks : ℕ → K) :
    simulateQ (keySlotFixedImpl ks)
      ((liftM (OracleSpec.query (spec := unifSpec + multiSessSpec (keySlotSpec K)) (.inr ⟨sIdx, ()⟩)) :
        OracleComp (unifSpec + multiSessSpec (keySlotSpec K)) K) >>= f) =
      simulateQ (keySlotFixedImpl ks) (f (ks sIdx)) := by
  erw [simulateQ_query_bind]

private theorem simulateQ_keySlotFixedImpl_sampleT {K α β : Type} [SampleableType α]
    (f : α → OracleComp (unifSpec + multiSessSpec (keySlotSpec K)) β) (ks : ℕ → K) :
    simulateQ (keySlotFixedImpl ks) (sampleT α >>= f) =
      (($ᵗ α : ProbComp α) >>= fun x => simulateQ (keySlotFixedImpl ks) (f x)) := by
  rw [simulateQ_bind, sim_sampleT_fixed]

private theorem run_pubFsMultiImpl_sampleT {Pt α β σ : Type} {ℓ : ℕ} [SampleableType α]
    (impl : QueryImpl (_root_.CryptoVerification.E2E.Signed.SessionFS.fsSpec (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32) (StateT σ ProbComp))
    (f : α → TComp (FSMultiSpec (pSS) (pRS) Pt (LibsignalMsgPublicPart × Plain ℓ) (pCt)) β)
    (st : (ℕ → Bool) × (ℕ → σ)) :
    (simulateQ (pubFsMultiImpl impl) (sampleT α >>= f)).run st =
      (($ᵗ α : ProbComp α) >>= fun x => (simulateQ (pubFsMultiImpl impl) (f x)).run st) := by
  rw [simulateQ_bind, StateT.run_bind,
    sim_sampleT_state_of_inl (pubFsMultiImpl impl) (pubFsMultiImpl_inl_run impl) st, bind_assoc]
  simp only [pure_bind]

private theorem sampleOrSlot_run_pos {T Sig K I : Type} [SampleableType K]
    (M_sess sIdx : ℕ) (st : LocalSlotState T Sig K I)
    (hlt : sIdx < M_sess) (hused : st.usedSlot sIdx = false) :
    (sampleOrSlot M_sess sIdx).run st =
      ((liftM (OracleSpec.query (spec := unifSpec + multiSessSpec (keySlotSpec K)) (.inr ⟨sIdx, ()⟩)) :
        OracleComp (unifSpec + multiSessSpec (keySlotSpec K)) K) >>=
        fun k => Pure.pure (k, { st with usedSlot := Function.update st.usedSlot sIdx true })) := by
  have hc : (decide (sIdx < M_sess) && !st.usedSlot sIdx) = true := by simp [hlt, hused]
  simp only [sampleOrSlot, StateT.run_bind, StateT.run_get, pure_bind, hc, ↓reduceIte,
    StateT.run_modify]
  rfl

private theorem lookupSlotFL_run_some {T Sig K I : Type} [DecidableEq I] [SampleableType K]
    (M_sess : ℕ) (Ik : I) (st : LocalSlotState T Sig K I) {k : K}
    (hlk : st.loc.table.lookup Ik = some k) :
    (lookupSlotFL M_sess Ik).run st = Pure.pure (k, st) := by
  simp [lookupSlotFL, hlk]

private theorem lookupSlotFL_run_none {T Sig K I : Type} [DecidableEq I] [SampleableType K]
    (M_sess : ℕ) (Ik : I) (st : LocalSlotState T Sig K I) (hlk : st.loc.table.lookup Ik = none)
    (hlt : st.loc.sessions.length < M_sess) (hused : st.usedSlot st.loc.sessions.length = false) :
    (lookupSlotFL M_sess Ik).run st =
      ((liftM (OracleSpec.query (spec := unifSpec + multiSessSpec (keySlotSpec K))
        (.inr ⟨st.loc.sessions.length, ()⟩)) :
        OracleComp (unifSpec + multiSessSpec (keySlotSpec K)) K) >>= fun k =>
        Pure.pure (k, { loc := { st.loc with table := (Ik, k) :: st.loc.table }
                        usedSlot := Function.update st.usedSlot st.loc.sessions.length true })) := by
  have hc : (decide (st.loc.sessions.length < M_sess) && !st.usedSlot st.loc.sessions.length) = true := by
    simp [hlt, hused]
  simp only [lookupSlotFL, StateT.run_bind, StateT.run_get, pure_bind, hlk,
    sampleOrSlot, hc, ↓reduceIte, StateT.run_modify, bind_assoc]
  rfl

private theorem regSessSlot_run_mem {T Sig K I : Type} [DecidableEq I]
    (Ik : I) (st : LocalSlotState T Sig K I) (hmem : Ik ∈ st.loc.sessions) :
    (regSessSlot Ik).run st = Pure.pure (st.loc.sessions.idxOf Ik, st) := by
  simp [regSessSlot, hmem]

private theorem regSessSlot_run_not_mem {T Sig K I : Type} [DecidableEq I]
    (Ik : I) (st : LocalSlotState T Sig K I) (hnmem : Ik ∉ st.loc.sessions) :
    (regSessSlot Ik).run st = Pure.pure (st.loc.sessions.length,
        { st with loc := { st.loc with sessions := st.loc.sessions ++ [Ik] } }) := by
  simp [regSessSlot, hnmem]

private theorem lookupMultiF_run_some {SS RS T M E Sig K I : Type} [DecidableEq I] [SampleableType K]
    (Ik : I) (st : FSMultiState T Sig K I E) {k : K} (hlk : st.table.lookup Ik = some k) :
    (lookupMultiF (SS := SS) (RS := RS) (M := M) Ik).run st = Pure.pure (k, st) := by
  simp [lookupMultiF, hlk]

private theorem lookupMultiF_run_none {SS RS T M E Sig K I : Type} [DecidableEq I] [SampleableType K]
    (Ik : I) (st : FSMultiState T Sig K I E) (hlk : st.table.lookup Ik = none) :
    (lookupMultiF (SS := SS) (RS := RS) (M := M) Ik).run st =
      (sampleT K >>= fun k => Pure.pure (k, { st with table := (Ik, k) :: st.table })) := by
  simp [lookupMultiF, hlk, StateT.run_bind, StateT.run_get, StateT.run_modify, pure_bind]

private theorem regSessMulti_run_mem {SS RS T M E Sig K I : Type} [DecidableEq I]
    (Ik : I) (st : FSMultiState T Sig K I E) (hmem : Ik ∈ st.sessions) :
    (regSessMulti (SS := SS) (RS := RS) (M := M) Ik).run st = Pure.pure (st.sessions.idxOf Ik, st) := by
  simp [regSessMulti, hmem]

private theorem regSessMulti_run_not_mem {SS RS T M E Sig K I : Type} [DecidableEq I]
    (Ik : I) (st : FSMultiState T Sig K I E) (hnmem : Ik ∉ st.sessions) :
    (regSessMulti (SS := SS) (RS := RS) (M := M) Ik).run st =
      Pure.pure (st.sessions.length, { st with sessions := st.sessions ++ [Ik] }) := by
  simp [regSessMulti, hnmem]

private theorem table_lookup_cons_inv {I K : Type} [DecidableEq I]
    {tbl : List (I × K)} {sessions : List I} {ks : ℕ → K} {Ik : I}
    (hnmem : Ik ∉ sessions)
    (htbl : ∀ J, tbl.lookup J = if J ∈ sessions then some (ks (sessions.idxOf J)) else none) :
    ∀ J, ((Ik, ks sessions.length) :: tbl).lookup J =
      if J ∈ sessions ++ [Ik] then some (ks ((sessions ++ [Ik]).idxOf J)) else none := by
  intro J
  by_cases hJ : J = Ik
  · subst hJ
    simp [List.lookup, _root_.CryptoGames.SM.Construction.AuthL11.idxOf_append_singleton_self hnmem]
  · have hbeq : (J == Ik) = false := beq_eq_false_iff_ne.mpr hJ
    rw [List.lookup_cons, hbeq, htbl J]
    by_cases hm : J ∈ sessions
    · have hm' : J ∈ sessions ++ [Ik] := List.mem_append_left _ hm
      simp [hm, hm', _root_.CryptoGames.SM.Construction.AuthL11.idxOf_append_singleton_of_mem hm]
    · have hm' : J ∉ sessions ++ [Ik] := by
        intro hc; rcases List.mem_append.mp hc with h1 | h2
        · exact hm h1
        · exact hJ (List.mem_singleton.mp h2)
      simp [hm, hm']

private theorem table_multi_cons_inv {I K : Type} [DecidableEq I]
    {tbl : List (I × K)} {sessions : List I} {Ik : I} {k : K}
    (htbl : ∀ J, (tbl.lookup J).isSome = decide (J ∈ sessions)) :
    ∀ J, (((Ik, k) :: tbl).lookup J).isSome = decide (J ∈ sessions ++ [Ik]) := by
  intro J
  by_cases hJ : J = Ik
  · subst hJ; simp [List.lookup]
  · have hbeq : (J == Ik) = false := beq_eq_false_iff_ne.mpr hJ
    rw [List.lookup_cons, hbeq, htbl J]
    simp [List.mem_append, hJ]

private theorem usedSlot_update_inv {used : ℕ → Bool} {n : ℕ}
    (hslot : ∀ i, used i = decide (i < n)) :
    ∀ i, Function.update used n true i = decide (i < n + 1) := by
  intro i
  by_cases hi : i = n
  · subst hi; simp
  · rw [Function.update_of_ne hi, hslot i]
    by_cases hlt : i < n
    · have hlt' : i < n + 1 := by omega
      simp [hlt, hlt']
    · have hlt' : ¬(i < n + 1) := by omega
      simp [hlt, hlt']

private structure HookBookInv {Pt Sig : Type} [DecidableEq Pt]
    (M_sess t : ℕ) (tL : Option ℕ) (ks : ℕ → BitVec 256) (rem : ℕ)
    (hL : LocalSlotState Pt Sig (BitVec 256) Pt)
    (hM : FSMultiState Pt Sig (BitVec 256) Pt (pCt)) : Prop where
  hsess : hM.sessions = hL.loc.sessions
  hnodup : hL.loc.sessions.Nodup
  hlen : hL.loc.sessions.length + rem ≤ M_sess
  hused : ∀ i, hL.usedSlot i = decide (i < hL.loc.sessions.length)
  htblL_lk : (tL.isSome && decide (t = (⟨true, tL, t⟩ : Mode).tH)) = false →
    ∀ Ik, hL.loc.table.lookup Ik =
      if Ik ∈ hL.loc.sessions then some (ks (hL.loc.sessions.idxOf Ik)) else none
  htblM_lk : (tL.isSome && decide (t = (⟨true, tL, t⟩ : Mode).tH)) = false →
    ∀ Ik, (hM.table.lookup Ik).isSome = decide (Ik ∈ hM.sessions)

private theorem HookBookInv.mono_rem {Pt Sig : Type} [DecidableEq Pt]
    {M_sess t rem rem' : ℕ} {tL : Option ℕ} {ks : ℕ → BitVec 256}
    {hL : LocalSlotState Pt Sig (BitVec 256) Pt}
    {hM : FSMultiState Pt Sig (BitVec 256) Pt (pCt)}
    (h : HookBookInv M_sess t tL ks rem hL hM) (hle : rem' ≤ rem) :
    HookBookInv M_sess t tL ks rem' hL hM :=
  { h with hlen := le_trans (Nat.add_le_add_left hle _) h.hlen }

private theorem lookup_regSess_coupled {Pt Sig : Type} [DecidableEq Pt] {ℓ : ℕ}
    {impl₀ impl₁ : PaperFsImpl Pt ℓ}
    {M_sess t rem' : ℕ} {tL : Option ℕ} {ks : ℕ → BitVec 256}
    {hL : LocalSlotState Pt Sig (BitVec 256) Pt}
    {hM : FSMultiState Pt Sig (BitVec 256) Pt (pCt)} {s₀ s₁ : (ℕ → Bool) × (ℕ → SessHSt Pt ℓ)}
    (hbk : HookBookInv M_sess t tL ks (rem' + 1) hL hM)
    (htH : (tL.isSome && decide (t = (⟨true, tL, t⟩ : Mode).tH)) = false) (Ik : Pt) :
    Coupled3 (fun (rL : (BitVec 256 × ℕ) × LocalSlotState Pt Sig (BitVec 256) Pt)
           (r₀ r₁ : ((BitVec 256 × ℕ) × FSMultiState Pt Sig (BitVec 256) Pt
             (pCt)) × ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))) =>
        ∃ sIdx kM, rL.1 = (ks sIdx, sIdx) ∧ r₀.1.1 = (kM, sIdx) ∧ r₁.1.1 = (kM, sIdx) ∧
          r₁.1.2 = r₀.1.2 ∧ r₀.2 = s₀ ∧ r₁.2 = s₁ ∧
          sIdx < r₀.1.2.sessions.length ∧
          HookBookInv M_sess t tL ks rem' rL.2 r₀.1.2 ∧
          rL.2.loc.cache = hL.loc.cache ∧ r₀.1.2.cache = hM.cache ∧
          r₀.1.2.book = hM.book ∧ r₀.1.2.lfWin = hM.lfWin ∧
          (r₀.1.2.sessions = hM.sessions ∨ r₀.1.2.sessions = hM.sessions ++ [Ik]))
      (simulateQ (keySlotFixedImpl ks)
        ((do let k ← lookupSlotFL M_sess Ik; let idx ← regSessSlot Ik; return (k, idx)).run hL))
      ((simulateQ (pubFsMultiImpl impl₀)
        ((do let kM ← lookupMultiF (SS := pSS) (RS := pRS) (M := LibsignalMsgPublicPart × Plain ℓ) Ik
             let idx ← regSessMulti Ik; return (kM, idx)).run hM)).run s₀)
      ((simulateQ (pubFsMultiImpl impl₁)
        ((do let kM ← lookupMultiF (SS := pSS) (RS := pRS) (M := LibsignalMsgPublicPart × Plain ℓ) Ik
             let idx ← regSessMulti Ik; return (kM, idx)).run hM)).run s₁) := by
  have hlkL := hbk.htblL_lk htH Ik; have hlkM := hbk.htblM_lk htH Ik
  by_cases hmem : Ik ∈ hL.loc.sessions
  · have hmemM : Ik ∈ hM.sessions := by rwa [hbk.hsess]
    simp only [hmem, ↓reduceIte] at hlkL
    rw [decide_eq_true hmemM, Option.isSome_iff_exists] at hlkM
    rcases hlkM with ⟨kM, hkM⟩
    have hL_eq : simulateQ (keySlotFixedImpl ks)
        ((do let k ← lookupSlotFL M_sess Ik; let idx ← regSessSlot Ik; return (k, idx)).run hL) =
        Pure.pure ((ks (hL.loc.sessions.idxOf Ik), hL.loc.sessions.idxOf Ik), hL) := by
      rw [StateT.run_bind, lookupSlotFL_run_some M_sess Ik hL hlkL, pure_bind,
          StateT.run_bind, regSessSlot_run_mem Ik hL hmem, pure_bind, StateT.run_pure, simulateQ_pure]
    have hM_eq : ∀ (impl : PaperFsImpl Pt ℓ) (s : (ℕ → Bool) × (ℕ → SessHSt Pt ℓ)),
        ((simulateQ (pubFsMultiImpl impl)
          ((do let kM' ← lookupMultiF (SS := pSS) (RS := pRS) (M := LibsignalMsgPublicPart × Plain ℓ) Ik
               let idx ← regSessMulti Ik; return (kM', idx)).run hM)).run s) =
        Pure.pure (((kM, hM.sessions.idxOf Ik), hM), s) := fun impl s => by
      rw [StateT.run_bind, lookupMultiF_run_some Ik hM hkM, pure_bind,
          StateT.run_bind, regSessMulti_run_mem Ik hM hmemM, pure_bind, StateT.run_pure,
          simulateQ_pure, StateT.run_pure]
    refine Coupled3.eq hL_eq (hM_eq impl₀ s₀) (hM_eq impl₁ s₁) (Coupled3.pure ?_)
    exact ⟨hL.loc.sessions.idxOf Ik, kM, rfl, by simp [hbk.hsess], by simp [hbk.hsess], rfl, rfl, rfl,
      by rw [hbk.hsess]; exact List.idxOf_lt_length_of_mem hmem,
      hbk.mono_rem (by omega), rfl, rfl, rfl, rfl, Or.inl rfl⟩
  · have hmemM : Ik ∉ hM.sessions := by rwa [hbk.hsess]
    simp only [hmem, ↓reduceIte] at hlkL
    have hkM_none : hM.table.lookup Ik = none := by simpa [hmemM] using hlkM
    let sIdx := hL.loc.sessions.length
    have hsIdx_lt : sIdx < M_sess := by have := hbk.hlen; omega
    have hused_f : hL.usedSlot sIdx = false := by simp [hbk.hused, sIdx]
    have hL_eq : simulateQ (keySlotFixedImpl ks)
        ((do let k ← lookupSlotFL M_sess Ik; let idx ← regSessSlot Ik; return (k, idx)).run hL) =
        Pure.pure ((ks sIdx, sIdx),
          { loc := { hL.loc with table := (Ik, ks sIdx) :: hL.loc.table, sessions := hL.loc.sessions ++ [Ik] },
            usedSlot := Function.update hL.usedSlot sIdx true }) := by
      rw [StateT.run_bind, lookupSlotFL_run_none M_sess Ik hL hlkL hsIdx_lt hused_f,
        bind_assoc, simulateQ_keySlotFixedImpl_query_inr]
      simp only [pure_bind, StateT.run_bind]
      rw [regSessSlot_run_not_mem Ik _ (by simpa using hmem)]
      simp [StateT.run_pure, simulateQ_pure, sIdx]
    have hM_eq : ∀ (impl : PaperFsImpl Pt ℓ) (s : (ℕ → Bool) × (ℕ → SessHSt Pt ℓ)),
        (simulateQ (pubFsMultiImpl impl)
          ((do let kM ← lookupMultiF (SS := pSS) (RS := pRS) (M := LibsignalMsgPublicPart × Plain ℓ) Ik
               let idx ← regSessMulti Ik; return (kM, idx)).run hM)).run s =
        (($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun kM =>
          Pure.pure (((kM, sIdx), { hM with table := (Ik, kM) :: hM.table, sessions := hM.sessions ++ [Ik] }), s)) := fun impl s => by
      rw [StateT.run_bind, lookupMultiF_run_none Ik hM hkM_none, bind_assoc, run_pubFsMultiImpl_sampleT]
      congr 1; funext kM; simp only [pure_bind, StateT.run_bind]
      rw [regSessMulti_run_not_mem Ik _ (by simpa using hmemM)]
      simp [StateT.run_pure, simulateQ_pure, hbk.hsess, sIdx]
    refine Coupled3.eq hL_eq (hM_eq impl₀ s₀) (hM_eq impl₁ s₁)
      (Coupled3.bind_dummy_loc ($ᵗ (BitVec 256)) fun kM => Coupled3.pure ?_)
    refine ⟨sIdx, kM, rfl, rfl, rfl, rfl, rfl, rfl, by simp [hbk.hsess, sIdx], ?_, rfl, rfl, rfl, rfl, Or.inr rfl⟩
    exact ⟨by simp [hbk.hsess],
      List.nodup_append.mpr ⟨hbk.hnodup, List.nodup_singleton _, fun x hx y hy hxy => by
        rw [List.mem_singleton] at hy; subst hy hxy; exact hmem hx⟩,
      by dsimp only; rw [List.length_append, List.length_singleton]; have := hbk.hlen; omega,
      fun i => by dsimp only; rw [List.length_append, List.length_singleton]; exact usedSlot_update_inv hbk.hused i,
      fun htH' => table_lookup_cons_inv hmem (hbk.htblL_lk htH'),
      fun htH' => table_multi_cons_inv (hbk.htblM_lk htH')⟩

private theorem root_regSessOpt_coupled {KR Pt Sig : Type} [DecidableEq Pt] [SampleableType Pt] {ℓ : ℕ}
    {impl₀ impl₁ : PaperFsImpl Pt ℓ}
    (prng : PRFPRNG KR Sig Pt (BitVec 256))
    {M_sess t ep rem' : ℕ} {tL : Option ℕ} {ks : ℕ → BitVec 256}
    {hL : LocalSlotState Pt Sig (BitVec 256) Pt}
    {hM : FSMultiState Pt Sig (BitVec 256) Pt (pCt)} {s₀ s₁ : (ℕ → Bool) × (ℕ → SessHSt Pt ℓ)}
    (hbk : HookBookInv M_sess t tL ks (rem' + 1) hL hM)
    (hempty : ep = t → (tL.isSome && decide (t = (⟨true, tL, t⟩ : Mode).tH)) = true →
      hL.loc.sessions = [])
    (Ik : Pt) (σ : Sig) :
    let mo : Mode := ⟨true, tL, t⟩
    Coupled3 (fun (rL : (Sig × BitVec 256 × Option ℕ) × LocalSlotState Pt Sig (BitVec 256) Pt)
           (r₀ r₁ : ((Sig × BitVec 256 × Option ℕ) × FSMultiState Pt Sig (BitVec 256) Pt
             (pCt)) × ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))) =>
        r₁.1.2 = r₀.1.2 ∧ r₀.2 = s₀ ∧ r₁.2 = s₁ ∧
        HookBookInv M_sess t tL ks rem' rL.2 r₀.1.2 ∧
        rL.2.loc.cache = hL.loc.cache ∧ r₀.1.2.cache = hM.cache ∧
        r₀.1.2.book = hM.book ∧ r₀.1.2.lfWin = hM.lfWin ∧
        (∃ J, r₀.1.2.sessions = hM.sessions ∨ r₀.1.2.sessions = hM.sessions ++ [J]) ∧
        (if ep = t then
          ∃ sIdx σ' kM, rL.1 = (σ', ks sIdx, some sIdx) ∧
            r₀.1.1 = (σ', kM, some sIdx) ∧ r₁.1.1 = (σ', kM, some sIdx) ∧
            sIdx < r₀.1.2.sessions.length
         else ∃ σ' k, rL.1 = (σ', k, none) ∧ r₀.1.1 = (σ', k, none) ∧ r₁.1.1 = (σ', k, none) ∧
            rL.2 = hL ∧ r₀.1.2 = hM))
      (simulateQ (keySlotFixedImpl ks)
        ((do let (σ', k, sid) ← rootSlotL prng mo M_sess ep Ik σ
             let idx? ← regSessOfSlot sid
             return (σ', k, idx?)).run hL))
      ((simulateQ (pubFsMultiImpl impl₀)
        ((do let (σ', k, sid) ← rootFSMulti (SS := pSS)
               (RS := pRS)
               (M := LibsignalMsgPublicPart × Plain ℓ) prng mo ep Ik σ
             let idx? ← regSessOptMulti sid
             return (σ', k, idx?)).run hM)).run s₀)
      ((simulateQ (pubFsMultiImpl impl₁)
        ((do let (σ', k, sid) ← rootFSMulti (SS := pSS)
               (RS := pRS)
               (M := LibsignalMsgPublicPart × Plain ℓ) prng mo ep Ik σ
             let idx? ← regSessOptMulti sid
             return (σ', k, idx?)).run hM)).run s₁) := by
  intro mo
  let compL := simulateQ (keySlotFixedImpl ks)
    ((do let (σ', k, sid) ← rootSlotL prng mo M_sess ep Ik σ
         let idx? ← regSessOfSlot sid; return (σ', k, idx?)).run hL)
  let compM (impl : PaperFsImpl Pt ℓ) (s : (ℕ → Bool) × (ℕ → SessHSt Pt ℓ)) :=
    (simulateQ (pubFsMultiImpl impl)
      ((do let (σ', k, sid) ← rootFSMulti (SS := pSS)
             (RS := pRS)
             (M := LibsignalMsgPublicPart × Plain ℓ) prng mo ep Ik σ
           let idx? ← regSessOptMulti sid; return (σ', k, idx?)).run hM)).run s
  change Coupled3 _ compL (compM impl₀ s₀) (compM impl₁ s₁)
  by_cases hgt : mo.tStar < ep
  · have hne : ep ≠ t := by dsimp [mo] at hgt; omega
    rw [show compL = Pure.pure (((prng.up σ Ik).1, (prng.up σ Ik).2, none), hL) by simp [compL, rootSlotL, hgt, regSessOfSlot],
        show compM impl₀ s₀ = Pure.pure ((((prng.up σ Ik).1, (prng.up σ Ik).2, none), hM), s₀) by simp [compM, rootFSMulti, hgt, regSessOptMulti],
        show compM impl₁ s₁ = Pure.pure ((((prng.up σ Ik).1, (prng.up σ Ik).2, none), hM), s₁) by simp [compM, rootFSMulti, hgt, regSessOptMulti]]
    refine Coupled3.pure ⟨rfl, rfl, rfl, hbk.mono_rem (by omega), rfl, rfl, rfl, rfl, ⟨Ik, Or.inl rfl⟩, ?_⟩
    simp [hne]
  · by_cases heq : ep = mo.tStar
    · have hep : ep = t := heq; subst hep
      have hmo : mo.tStar = ep := rfl
      by_cases htH : (mo.tL.isSome && decide (ep = mo.tH)) = true
      · have hsessL : hL.loc.sessions = [] := hempty rfl htH
        have hsessM : hM.sessions = [] := by rw [hbk.hsess, hsessL]
        have hM0 : 0 < M_sess := by have := hbk.hlen; rw [hsessL] at this; simp at this; omega
        have hused0 : hL.usedSlot 0 = false := by simp [hbk.hused, hsessL]
        have hL_eq : compL = (($ᵗ Pt : ProbComp Pt) >>= fun Ir =>
            Pure.pure (((prng.up σ Ir).1, ks 0, some 0),
              { loc := { hL.loc with sessions := [Ir] },
                usedSlot := Function.update hL.usedSlot 0 true })) := by
          simp only [compL, rootSlotL, hmo, lt_irrefl, ↓reduceIte, htH, StateT.run_bind, StateT_lift_run,
            StateT.run_get, StateT.run_pure, pure_bind, bind_assoc]
          rw [simulateQ_keySlotFixedImpl_sampleT]; congr 1; funext Ir
          have hlen0 : hL.loc.sessions.length = 0 := by simp [hsessL]
          rw [hlen0, sampleOrSlot_run_pos M_sess 0 hL hM0 hused0, bind_assoc,
            simulateQ_keySlotFixedImpl_query_inr]
          have hreg : regSessOfSlot (T := Pt) (Sig := Sig) (K := BitVec 256) (some Ir) =
              (regSessSlot Ir >>= fun idx => pure (some idx)) := rfl
          simp only [pure_bind, hreg, StateT.run_bind]
          rw [regSessSlot_run_not_mem Ir _ (by simp [hsessL])]
          simp [hsessL, StateT.run_pure, simulateQ_pure]
        have hM_eq : ∀ impl s, compM impl s = (($ᵗ Pt : ProbComp Pt) >>= fun Ir =>
            ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun kM =>
              Pure.pure ((((prng.up σ Ir).1, kM, some 0), { hM with sessions := [Ir] }), s)) := by
          intro impl s
          simp only [compM, rootFSMulti, hmo, lt_irrefl, ↓reduceIte, htH, StateT.run_bind, StateT_lift_run,
            StateT.run_pure, pure_bind, bind_assoc]
          rw [run_pubFsMultiImpl_sampleT]; congr 1; funext Ir
          rw [run_pubFsMultiImpl_sampleT]; congr 1; funext kM
          have hreg : regSessOptMulti (SS := pSS) (RS := pRS) (T := Pt)
              (M := LibsignalMsgPublicPart × Plain ℓ) (E := pCt)
              (Sig := Sig) (K := BitVec 256) (some Ir) =
              (regSessMulti Ir >>= fun idx => pure (some idx)) := rfl
          simp only [hreg, StateT.run_bind, StateT.run_pure]
          rw [regSessMulti_run_not_mem Ir _ (by simp [hsessM])]
          simp [hsessM, StateT.run_pure, simulateQ_pure]
        refine Coupled3.eq hL_eq (hM_eq impl₀ s₀) (hM_eq impl₁ s₁)
          (Coupled3.bind_same ($ᵗ Pt) fun Ir =>
            Coupled3.bind_dummy_loc ($ᵗ (BitVec 256)) fun kM => Coupled3.pure ?_)
        refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, ⟨Ir, Or.inr (by simp [hsessM])⟩,
          by simp only [↓reduceIte]; exact ⟨0, (prng.up σ Ir).1, kM, rfl, rfl, rfl, by simp⟩⟩
        exact ⟨rfl, List.nodup_singleton Ir,
          by have := hbk.hlen; rw [hsessL] at this; simp at this ⊢; omega,
          usedSlot_update_inv (fun i => by simpa [hsessL] using hbk.hused i),
          (fun htH' => by dsimp [mo] at htH; rw [htH] at htH'; cases htH'),
          (fun htH' => by dsimp [mo] at htH; rw [htH] at htH'; cases htH')⟩
      · have htH_f : (tL.isSome && decide (ep = mo.tH)) = false := Bool.eq_false_iff.mpr htH
        have htH_mo : (mo.tL.isSome && decide (ep = mo.tH)) = false := htH_f
        have hregL : regSessOfSlot (T := Pt) (Sig := Sig) (K := BitVec 256) (some Ik) =
            (regSessSlot Ik >>= fun idx => pure (some idx)) := rfl
        have hregM : regSessOptMulti (SS := pSS) (RS := pRS) (T := Pt)
            (M := LibsignalMsgPublicPart × Plain ℓ) (E := pCt)
            (Sig := Sig) (K := BitVec 256) (some Ik) =
            (regSessMulti Ik >>= fun idx => pure (some idx)) := rfl
        have hL_eq : compL = (simulateQ (keySlotFixedImpl ks)
            ((do let k ← lookupSlotFL M_sess Ik; let idx ← regSessSlot Ik; return (k, idx)).run hL) >>=
            fun r => Pure.pure (((prng.up σ Ik).1, r.1.1, some r.1.2), r.2)) := by
          simp only [compL, rootSlotL, hmo, lt_irrefl, ↓reduceIte, htH_mo,
            Bool.false_eq_true, hregL, StateT.run_bind, StateT.run_pure,
            pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure]
        have hM_eq : ∀ impl s, compM impl s = ((simulateQ (pubFsMultiImpl impl)
            ((do let kM ← lookupMultiF (SS := pSS)
                   (RS := pRS)
                   (M := LibsignalMsgPublicPart × Plain ℓ) Ik
                 let idx ← regSessMulti Ik; return (kM, idx)).run hM)).run s >>=
            fun r => Pure.pure ((((prng.up σ Ik).1, r.1.1.1, some r.1.1.2), r.1.2), r.2)) := fun impl s => by
          simp only [compM, rootFSMulti, hmo, lt_irrefl, ↓reduceIte, htH_mo,
            Bool.false_eq_true, hregM, StateT.run_bind, StateT.run_pure,
            pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure]
        refine Coupled3.eq hL_eq (hM_eq impl₀ s₀) (hM_eq impl₁ s₁)
          ((lookup_regSess_coupled (impl₀ := impl₀) (impl₁ := impl₁) (s₀ := s₀) (s₁ := s₁) hbk htH_f Ik).bind ?_)
        intro rL r₀ r₁ ⟨sIdx, kM, hrL1, hr01, hr11, hr12, hs0, hs1, hsIdx, hbk', hcL, hcM, hbM, hlfM, hsess_or⟩
        exact Coupled3.pure ⟨hr12, hs0, hs1, hbk', hcL, hcM, hbM, hlfM, ⟨Ik, hsess_or⟩,
          by simp only [↓reduceIte, hrL1, hr01, hr11]; exact ⟨sIdx, (prng.up σ Ik).1, kM, rfl, rfl, rfl, hsIdx⟩⟩
    · by_cases htH : (mo.tL.isSome && decide (ep = mo.tH)) = true
      · have hL_eq : compL = (($ᵗ Pt : ProbComp Pt) >>= fun Ir =>
            Pure.pure (((prng.up σ Ir).1, (prng.up σ Ir).2, none), hL)) := by
          simp only [compL, rootSlotL, hgt, heq, ↓reduceIte, htH, StateT.run_bind, StateT_lift_run,
            StateT.run_pure, pure_bind, bind_assoc, regSessOfSlot]
          rw [simulateQ_keySlotFixedImpl_sampleT]; simp [simulateQ_pure]
        have hM_eq : ∀ impl s, compM impl s = (($ᵗ Pt : ProbComp Pt) >>= fun Ir =>
            Pure.pure ((((prng.up σ Ir).1, (prng.up σ Ir).2, none), hM), s)) := fun impl s => by
          simp only [compM, rootFSMulti, hgt, heq, ↓reduceIte, htH, StateT.run_bind, StateT_lift_run,
            StateT.run_pure, pure_bind, bind_assoc, regSessOptMulti]
          rw [run_pubFsMultiImpl_sampleT]; simp [simulateQ_pure, StateT.run_pure]
        refine Coupled3.eq hL_eq (hM_eq impl₀ s₀) (hM_eq impl₁ s₁)
          (Coupled3.bind_same ($ᵗ Pt) fun Ir => Coupled3.pure ?_)
        refine ⟨rfl, rfl, rfl, hbk.mono_rem (by omega), rfl, rfl, rfl, rfl, ⟨Ik, Or.inl rfl⟩, ?_⟩
        simp [show ep ≠ t from heq]
      · have htH_f : (mo.tL.isSome && decide (ep = mo.tH)) = false := Bool.eq_false_iff.mpr htH
        rw [show compL = Pure.pure (((prng.up σ Ik).1, (prng.up σ Ik).2, none), hL) by simp [compL, rootSlotL, hgt, heq, htH_f, regSessOfSlot],
            show compM impl₀ s₀ = Pure.pure ((((prng.up σ Ik).1, (prng.up σ Ik).2, none), hM), s₀) by simp [compM, rootFSMulti, hgt, heq, htH_f, regSessOptMulti],
            show compM impl₁ s₁ = Pure.pure ((((prng.up σ Ik).1, (prng.up σ Ik).2, none), hM), s₁) by simp [compM, rootFSMulti, hgt, heq, htH_f, regSessOptMulti]]
        refine Coupled3.pure ⟨rfl, rfl, rfl, hbk.mono_rem (by omega), rfl, rfl, rfl, rfl, ⟨Ik, Or.inl rfl⟩, ?_⟩
        simp [show ep ≠ t from heq]

/-! ### 6. Initialization Coupling (`init_coupled3`) & `corrEPaper` Step Lemmas -/

private theorem SyncPaperMulti.hookBookInv {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {ℓ : ℕ}
    {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {Δcka M_sess t : ℕ} {tL : Option ℕ} {ks : ℕ → BitVec 256} {bs : ℕ → Bool} {phase1 : Bool} {rem : ℕ}
    {esL : SlotES Pt ℓ} {esM : MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hsync : SyncPaperMulti C Dh ℓ encPt encT idOf Δcka M_sess t tL ks bs phase1 rem esL esM tblM tblL) :
    HookBookInv M_sess t tL ks rem esL.h esM.h :=
  ⟨hsync.hsess, hsync.hnodup, hsync.hlen, hsync.hused, hsync.htblL_lk, hsync.htblM_lk⟩

private theorem init_coupled3 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (Δcka q M_sess t : ℕ) (hM : q + 1 ≤ M_sess) (tL : Option ℕ)
    (ks : ℕ → BitVec 256) (bs : ℕ → Bool) :
    let cka := dhScheme Dh
    let prng := rootPRNG C.F encPt
    let fs := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
    let mo : Mode := ⟨true, tL, t⟩
    let implF := PaperImpl C ℓ encT idOf false
    let implT := PaperImpl C ℓ encT idOf true
    let tbl0 : ℕ → SessHSt Pt ℓ := fun i => hInit (bs i) (.seed (ks i))
    let st0 := (fun (_ : ℕ) => false, tbl0)
    let phase1₀ := healedBy (none : Option ℕ) (2 + Δcka) t
    Coupled3
      (fun (rL : Option (PartyState _ _ _ _ _ × PartyState _ _ _ _ _) × LocalSlotState _ _ _ _)
           (r₀ r₁ : EState _ _ _ _ × ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))) =>
        ∃ vA vB, rL.1 = some (vA, vB) ∧ r₁.1 = r₀.1 ∧ r₀.2 = st0 ∧ r₁.2 = st0 ∧
          let gL : PaperCtxL Pt ℓ := { st := fun P => match P with | .A => vA | .B => vB, b := false }
          SyncPaperMulti C Dh ℓ encPt encT idOf Δcka M_sess t tL ks bs phase1₀ q
            { g := gL, h := rL.2 } r₀.1 tbl0 tbl0)
      (simulateQ (keySlotFixedImpl ks) ((initSlotLocal cka prng fs lam mo M_sess).run {}))
      ((simulateQ (pubFsMultiImpl implF) (initFSMultiRaw cka prng fs lam mo false)).run st0)
      ((simulateQ (pubFsMultiImpl implT) (initFSMultiRaw cka prng fs lam mo false)).run st0) := by
  intro cka prng fs mo implF implT tbl0 st0 phase1₀
  have hbk0 : HookBookInv M_sess t tL ks (q + 1) ({} : LocalHSt Pt) ({} : MultiHSt Pt) :=
    ⟨rfl, List.nodup_nil, by simpa using hM, fun _ => by simp, fun _ _ => by simp, fun _ _ => by simp⟩
  have hL_eq : simulateQ (keySlotFixedImpl ks) ((initSlotLocal cka prng fs lam mo M_sess).run {}) =
      (($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun kr =>
        ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun kc =>
          simulateQ (keySlotFixedImpl ks)
            ((do let (σ, k, sid) ← rootSlotL prng mo M_sess 0 lam (prng.init kr)
                 let idx? ← regSessOfSlot sid; return (σ, k, idx?)).run {}) >>= fun r =>
            Pure.pure (some (mkParties (cka.initA kc) (cka.initB kc) r.1.1
              (fs.initSender r.1.2.1, r.1.2.2) (fs.initReceiver r.1.2.1, r.1.2.2)), r.2)) := by
    simp only [initSlotLocal, StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
    rw [simulateQ_keySlotFixedImpl_sampleT]; refine bind_congr fun kr => ?_
    rw [simulateQ_keySlotFixedImpl_sampleT]; refine bind_congr fun kc => ?_; simp [simulateQ_bind]
  have hM_eq : ∀ impl,
      ((simulateQ (pubFsMultiImpl impl) (initFSMultiRaw cka prng fs lam mo false)).run st0) =
      (($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun kr =>
        ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun kc =>
          ((simulateQ (pubFsMultiImpl impl)
            ((do let (σ, kM, sid) ← rootFSMulti (SS := pSS) (RS := pRS) (M := LibsignalMsgPublicPart × Plain ℓ) prng mo 0 lam (prng.init kr)
                 let optIdx ← regSessOptMulti sid; return (σ, kM, optIdx)).run {})).run st0) >>= fun r =>
            let ssv0 : pSS ⊕ ℕ := match r.1.1.2.2 with | none => .inl (fs.initSender r.1.1.2.1) | some sIdx => .inr sIdx
            let rsv0 : pRS ⊕ ℕ := match r.1.1.2.2 with | none => .inl (fs.initReceiver r.1.1.2.1) | some sIdx => .inr sIdx
            let pAB := mkParties (T := Pt) (cka.initA kc) (cka.initB kc) r.1.1.1 ssv0 rsv0
            Pure.pure (({ g := { st := fun | .A => pAB.1 | .B => pAB.2, b := false }, h := r.1.2 } : MultiES Pt ℓ), r.2)) := fun impl => by
    dsimp only [initFSMultiRaw]
    rw [run_pubFsMultiImpl_sampleT]; refine bind_congr fun kr => ?_
    rw [run_pubFsMultiImpl_sampleT]; refine bind_congr fun kc => ?_
    simp only [StateT.run_bind, simulateQ_bind, bind_assoc]
    refine bind_congr fun ⟨⟨⟨_, _, _⟩, _⟩, _⟩ => ?_
    simp only [StateT.run_pure, simulateQ_pure, pure_bind]
    exact bind_congr fun ⟨⟨_, _⟩, _⟩ => rfl
  refine Coupled3.eq hL_eq (hM_eq implF) (hM_eq implT)
    (Coupled3.bind_same ($ᵗ (BitVec 256)) fun kr => Coupled3.bind_same ($ᵗ (BitVec 256)) fun kc => ?_)
  refine (root_regSessOpt_coupled (impl₀ := implF) (impl₁ := implT) (s₀ := st0) (s₁ := st0)
    prng hbk0 (fun _ _ => rfl) lam (prng.init kr)).bind ?_
  rintro ⟨⟨σL, kL, idxL⟩, hL'⟩ ⟨⟨⟨σ0, k0, idx0⟩, hM0⟩, s0'⟩ ⟨⟨⟨σ1, k1, idx1⟩, hM1⟩, s1'⟩
    ⟨hr12, hs0, hs1, hbk', hcL, hcM, hbM, hlfM, _, hbranch⟩
  dsimp only at hr12 hs0 hs1 hbk' hcL hcM hbM hlfM hbranch ⊢; subst hr12 hs0 hs1
  have hvR_hi_mk : ∀ {SSv RSv : Type} (sA : SSv) (rB : RSv) (P : Party) (ep : ℕ),
      let p := mkParties (cka.initA kc) (cka.initB kc) σL sA rB
      let vp : PartyState _ Pt RootKey SSv RSv := match P with | .A => p.1 | .B => p.2
      vp.tcur < ep ∨ P.sendsIn ep = true → vp.vR ep = none := fun sA rB P ep h => by
    cases P
    · dsimp [mkParties] at h ⊢
      by_cases hep0 : ep = 0
      · subst hep0
        rcases h with hlt | hs
        · omega
        · dsimp [Party.sendsIn, Party.senderOf] at hs; cases hs
      · simp [hep0]
    · rfl
  by_cases ht0 : 0 = t
  · subst ht0; simp only [↓reduceIte] at hbranch
    rcases hbranch with ⟨sIdx, σ', kM, heqL, heq0, heq1, hsIdx_lt⟩
    rcases Prod.mk.inj heqL with ⟨rfl, hkL⟩; rcases Prod.mk.inj hkL with ⟨rfl, rfl⟩
    rcases Prod.mk.inj heq0 with ⟨rfl, hk0⟩; rcases Prod.mk.inj hk0 with ⟨rfl, rfl⟩
    rcases Prod.mk.inj heq1 with ⟨rfl, hk1⟩; rcases Prod.mk.inj hk1 with ⟨rfl, rfl⟩
    refine Coupled3.pure ⟨_, _, rfl, rfl, rfl, rfl,
      { habL := rfl, habM := rfl, hwinL := rfl, hwinM := rfl, hbL := rfl, hbM := rfl, herase := rfl
        htrans_ep := fun _ h => (by cases h), hlf := fun _ => hlfM, hhealed := id, htbl_eq := fun _ => rfl
        hidL := fun P => (by cases P <;> rfl), hidM := fun P => (by cases P <;> rfl)
        htcurL := fun P => (by cases P <;> rfl), htcurM := fun P => (by cases P <;> rfl)
        hγ := fun P => (by cases P <;> rfl), hroot := fun P => (by cases P <;> rfl), hckaMsg := fun P => (by cases P <;> rfl)
        hvS := fun P => by cases P with | A => rfl | B => exact ⟨rfl, hsIdx_lt, rfl, le_rfl⟩
        hvR_hi := fun P ep h => ⟨hvR_hi_mk _ _ P ep h, hvR_hi_mk _ _ P ep (by cases P <;> exact h)⟩
        hvR_ne := fun P ep hep => by cases P <;> simp [mkParties, hep]
        hvR_eq := fun P => by cases P with | A => exact ⟨sIdx, rfl, rfl, hsIdx_lt, le_rfl, rfl⟩ | B => rfl
        hsess := hbk'.hsess, hnodup := hbk'.hnodup, hlen := hbk'.hlen, hused := hbk'.hused
        htH_empty := fun _ hlt => by dsimp [mkParties] at hlt; omega
        htblL_lk := hbk'.htblL_lk, htblM_lk := hbk'.htblM_lk
        hcache_ne := fun _ _ => by dsimp; rw [hcL, hcM]
        hcache_lt := fun hlt => by dsimp [mkParties] at hlt; omega
        hcache_eq := by dsimp; rw [hcL, hcM]
        hbook_out := fun _ _ => ⟨by dsimp; rw [hbM], rfl, fun _ => rfl⟩
        hbook_in := fun i _ => by
          dsimp [mkParties, Party.receiverOf, Party.senderOf, Party.other]
          rw [show (hM1.book i).getD {} = {} by rw [hbM]; rfl,
              show (if sIdx = i then fs.initReceiver (ks sIdx) else fs.initReceiver (ks i)) = fs.initReceiver (ks i) by
                split_ifs with h <;> [subst h; skip] <;> rfl]
          refine ⟨fs.initSender (ks i), activeSessInv_init C ℓ encT idOf phase1₀ (ks i) (bs i), fun _ => rfl, fun P ss hv => ?_⟩
          cases P with
          | A => cases hv
          | B => simp only [Option.some.injEq, Prod.mk.injEq] at hv; rcases hv with ⟨hss, hi⟩; subst hi; exact hss }⟩
  · simp only [ht0, ↓reduceIte] at hbranch
    rcases hbranch with ⟨σ', k, heqL, heq0, heq1, rfl, rfl⟩
    rcases Prod.mk.inj heqL with ⟨rfl, hkL⟩; rcases Prod.mk.inj hkL with ⟨rfl, rfl⟩
    rcases Prod.mk.inj heq0 with ⟨rfl, hk0⟩; rcases Prod.mk.inj hk0 with ⟨rfl, rfl⟩
    rcases Prod.mk.inj heq1 with ⟨rfl, hk1⟩; rcases Prod.mk.inj hk1 with ⟨rfl, rfl⟩
    refine Coupled3.pure ⟨_, _, rfl, rfl, rfl, rfl,
      { habL := rfl, habM := rfl, hwinL := rfl, hwinM := rfl, hbL := rfl, hbM := rfl, herase := rfl
        htrans_ep := fun _ h => (by cases h), hlf := fun _ => rfl, hhealed := id, htbl_eq := fun _ => rfl
        hidL := fun P => (by cases P <;> rfl), hidM := fun P => (by cases P <;> rfl)
        htcurL := fun P => (by cases P <;> rfl), htcurM := fun P => (by cases P <;> rfl)
        hγ := fun P => (by cases P <;> rfl), hroot := fun P => (by cases P <;> rfl), hckaMsg := fun P => (by cases P <;> rfl)
        hvS := fun P => by cases P <;> rfl
        hvR_hi := fun P ep h => ⟨hvR_hi_mk _ _ P ep h, hvR_hi_mk _ _ P ep (by cases P <;> exact h)⟩
        hvR_ne := fun P ep _ => by
          cases P with
          | A => dsimp [mkParties]; split_ifs <;> simp
          | B => rfl
        hvR_eq := fun P => by cases P <;> simp [mkParties, Ne.symm ht0]
        hsess := rfl, hnodup := List.nodup_nil, hlen := (by dsimp; omega), hused := fun _ => by simp
        htH_empty := fun _ _ => rfl, htblL_lk := fun _ _ => (by simp), htblM_lk := fun _ _ => by simp
        hcache_ne := fun _ _ => rfl, hcache_lt := fun _ => ⟨rfl, rfl⟩, hcache_eq := rfl
        hbook_out := fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩, hbook_in := fun _ hi => by simp at hi }⟩

/-! ### 7. Oracle Step Couplings (`challE`, `corrEPaper`, `vSend`/`transmitE`, `vRecv`/`deliverE`/`injectE`/`deliverForgeE`) -/

private theorem eraseSt_corrAllowedPaper {St₁ St₂ Msg C : Type}
    {g₁ : GameState St₁ Msg C} {g₂ : GameState St₂ Msg C}
    (h : eraseSt g₁ = eraseSt g₂) (P : Party) :
    g₁.corrAllowedPaper P = g₂.corrAllowedPaper P := by
  have h1 : g₁.corrAllowedPaper P = (eraseSt g₁).corrAllowedPaper P := rfl
  have h2 : g₂.corrAllowedPaper P = (eraseSt g₂).corrAllowedPaper P := rfl
  rw [h1, h2, h]

private theorem epMgmt_win_eq_of_some {St Msg C : Type} {g s₁ : GameState St Msg C}
    {Δ qep : ℕ} {P : Party} {fresh : Bool} (hep : g.epMgmt Δ qep P fresh = some s₁) : s₁.win = g.win := by
  unfold GameState.epMgmt at hep; split_ifs at hep <;> simp only [Option.some.injEq] at hep <;> subst hep <;> rfl

private theorem epMgmt_b_eq_of_some {St Msg C : Type} {g s₁ : GameState St Msg C}
    {Δ qep : ℕ} {P : Party} {fresh : Bool} (hep : g.epMgmt Δ qep P fresh = some s₁) : s₁.b = g.b := by
  unfold GameState.epMgmt at hep; split_ifs at hep <;> simp only [Option.some.injEq] at hep <;> subst hep <;> rfl

private theorem epMgmt_trans_eq_of_some {St Msg C : Type} {g s₁ : GameState St Msg C}
    {Δ qep : ℕ} {P : Party} {fresh : Bool} (hep : g.epMgmt Δ qep P fresh = some s₁) : s₁.trans = g.trans := by
  unfold GameState.epMgmt at hep; split_ifs at hep <;> simp only [Option.some.injEq] at hep <;> subst hep <;> rfl

private theorem epMgmt_map_eraseSt {St Msg C : Type}
    (g : GameState St Msg C) (Δ qep : ℕ) (P : Party) (fresh : Bool) :
    (g.epMgmt Δ qep P fresh).map eraseSt = (eraseSt g).epMgmt Δ qep P fresh := by
  have hep : (eraseSt g).epoch P = g.epoch P := rfl
  have hsc : (eraseSt g).safeCh Δ P = g.safeCh Δ P := rfl
  unfold GameState.epMgmt
  simp only [hep, hsc]
  split_ifs <;> rfl

private theorem eraseSt_epMgmt_sync {St₁ St₂ Msg C : Type}
    {g₁ : GameState St₁ Msg C} {g₂ : GameState St₂ Msg C}
    (h : eraseSt g₁ = eraseSt g₂) (Δ qep : ℕ) (P : Party) (fresh : Bool) :
    (g₁.epMgmt Δ qep P fresh).map eraseSt = (g₂.epMgmt Δ qep P fresh).map eraseSt := by
  rw [epMgmt_map_eraseSt, epMgmt_map_eraseSt, h]

private def EpochQepInv {St Msg C : Type} (qep : ℕ) (g : GameState St Msg C) : Prop :=
  ∀ P : Party, g.epoch P ≤ qep + 1 ∧ (g.epoch P = qep + 1 → P.sendsIn (qep + 1) = false)

private theorem sendsIn_succ_true_of_false (P : Party) (ep : ℕ) (h : P.sendsIn ep = false) :
    P.sendsIn (ep + 1) = true := by
  cases P <;>
    simp only [Party.sendsIn, beq_eq_false_iff_ne, beq_iff_eq] at h ⊢ <;>
    omega

private theorem epochQepInv_init {St Msg C : Type} (qep : ℕ) (st : Party → St) (b : Bool) :
    EpochQepInv qep ({ st := st, b := b } : GameState St Msg C) :=
  fun _ => ⟨Nat.zero_le _, fun h => by dsimp at h; omega⟩

private theorem epochQepInv_epMgmt {St Msg C : Type} {qep Δ : ℕ} {g s₁ : GameState St Msg C}
    {P : Party} {fresh : Bool}
    (hqep : EpochQepInv qep g) (hep : g.epMgmt Δ qep P fresh = some s₁) :
    EpochQepInv qep s₁ := by
  unfold GameState.epMgmt at hep
  split_ifs at hep with hs hgt hb hgt2 <;> simp only [Option.some.injEq] at hep
  · subst hep
    intro Q
    by_cases hQP : Q = P
    · subst hQP
      simp only [GameState.leak, Function.update_self]
      exact ⟨by omega, fun h => by omega⟩
    · simp only [GameState.leak, Function.update_of_ne hQP]
      exact hqep Q
  · subst hep
    intro Q
    by_cases hQP : Q = P
    · subst hQP
      simp only [Function.update_self]
      exact ⟨by omega, fun h => by omega⟩
    · simp only [Function.update_of_ne hQP]
      exact hqep Q
  · subst hep; exact hqep

private theorem epochQepInv_afterCorr {St Msg C : Type} {qep : ℕ} {g : GameState St Msg C}
    (shift? : Option ℕ) (P : Party) (hqep : EpochQepInv qep g) :
    EpochQepInv qep (afterCorrOpt shift? g P) := by
  intro Q; rw [(afterCorrOpt_props shift? g P).2.2.2.1]; exact hqep Q

private theorem epochQepInv_record {St Msg C : Type} {qep Δ : ℕ} {g : GameState St Msg C}
    (P : Party) (st' : St) (r : Record Msg C) (isChall : Bool) (hqep : EpochQepInv qep g) :
    EpochQepInv qep (g.record Δ P st' r isChall) := hqep

private theorem epochQepInv_vRecv_le {St Msg C : Type} {qep ep : ℕ} {g : GameState St Msg C}
    {P : Party} (hqep : EpochQepInv qep g) (hs : P.sendsIn ep = false)
    (hle : ep ≤ g.epoch P + 1) :
    ep ≤ qep + 1 := by
  obtain ⟨h1, h2⟩ := hqep P
  by_cases heq : g.epoch P = qep + 1
  · have hsf := h2 heq
    have hst := sendsIn_succ_true_of_false P (qep + 1) hsf
    by_cases hep2 : ep = qep + 2
    · subst hep2; rw [hst] at hs; cases hs
    · omega
  · omega

private theorem epochQepInv_accept {St Msg C : Type} {qep : ℕ} {g : GameState St Msg C}
    (P : Party) (st' : St) (pos : Pos)
    (hqep : EpochQepInv qep g) (hs : P.sendsIn pos.epoch = false) (hle : pos.epoch ≤ qep + 1) :
    EpochQepInv qep (g.accept P st' pos) := by
  intro Q
  by_cases hQP : Q = P
  · subst hQP
    dsimp only [GameState.accept, GameState.delete]
    rw [Function.update_self]
    refine ⟨Nat.max_le.mpr ⟨(hqep Q).1, hle⟩, fun hmax => ?_⟩
    by_cases hpe : pos.epoch = qep + 1
    · rwa [← hpe]
    · have hge : g.epoch Q = qep + 1 := by have := (hqep Q).1; omega
      exact (hqep Q).2 hge
  · dsimp only [GameState.accept, GameState.delete]
    rw [Function.update_of_ne hQP]
    exact hqep Q


@[simp]
private theorem liftH_run {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γv T Sv SSv RSv M E α : Type}
    (x : HM tspec HS α) (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :
    (liftH x).run es = (x.run es.h >>= fun p => pure (p.1, { es with h := p.2 })) := rfl

/-! ### 8. `startSend_coupled3` and `startRecv_coupled3` -/

private theorem startRecv_coupled3 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
    {impl₀ impl₁ : PaperFsImpl Pt ℓ}
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (Δcka M_sess t ep rem' : ℕ) (tL : Option ℕ) (ks : ℕ → BitVec 256)
    (ctxL : _) (ctxM : _) (P : Party) {hL : LocalHSt Pt} {hM : MultiHSt Pt}
    {s₀ s₁ : (ℕ → Bool) × (ℕ → SessHSt Pt ℓ)}
    (hbk : HookBookInv M_sess t tL ks (rem' + 1) hL hM) (hcache_ne : ∀ ep', ep' ≠ t →
      match hL.loc.cache ep' with
      | none => hM.cache ep' = none
      | some (Tc, σc, k, idx?) => idx? = none ∧ hM.cache ep' = some (Tc, σc, k, none))
    (hcache_eq :
      match hL.loc.cache t with
      | none => hM.cache t = none
      | some (Tc, σc, k, idx?) =>
        ∃ sIdx kM, idx? = some sIdx ∧ k = ks sIdx ∧ sIdx < hM.sessions.length ∧
          hM.cache t = some (Tc, σc, kM, some sIdx))
    (γ : CryptoGames.CKA.DDH.State (BitVec 256) Pt) (σ : RootKey) (Tn : Pt) :
    let cka := dhScheme Dh
    let prng := rootPRNG C.F encPt
    let fs := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
    let mo : Mode := ⟨true, tL, t⟩
    Coupled3 (fun (rL : Option (Option (CryptoGames.CKA.DDH.State (BitVec 256) Pt × RootKey ×
              (pRS × Option ℕ))) × LocalHSt Pt)
           (r₀ r₁ : (Option (Option (CryptoGames.CKA.DDH.State (BitVec 256) Pt × RootKey ×
              (pRS ⊕ ℕ))) × MultiHSt Pt) ×
              ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))) =>
        r₁.1.2 = r₀.1.2 ∧ r₀.2 = s₀ ∧ r₁.2 = s₁ ∧
        HookBookInv M_sess t tL ks rem' rL.2 r₀.1.2 ∧
        rL.2.loc.cache = hL.loc.cache ∧ r₀.1.2.cache = hM.cache ∧
        r₀.1.2.book = hM.book ∧ r₀.1.2.lfWin = hM.lfWin ∧
        (∃ J, r₀.1.2.sessions = hM.sessions ∨ ((tL.isSome && decide (t = mo.tH)) = false ∧ r₀.1.2.sessions = hM.sessions ++ [J])) ∧
        ((rL.1 = none ∧ r₀.1.1 = none ∧ r₁.1.1 = none ∧ rL.2 = hL ∧ r₀.1.2 = hM) ∨
         (rL.1 = some none ∧ r₀.1.1 = some none ∧ r₁.1.1 = some none ∧ rL.2 = hL ∧ r₀.1.2 = hM) ∨
         (ep = t ∧ ∃ γ' σ' sIdx,
            rL.1 = some (some (γ', σ', (fs.initReceiver (ks sIdx), some sIdx))) ∧
            r₀.1.1 = some (some (γ', σ', .inr sIdx)) ∧
            r₁.1.1 = some (some (γ', σ', .inr sIdx)) ∧
            sIdx < r₀.1.2.sessions.length) ∨
         (ep ≠ t ∧ ∃ γ' σ' k, rL.1 = some (some (γ', σ', (fs.initReceiver k, none))) ∧
            r₀.1.1 = some (some (γ', σ', .inl (fs.initReceiver k))) ∧
            r₁.1.1 = some (some (γ', σ', .inl (fs.initReceiver k))) ∧
            rL.2 = hL ∧ r₀.1.2 = hM)))
      (simulateQ (keySlotFixedImpl ks)
        (((hooksSlotLocal cka prng fs mo M_sess).startRecv ctxL P ep γ σ Tn).run hL))
      ((simulateQ (pubFsMultiImpl impl₀)
        (((hooksFSMulti cka prng fs Δcka mo false false).startRecv ctxM P ep γ σ Tn).run hM)).run s₀)
      ((simulateQ (pubFsMultiImpl impl₁)
        (((hooksFSMulti cka prng fs Δcka mo false true).startRecv ctxM P ep γ σ Tn).run hM)).run s₁) := by
  intro cka prng fs mo
  have hbk' : HookBookInv M_sess t tL ks rem' hL hM := hbk.mono_rem (Nat.le_succ rem')
  by_cases hep : ep = t
  · subst hep
    have hsplit : (hL.loc.cache ep = none ∧ hM.cache ep = none ∨ ∃ Tc σc k idx? kM sIdx,
          hL.loc.cache ep = some (Tc, σc, k, idx?) ∧ hM.cache ep = some (Tc, σc, kM, sIdx) ∧ Tc ≠ Tn) ∨
        (∃ Tc σc sIdx kM, hL.loc.cache ep = some (Tc, σc, ks sIdx, some sIdx) ∧
          hM.cache ep = some (Tc, σc, kM, some sIdx) ∧ Tc = Tn ∧ sIdx < hM.sessions.length) := by
      cases hcL : hL.loc.cache ep with
      | none => rw [hcL] at hcache_eq; exact Or.inl (Or.inl ⟨rfl, hcache_eq⟩)
      | some entry =>
        rcases entry with ⟨Tc, σc, k, idx?⟩; rw [hcL] at hcache_eq
        rcases hcache_eq with ⟨sIdx, kM, rfl, rfl, hsIdx_lt, hcM⟩
        by_cases hT : Tc = Tn
        · exact Or.inr ⟨Tc, σc, sIdx, kM, rfl, hcM, hT, hsIdx_lt⟩
        · exact Or.inl (Or.inr ⟨Tc, σc, ks sIdx, some sIdx, kM, some sIdx, rfl, hcM, hT⟩)
    rcases hsplit with hm_cases | ⟨Tc, σc, sIdx, kM, hcL, hcM, hT, hsIdx_lt⟩
    · by_cases htH : (mo.tL.isSome && decide (ep = mo.tH)) = true
      · rcases hm_cases with ⟨hcL, hcM⟩ | ⟨Tc, σc, k, idx?, kM, optIdx, hcL, hcM, hT⟩ <;> (
          dsimp only [hooksSlotLocal, hooksFSMulti]
          simp [StateT.run_bind, StateT.run_get, hcL, hcM, show mo.auth = true from rfl,
            show mo.tStar = ep from rfl, htH, StateT.run_pure, simulateQ_pure, *]
          exact Coupled3.pure ⟨rfl, rfl, rfl, hbk', rfl, rfl, rfl, rfl, ⟨Tn, Or.inl rfl⟩,
            Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩)
      · have htH_f : (mo.tL.isSome && decide (ep = mo.tH)) = false := Bool.eq_false_iff.mpr htH
        let kk := cka.receive γ Tn
        have hL_eq : simulateQ (keySlotFixedImpl ks)
            (((hooksSlotLocal cka prng fs mo M_sess).startRecv ctxL P ep γ σ Tn).run hL) =
            (simulateQ (keySlotFixedImpl ks)
              ((do let k' ← lookupSlotFL M_sess kk.2; let idx ← regSessSlot kk.2; return (k', idx)).run hL) >>=
              fun r => Pure.pure (some (some (kk.1, (prng.up σ kk.2).1, (fs.initReceiver r.1.1, some r.1.2))), r.2)) := by
          rcases hm_cases with ⟨hcL, _⟩ | ⟨Tc, σc, k, idx?, _, _, hcL, _, hT⟩ <;> (
            dsimp only [hooksSlotLocal]; rw [StateT.run_bind, StateT.run_get]
            simp only [pure_bind, hcL, show mo.auth = true from rfl, show mo.tStar = ep from rfl,
              Bool.true_and, decide_true, ↓reduceIte, htH_f, Bool.false_eq_true, *]
            simp only [StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind, kk])
        have hM_eq : ∀ impl la (s : (ℕ → Bool) × (ℕ → SessHSt Pt ℓ)),
            ((simulateQ (pubFsMultiImpl impl)
              (((hooksFSMulti cka prng fs Δcka mo false la).startRecv ctxM P ep γ σ Tn).run hM)).run s) =
            (((simulateQ (pubFsMultiImpl impl)
              ((do let kM ← lookupMultiF (SS := pSS) (RS := pRS) (M := LibsignalMsgPublicPart × Plain ℓ) kk.2
                   let sIdx ← regSessMulti kk.2
                   return (kM, sIdx)).run hM)).run s) >>=
              fun r => Pure.pure ((some (some (kk.1, (prng.up σ kk.2).1, .inr r.1.1.2)), r.1.2), r.2)) := by
          intro impl la s
          rcases hm_cases with ⟨_, hcM⟩ | ⟨Tc, σc, _, _, kM, optIdx, _, hcM, hT⟩ <;> (
            dsimp only [hooksFSMulti]; rw [StateT.run_bind, StateT.run_get]
            simp only [pure_bind, hcM, Bool.false_eq_true, ↓reduceIte,
              show mo.auth = true from rfl, show mo.tStar = ep from rfl, Bool.true_and, decide_true, htH_f, *]
            simp only [StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind, kk])
        refine Coupled3.eq hL_eq (hM_eq impl₀ false s₀) (hM_eq impl₁ true s₁)
          ((lookup_regSess_coupled (impl₀ := impl₀) (impl₁ := impl₁) (s₀ := s₀) (s₁ := s₁)
            hbk htH_f kk.2).bind ?_)
        intro rL r₀ r₁ ⟨sIdx, kM, hrL1, hr01, hr11, hr12, hs0, hs1, hsIdx, hbk2, hcL, hcM, hbM, hlfM, hsess_or⟩
        exact Coupled3.pure ⟨hr12, hs0, hs1, hbk2, hcL, hcM, hbM, hlfM, ⟨kk.2, hsess_or.imp id fun h => ⟨htH_f, h⟩⟩,
          Or.inr (Or.inr (Or.inl ⟨rfl, kk.1, (prng.up σ kk.2).1, sIdx, by simp [hrL1], by simp [hr01], by simp [hr11], hsIdx⟩))⟩
    · dsimp only [hooksSlotLocal, hooksFSMulti]
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hcL, hcM, hT, ↓reduceIte, StateT.run_pure, simulateQ_pure]
      exact Coupled3.pure ⟨rfl, rfl, rfl, hbk', rfl, rfl, rfl, rfl, ⟨Tn, Or.inl rfl⟩,
        Or.inr (Or.inr (Or.inl ⟨trivial, (cka.receive γ Tn).1, σc, sIdx, rfl, rfl, rfl, hsIdx_lt⟩))⟩
  · have hc_sync := hcache_ne ep hep
    cases hcL : hL.loc.cache ep with
    | none =>
      rw [hcL] at hc_sync; dsimp only [hooksSlotLocal, hooksFSMulti, mo]
      simp [StateT.run_bind, StateT.run_get, hcL, hc_sync, hep, StateT.run_pure, simulateQ_pure]
      exact Coupled3.pure ⟨rfl, rfl, rfl, hbk', rfl, rfl, rfl, rfl, ⟨Tn, Or.inl rfl⟩, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)⟩
    | some entry =>
      rcases entry with ⟨Tc, σc, k, idx?⟩; rw [hcL] at hc_sync; rcases hc_sync with ⟨rfl, hcM⟩
      by_cases hT : Tc = Tn
      · dsimp only [hooksSlotLocal, hooksFSMulti]
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hcL, hcM, hT, ↓reduceIte, StateT.run_pure, simulateQ_pure]
        exact Coupled3.pure ⟨rfl, rfl, rfl, hbk', rfl, rfl, rfl, rfl, ⟨Tn, Or.inl rfl⟩,
          Or.inr (Or.inr (Or.inr ⟨hep, (cka.receive γ Tn).1, σc, k, rfl, rfl, rfl, rfl, rfl⟩))⟩
      · dsimp only [hooksSlotLocal, hooksFSMulti, mo]
        simp [StateT.run_bind, StateT.run_get, hcL, hcM, hT, hep, StateT.run_pure, simulateQ_pure]
        exact Coupled3.pure ⟨rfl, rfl, rfl, hbk', rfl, rfl, rfl, rfl, ⟨Tn, Or.inl rfl⟩, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)⟩


private theorem map_withPub_rejected {ℓ : ℕ} (p : LibsignalMsgPublicPart) :
    withPub p (ReceiveResult.rejected : ReceiveResult (Plain ℓ)) =
      ReceiveResult.rejected := rfl

private theorem map_withPub_accepted {ℓ : ℕ} (p : LibsignalMsgPublicPart) (idx : ℕ) (m : Plain ℓ) :
    withPub p (ReceiveResult.accepted idx (some m)) =
      ReceiveResult.accepted idx (some (p, m)) := rfl

private theorem hdr_ct_beq_eq {Pt : Type} [DecidableEq Pt] (x y : Header Pt × (pCt)) :
    @BEq.beq _ (@instBEqProd (Header Pt) (pCt) inferInstance instBEqOfDecidableEq) x y =
      (x == y) := by
  rw [hdr_ct_beq_eq_decide, hdr_ct_beq_eq_decide]

/-! ### 7B. `vSend` and `transmitE` Step Couplings -/

private theorem epMgmt_sendsIn_true {St Msg C : Type} {g s₁ : GameState St Msg C}
    {Δ qep : ℕ} {P : Party} {bad : Bool}
    (hs : P.sendsIn (g.epoch P + 1) = true) (hep : g.epMgmt Δ qep P bad = some s₁) :
    s₁.epoch = Function.update g.epoch P (g.epoch P + 1) :=
  (epMgmt_some_sendsIn hep hs).2.1

private theorem epMgmt_sendsIn_false {St Msg C : Type} {g s₁ : GameState St Msg C}
    {Δ qep : ℕ} {P : Party} {bad : Bool}
    (hs : P.sendsIn (g.epoch P + 1) = false) (hep : g.epMgmt Δ qep P bad = some s₁) :
    s₁ = g :=
  (epMgmt_some_not_sendsIn hep hs).2

private theorem eraseSt_record_eq {St₁ St₂ Msg C : Type}
    {s₁ : GameState St₁ Msg C} {s₂ : GameState St₂ Msg C}
    (h : eraseSt s₁ = eraseSt s₂) (Δ : ℕ) (P : Party) (st₁ : St₁) (st₂ : St₂)
    (r : Record Msg C) (isChall : Bool) :
    eraseSt (s₁.record Δ P st₁ r isChall) = eraseSt (s₂.record Δ P st₂ r isChall) := by
  cases s₁; cases s₂
  dsimp only [eraseSt] at h
  injection h
  subst_vars
  rfl

private theorem sampleOptCoins_coupled3 {Pt Sig : Type} {ℓ : ℕ}
    {impl₀ impl₁ : PaperFsImpl Pt ℓ}
    (ks : ℕ → BitVec 256) (r : Option (BitVec 256)) (hL : LocalSlotState Pt Sig (BitVec 256) Pt)
    (hM : FSMultiState Pt Sig (BitVec 256) Pt (pCt)) (s₀ s₁ : (ℕ → Bool) × (ℕ → SessHSt Pt ℓ)) :
    Coupled3 (fun (rL : BitVec 256 × LocalSlotState Pt Sig (BitVec 256) Pt)
           (r₀ r₁ : (BitVec 256 × FSMultiState Pt Sig (BitVec 256) Pt (pCt)) ×
             ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))) =>
        r₀.1.1 = rL.1 ∧ r₁.1.1 = rL.1 ∧
        rL.2 = hL ∧ r₀.1.2 = hM ∧ r₁.1.2 = hM ∧ r₀.2 = s₀ ∧ r₁.2 = s₁)
      (simulateQ (keySlotFixedImpl ks)
        ((match r with | some c => pure c | none => StateT.lift (sampleT (BitVec 256))).run hL))
      ((simulateQ (pubFsMultiImpl impl₀) ((match r with
          | some c => pure c
          | none => StateT.lift (sampleT (tspec := FSMultiSpec (pSS) (pRS) Pt (LibsignalMsgPublicPart × Plain ℓ) (pCt)) (BitVec 256))).run hM)).run s₀)
      ((simulateQ (pubFsMultiImpl impl₁) ((match r with
          | some c => pure c
          | none => StateT.lift (sampleT (tspec := FSMultiSpec (pSS) (pRS) Pt (LibsignalMsgPublicPart × Plain ℓ) (pCt)) (BitVec 256))).run hM)).run s₁) := by
  cases r with
  | some c =>
    simp only [StateT.run_pure, simulateQ_pure]
    exact Coupled3.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | none =>
    simp only [StateT.run_lift]
    rw [simulateQ_keySlotFixedImpl_sampleT, run_pubFsMultiImpl_sampleT, run_pubFsMultiImpl_sampleT]
    simp only [simulateQ_pure, StateT.run_pure]
    exact Coupled3.bind_same ($ᵗ (BitVec 256)) fun _ =>
      Coupled3.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

section VSendHooksEq

variable {Pt : Type} [DecidableEq Pt] [SampleableType Pt] {ℓ : ℕ}
  (cka : CKAScheme (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt)
  (prng : PRFPRNG RootKey RootKey Pt CryptoGames.Ratchet.ChainKey)
  (fs : FSAEADScheme (BitVec 256) (pSS) (pRS) (Header Pt) (LibsignalMsgPublicPart × Plain ℓ) (pCt))

private theorem hooksSlotLocal_startSend_eq (mo : Mode) (M_sess : ℕ) (ctx : PaperCtxL Pt ℓ)
    (P : Party) (ep : ℕ) (γ : CryptoGames.CKA.DDH.State (BitVec 256) Pt) (σ : RootKey)
    (r : Option (BitVec 256)) :
    (hooksSlotLocal cka prng fs mo M_sess).startSend ctx P ep γ σ r =
    ((match r with
      | some c => pure c
      | none => StateT.lift (sampleT (tspec := multiSessSpec (keySlotSpec (BitVec 256))) (BitVec 256))) >>=
      fun coins => (hooksSlotLocal cka prng fs mo M_sess).startSend ctx P ep γ σ (some coins)) := by
  cases r <;> (dsimp only [hooksSlotLocal]; simp only [pure_bind])

private theorem hooksFSMulti_startSend_eq (Δcka : ℕ) (mo : Mode) (gMain la : Bool)
    (ctx : PaperCtxM Pt ℓ) (P : Party) (ep : ℕ) (γ : CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (σ : RootKey) (r : Option (BitVec 256)) :
    (hooksFSMulti cka prng fs Δcka mo gMain la).startSend ctx P ep γ σ r =
    ((match r with
      | some c => pure c
      | none => StateT.lift (sampleT (tspec := FSMultiSpec (pSS) (pRS) Pt (LibsignalMsgPublicPart × Plain ℓ) (pCt)) (BitVec 256))) >>=
      fun coins => (hooksFSMulti cka prng fs Δcka mo gMain la).startSend ctx P ep γ σ (some coins)) := by
  cases r <;> (dsimp only [hooksFSMulti]; simp only [pure_bind])

private theorem hooksSlotLocal_startSend_some_eq (mo : Mode) (M_sess : ℕ) (ctx : PaperCtxL Pt ℓ)
    (P : Party) (ep : ℕ) (γ : CryptoGames.CKA.DDH.State (BitVec 256) Pt) (σ : RootKey)
    (coins : BitVec 256) :
    (hooksSlotLocal cka prng fs mo M_sess).startSend ctx P ep γ σ (some coins) =
    ((do let (σ', k, sid) ← rootSlotL prng mo M_sess ep (cka.send γ coins).2.2 σ
         let idx? ← regSessOfSlot sid; return (σ', k, idx?)) >>= fun ⟨σ', k, idx?⟩ => do
      modify fun s => { s with loc := { s.loc with cache := Function.update s.loc.cache ep (some ((cka.send γ coins).2.1, σ', k, idx?)) } }
      return some ((cka.send γ coins).1, (cka.send γ coins).2.1, σ', (fs.initSender k, idx?))) := by
  dsimp only [hooksSlotLocal]; simp only [pure_bind, bind_assoc]

private theorem hooksFSMulti_startSend_some_eq (Δcka : ℕ) (mo : Mode) (gMain la : Bool)
    (ctx : PaperCtxM Pt ℓ) (P : Party) (ep : ℕ) (γ : CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (σ : RootKey) (coins : BitVec 256) :
    (hooksFSMulti cka prng fs Δcka mo gMain la).startSend ctx P ep γ σ (some coins) =
    ((do let (σ', k, sid) ← rootFSMulti prng mo ep (cka.send γ coins).2.2 σ
         let idx? ← regSessOptMulti sid; return (σ', k, idx?)) >>= fun ⟨σ', k, idx?⟩ => do
      modify fun s => { s with cache := Function.update s.cache ep (some ((cka.send γ coins).2.1, σ', k, idx?)) }
      return some ((cka.send γ coins).1, (cka.send γ coins).2.1, σ',
        match idx? with | none => .inl (fs.initSender k) | some sIdx => .inr sIdx)) := by
  dsimp only [hooksFSMulti]; simp only [pure_bind, bind_assoc]; rfl

end VSendHooksEq

section SyncRecordHelpers

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
  {Δcka M_sess t : ℕ} {tL : Option ℕ} {ks : ℕ → BitVec 256} {bs : ℕ → Bool}

private theorem hbook_after_reg_at_t {phase1 : Bool} {rem : ℕ}
    {esL : SlotES Pt ℓ} {esM : MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hsync : SyncPaperMulti C Dh ℓ encPt encT idOf Δcka M_sess t tL ks bs phase1 rem esL esM tblM tblL)
    (htcur_lt : (esL.g.st (Party.senderOf t)).tcur < t)
    {hM₁ : MultiHSt Pt} (hbook_eq : hM₁.book = esM.h.book)
    (hsess_le : esM.h.sessions.length ≤ hM₁.sessions.length) :
    (∀ i, hM₁.sessions.length ≤ i → hM₁.book i = none ∧ tblM i = hInit (bs i) (.seed (ks i)) ∧
        (phase1 = true → tblL i = hInit (bs i) (.seed (ks i)))) ∧
    (∀ i, i < hM₁.sessions.length →
      let fs := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
      let rs_i := match (esL.g.st (Party.receiverOf t)).vR t with
        | some (rs, some j) => if j = i then rs else fs.initReceiver (ks i)
        | _ => fs.initReceiver (ks i)
      ActiveSessInv C ℓ encT idOf phase1 (ks i) (fs.initSender (ks i)) rs_i
        ((hM₁.book i).getD {}) (tblM i) (tblL i)) := by
  refine ⟨fun i hi => by rw [hbook_eq]; exact hsync.hbook_out i (Nat.le_trans hsess_le hi), fun i hi => ?_⟩
  intro fs rs_i; rw [hbook_eq]
  by_cases hi_old : i < esM.h.sessions.length
  · rcases hsync.hbook_in i hi_old with ⟨ss_i, hinv, hss1, _⟩; rwa [hss1 htcur_lt] at hinv
  · have hi_ge : esM.h.sessions.length ≤ i := by omega
    rcases hsync.hbook_out i hi_ge with ⟨hb_none, htblM_i, htblL_i⟩
    have hrs_eq : rs_i = fs.initReceiver (ks i) := by
      dsimp only [rs_i]; have hv := hsync.hvR_eq (Party.receiverOf t)
      cases hP : (esL.g.st (Party.receiverOf t)).vR t with
      | none => rfl
      | some ro =>
        rcases ro with ⟨rs, optJ⟩; rw [hP] at hv; rcases hv with ⟨j, rfl, _, hj_lt, _, _⟩
        simp [show j ≠ i by omega]
    rw [hrs_eq, hb_none, Option.getD_none, htblM_i]
    have hinit1 := activeSessInv_init C ℓ encT idOf true (ks i) (bs i)
    cases phase1
    · exact activeSessInv_to_phase2 C ℓ encT idOf hinit1
    · rw [htblL_i rfl]; exact hinit1

private theorem syncPaperMulti_after_record {phase1 phase1' : Bool} {rem : ℕ}
    {esL : SlotES Pt ℓ} {esM : MultiES Pt ℓ} {tblM tblL tblM' tblL' : ℕ → SessHSt Pt ℓ}
    (hsync : SyncPaperMulti C Dh ℓ encPt encT idOf Δcka M_sess t tL ks bs phase1 (rem + 1) esL esM tblM tblL)
    {P : Party} {m : LibsignalMsgPublicPart × Plain ℓ}
    {s₁L : PaperCtxL Pt ℓ} {s₁M : PaperCtxM Pt ℓ}
    (herase1 : eraseSt s₁L = eraseSt s₁M)
    (hs₁_stL : s₁L.st = esL.g.st) (hs₁_stM : s₁M.st = esM.g.st)
    (hs₁_winL : s₁L.win = false) (hs₁_winM : s₁M.win = false)
    (hs₁_bL : s₁L.b = false) (hs₁_bM : s₁M.b = false) (hs₁_trans : s₁L.trans = esL.g.trans)
    (hs₁_ep_other : ∀ Q, Q ≠ P → s₁L.epoch Q = esL.g.epoch Q)
    (hs₁_ep_mono : esL.g.epoch P ≤ s₁L.epoch P) {stL' : SlotVP Pt} {stM' : MultiVP Pt}
    {ct : Header Pt × pCt} {hL' : LocalHSt Pt} {hM' : MultiHSt Pt}
    (hct_ep : ct.1.1 = s₁L.epoch P) (hst_id : stL'.id = P ∧ stM'.id = P)
    (hst_tcur : stL'.tcur = s₁L.epoch P ∧ stM'.tcur = s₁L.epoch P) (hst_γ : stM'.γ = stL'.γ)
    (hst_root : stM'.root = stL'.root) (hst_cka : stM'.curCkaMsg = stL'.curCkaMsg)
    (hst_vR : stL'.vR = (esL.g.st P).vR ∧ stM'.vR = (esM.g.st P).vR) (hst_vS :
      match stL'.vS with
      | none => stM'.vS = none
      | some (ss, none) => stM'.vS = some (.inl ss)
      | some (_, some sIdx) =>
        stM'.vS = some (.inr sIdx) ∧ sIdx < hM'.sessions.length ∧ P = Party.senderOf t ∧ t ≤ stL'.tcur)
    (hsess_le : esM.h.sessions.length ≤ hM'.sessions.length)
    (hlf' : phase1' = true → hM'.lfWin = false)
    (hhealed' : phase1' = false → healedBy s₁L.tL (2 + Δcka) t = false)
    (htbl_eq' : phase1' = false → tblL' = tblM') (hbk' : HookBookInv M_sess t tL ks rem hL' hM')
    (htH_empty' : (tL.isSome && decide (t = (⟨true, tL, t⟩ : Mode).tH)) = true →
      (Function.update esL.g.st P stL' (Party.senderOf t)).tcur < t → hL'.loc.sessions = [])
    (hcache_ne' : ∀ ep, ep ≠ t →
      match hL'.loc.cache ep with
      | none => hM'.cache ep = none
      | some (Tc, σc, k, idx?) => idx? = none ∧ hM'.cache ep = some (Tc, σc, k, none))
    (hcache_lt' : (Function.update esL.g.st P stL' (Party.senderOf t)).tcur < t →
      hL'.loc.cache t = none ∧ hM'.cache t = none)
    (hcache_eq' :
      match hL'.loc.cache t with
      | none => hM'.cache t = none
      | some (Tc, σc, k, idx?) =>
        ∃ sIdx kM, idx? = some sIdx ∧ k = ks sIdx ∧ sIdx < hM'.sessions.length ∧
          hM'.cache t = some (Tc, σc, kM, some sIdx))
    (hbook_out' : ∀ i, hM'.sessions.length ≤ i →
      hM'.book i = none ∧ tblM' i = hInit (bs i) (.seed (ks i)) ∧
        (phase1' = true → tblL' i = hInit (bs i) (.seed (ks i))))
    (hbook_in' : ∀ i, i < hM'.sessions.length →
      let fs := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
      let rs_i := match (esL.g.st (Party.receiverOf t)).vR t with
        | some (rs, some j) => if j = i then rs else fs.initReceiver (ks i)
        | _ => fs.initReceiver (ks i)
      ∃ ss_i, ActiveSessInv C ℓ encT idOf phase1' (ks i) ss_i rs_i
          ((hM'.book i).getD {}) (tblM' i) (tblL' i) ∧
        ((Function.update esL.g.st P stL' (Party.senderOf t)).tcur < t → ss_i = fs.initSender (ks i)) ∧
        (∀ Q ss, (Function.update esL.g.st P stL' Q).vS = some (ss, some i) → ss_i = ss)) :
    let recL : Record (LibsignalMsgPublicPart × Plain ℓ) (Header Pt × pCt) := ⟨⟨P, s₁L.epoch P, s₁L.idx P + 1⟩, m, ct⟩
    let recM : Record (LibsignalMsgPublicPart × Plain ℓ) (Header Pt × pCt) := ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, ct⟩
    SyncPaperMulti C Dh ℓ encPt encT idOf Δcka M_sess t tL ks bs phase1' rem
      { esL with g := s₁L.record (2 + Δcka) P stL' recL false, h := hL' }
      { esM with g := s₁M.record (2 + Δcka) P stM' recM false, h := hM' }
      tblM' tblL' := by
  intro recL recM
  have hrec_eq : recM = recL := by
    have he := congrArg GameState.epoch herase1; have hi := congrArg GameState.idx herase1
    dsimp [eraseSt] at he hi; dsimp [recL, recM]; rw [he, hi]
  have hvR_stL : ∀ Q, (Function.update s₁L.st P stL' Q).vR = (esL.g.st Q).vR := fun Q => by
    rw [hs₁_stL]; by_cases hQ : Q = P <;> simp [hQ, hst_vR.1]
  have hvR_stM : ∀ Q, (Function.update s₁M.st P stM' Q).vR = (esM.g.st Q).vR := fun Q => by
    rw [hs₁_stM]; by_cases hQ : Q = P <;> simp [hQ, hst_vR.2]
  have htcur_mono : ∀ Q, (esL.g.st Q).tcur ≤ (Function.update s₁L.st P stL' Q).tcur := fun Q => by
    rw [hs₁_stL]; by_cases hQ : Q = P <;> [subst hQ; skip]
    · simp only [Function.update_self, hst_tcur.1, hsync.htcurL Q]; exact hs₁_ep_mono
    · simp [hQ]
  exact
    { habL := hsync.habL, habM := hsync.habM, hwinL := hs₁_winL, hwinM := hs₁_winM, hbL := hs₁_bL, hbM := hs₁_bM
      herase := hrec_eq ▸ eraseSt_record_eq herase1 (2 + Δcka) P stL' stM' recL false
      htrans_ep := fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact hct_ep.symm
        · rw [hs₁_trans] at hmem; exact hsync.htrans_ep r hmem
      hlf := hlf', hhealed := hhealed', htbl_eq := htbl_eq'
      hidL := fun Q => by dsimp [GameState.record]; rw [hs₁_stL]; by_cases hQ : Q = P <;> simp [hQ, hst_id.1, hsync.hidL]
      hidM := fun Q => by dsimp [GameState.record]; rw [hs₁_stM]; by_cases hQ : Q = P <;> simp [hQ, hst_id.2, hsync.hidM]
      htcurL := fun Q => by dsimp [GameState.record]; rw [hs₁_stL]; by_cases hQ : Q = P <;> simp [hQ, hst_tcur.1, hsync.htcurL, hs₁_ep_other]
      htcurM := fun Q => by dsimp [GameState.record]; rw [hs₁_stL, hs₁_stM]; by_cases hQ : Q = P <;> simp [hQ, hst_tcur.1, hst_tcur.2, hsync.htcurM]
      hγ := fun Q => by dsimp [GameState.record]; rw [hs₁_stL, hs₁_stM]; by_cases hQ : Q = P <;> simp [hQ, hst_γ, hsync.hγ]
      hroot := fun Q => by dsimp [GameState.record]; rw [hs₁_stL, hs₁_stM]; by_cases hQ : Q = P <;> simp [hQ, hst_root, hsync.hroot]
      hckaMsg := fun Q => by dsimp [GameState.record]; rw [hs₁_stL, hs₁_stM]; by_cases hQ : Q = P <;> simp [hQ, hst_cka, hsync.hckaMsg]
      hvS := fun Q => by
        dsimp [GameState.record]; rw [hs₁_stL, hs₁_stM]
        by_cases hQ : Q = P
        · subst hQ; simpa using hst_vS
        · simp only [Function.update_of_ne hQ]; have hv := hsync.hvS Q
          cases hQ_vS : (esL.g.st Q).vS with
          | none => rwa [hQ_vS] at hv
          | some so =>
            rcases so with ⟨ss, (_ | sIdx)⟩
            · rwa [hQ_vS] at hv
            · rw [hQ_vS] at hv; exact ⟨hv.1, Nat.lt_of_lt_of_le hv.2.1 hsess_le, hv.2.2⟩
      hvR_hi := fun Q ep hhi => by
        dsimp [GameState.record]; rw [hvR_stL Q, hvR_stM Q]
        exact hsync.hvR_hi Q ep (hhi.imp (Nat.lt_of_le_of_lt (htcur_mono Q)) id)
      hvR_ne := fun Q ep hne => by dsimp [GameState.record]; rw [hvR_stL Q, hvR_stM Q]; exact hsync.hvR_ne Q ep hne
      hvR_eq := fun Q => by
        dsimp [GameState.record]; rw [hvR_stL Q, hvR_stM Q]; have hv := hsync.hvR_eq Q
        cases hQ_vR : (esL.g.st Q).vR t with
        | none => rwa [hQ_vR] at hv
        | some ro =>
          rw [hQ_vR] at hv; rcases hv with ⟨sIdx, hopt, hvM, hlt, hle, hPr⟩
          exact ⟨sIdx, hopt, hvM, Nat.lt_of_lt_of_le hlt hsess_le, Nat.le_trans hle (htcur_mono Q), hPr⟩
      hsess := hbk'.hsess, hnodup := hbk'.hnodup, hlen := hbk'.hlen, hused := hbk'.hused
      htH_empty := fun htH hlt => by dsimp [GameState.record] at hlt; rw [hs₁_stL] at hlt; exact htH_empty' htH hlt
      htblL_lk := hbk'.htblL_lk, htblM_lk := hbk'.htblM_lk
      hcache_ne := hcache_ne', hcache_lt := fun hlt => by dsimp [GameState.record] at hlt; rw [hs₁_stL] at hlt; exact hcache_lt' hlt
      hcache_eq := hcache_eq', hbook_out := hbook_out'
      hbook_in := fun i hi => by dsimp [GameState.record]; rw [hvR_stL (Party.receiverOf t), hs₁_stL]; exact hbook_in' i hi }

end SyncRecordHelpers

/-! ### 7C.1 Deterministic `vRecv` / `commitE` / `deliverE` / `injectE` / `deliverForgeE` Run Lemmas -/

private theorem injectFull_auth_of_ne {Msg : Type} {t ep : ℕ} (hne : ep ≠ t) :
    (Config.auth (Msg := Msg) t).injectFull ep = false := by
  simp [Config.auth, beq_eq_false_iff_ne, hne]

private theorem receiverOf_ne_senderOf (ep : ℕ) :
    Party.receiverOf ep ≠ Party.senderOf ep := by
  unfold Party.receiverOf Party.senderOf Party.other
  split_ifs <;> decide

private theorem eraseSt_win_true {St₁ St₂ Msg C : Type}
    {g₁ : GameState St₁ Msg C} {g₂ : GameState St₂ Msg C}
    (h : eraseSt g₁ = eraseSt g₂) :
    eraseSt { g₁ with win := true } = eraseSt { g₂ with win := true } := by
  have h1 : eraseSt { g₁ with win := true } = { eraseSt g₁ with win := true } := rfl
  have h2 : eraseSt { g₂ with win := true } = { eraseSt g₂ with win := true } := rfl
  rw [h1, h2, h]

private theorem function_update_idem {α : Sort _} [DecidableEq α] {β : α → Sort _}
    (f : ∀ a, β a) (a : α) (x y : β a) :
    Function.update (Function.update f a x) a y = Function.update f a y := by
  funext b
  by_cases h : b = a
  · subst h; simp
  · simp [h]

section VRecvRunHelpers

variable {ι : Type} {tspec : OracleSpec.{0, 0} ι}
  {HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv : Type}
  (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)

private theorem vRecv_guard_true_run (ctx : Ctx Γv T Sv SSv RSv M E) (P : Party)
    (s : VP Γv T Sv SSv RSv) (c : Header T × E) (rec : Option (Record M (Header T × E))) (h : HS)
    (hg : (s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1)) = true) :
    (vRecv hk ctx P s c rec).run h = pure (some none, h) := by
  unfold vRecv; simp [hg, StateT.run_pure]

private theorem vRecv_reuse_none_run (ctx : Ctx Γv T Sv SSv RSv M E) (P : Party)
    (s : VP Γv T Sv SSv RSv) (c : Header T × E) (rec : Option (Record M (Header T × E))) (h : HS)
    (hg : (s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1)) = false)
    (hne : c.1.1 ≠ s.tcur + 1) (hvR : s.vR c.1.1 = none) :
    (vRecv hk ctx P s c rec).run h = pure (some none, h) := by
  unfold vRecv; simp [hg, hne, hvR, StateT.run_bind, StateT.run_pure]

private abbrev wrapVRecvOut (s : VP Γv T Sv SSv RSv) (ep : ℕ) (o : Option (Option (RSv × ℕ × M))) :
    Option (Option (VP Γv T Sv SSv RSv × ℕ × ℕ × M)) :=
  o.map (Option.map fun (v', i, m) => ({ s with vR := Function.update s.vR ep (some v') }, ep, i, m))

private theorem vRecv_reuse_some_run (ctx : Ctx Γv T Sv SSv RSv M E) (P : Party)
    (s : VP Γv T Sv SSv RSv) (c : Header T × E) (rec : Option (Record M (Header T × E))) (h : HS) (v : RSv)
    (hg : (s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1)) = false)
    (hne : c.1.1 ≠ s.tcur + 1) (hvR : s.vR c.1.1 = some v) :
    (vRecv hk ctx P s c rec).run h = ((hk.fsRecv ctx P c.1.1 v c.1 c.2 rec).run h >>= fun r =>
        pure (wrapVRecvOut s c.1.1 r.1, r.2)) := by
  unfold vRecv
  simp only [hg, Bool.false_eq_true, ↓reduceIte, hne, StateT.run_bind, StateT.run_pure, pure_bind, hvR]
  congr 1; funext r; rcases r with ⟨(_ | _ | ⟨v', i, m⟩), h'⟩ <;> simp [StateT.run_pure, wrapVRecvOut]

private theorem vRecv_fresh_none_run (ctx : Ctx Γv T Sv SSv RSv M E) (P : Party)
    (s : VP Γv T Sv SSv RSv) (c : Header T × E) (rec : Option (Record M (Header T × E))) (h : HS)
    (_hg : (s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1)) = false)
    (heq : c.1.1 = s.tcur + 1) (hTn : c.1.2 = none) :
    (vRecv hk ctx P s c rec).run h = pure (some none, h) := by
  unfold vRecv; simp [heq, hTn, StateT.run_pure]

private theorem vRecv_fresh_some_run (ctx : Ctx Γv T Sv SSv RSv M E) (P : Party)
    (s : VP Γv T Sv SSv RSv) (c : Header T × E) (rec : Option (Record M (Header T × E))) (h : HS) (Tn : T)
    (hg : (s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1)) = false)
    (heq : c.1.1 = s.tcur + 1) (hTn : c.1.2 = some Tn) :
    (vRecv hk ctx P s c rec).run h =
      ((hk.startRecv ctx P c.1.1 s.γ s.root Tn).run h >>= fun r1 =>
        match r1.1 with
        | none => pure (none, r1.2)
        | some none => pure (some none, r1.2)
        | some (some (γ', σ', rs)) =>
          (hk.fsRecv ctx P c.1.1 rs c.1 c.2 rec).run r1.2 >>= fun r2 =>
            pure (wrapVRecvOut { s with tcur := c.1.1, γ := γ', root := σ' } c.1.1 r2.1, r2.2)) := by
  unfold vRecv; dsimp only; rw [hg]
  simp only [Bool.false_eq_true, ↓reduceIte, heq, hTn, StateT.run_bind, StateT.run_pure, pure_bind, bind_assoc]
  congr 1; funext r1; rcases r1 with ⟨(_ | _ | ⟨γ', σ', rs⟩), h1⟩
  · simp [StateT.run_pure]
  · simp [StateT.run_pure]
  · simp only [StateT.run_pure, pure_bind, Function.update_self, StateT.run_bind]
    congr 1; funext r2; rcases r2 with ⟨(_ | _ | ⟨v', i, m⟩), h2⟩ <;> simp [StateT.run_pure, function_update_idem, wrapVRecvOut]

variable [DecidableEq M] [DecidableEq T] [DecidableEq E] [Inhabited E]

private theorem deliverE_some_run (maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) (P : Party) (c : Header T × E)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) (r : Record M (Header T × E))
    (hhalt : (es.abort || es.g.win) = false) (htr : es.g.inTransit P.other c = some r) :
    (deliverE hk maxSkip (⟨true, tL, t⟩ : Mode).cfg (P, c)).run es =
      ((vRecv hk es.g P (es.g.st P) c (some r)).run es.h >>= fun p =>
        match p.1 with
        | none => pure (none, { es with abort := true, h := p.2 })
        | some none => pure (some .rejected, { es with h := p.2 })
        | some (some (st', t', i', m')) =>
          (commitE hk es.g P (es.g.st P) st' r.pos).run { es with h := p.2 } >>= fun q =>
            match q.1 with
            | none => pure (none, q.2)
            | some s₁ =>
              pure (some (.accepted t' i' (if es.g.chall.contains r.pos then none else some m')),
                    { q.2 with g := s₁ })) := by
  have hdw : (⟨true, tL, t⟩ : Mode).cfg.deliverWin (Msg := M) = false := rfl
  unfold deliverE
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hhalt, Bool.false_eq_true, ↓reduceIte,
    htr, hdw, Bool.false_and, liftH_run, bind_assoc]
  congr 1; funext p; rcases p with ⟨(_ | _ | ⟨st', t', i', m'⟩), h'⟩
  · simp [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure]
  · simp [StateT.run_pure]
  · simp only [pure_bind, StateT.run_bind]
    congr 1; funext q; rcases q with ⟨(_ | s₁), es'⟩ <;> simp [StateT.run_modify, StateT.run_pure]

private abbrev vRecvInjTailStep (Δ : ℕ) (cfg : Config M) (P : Party)
    (badCond : ℕ → Prop) [DecidablePred badCond]
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (p : Option (Option (VP Γv T Sv SSv RSv × ℕ × ℕ × M)) × HS) :
    TComp tspec (Option (RecvResult M) × EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :=
  match p.1 with
  | none => pure (none, { es with abort := true, h := p.2 })
  | some none => pure (some RecvResult.rejected, { es with h := p.2 })
  | some (some (st', t', i', m')) =>
    if badCond t' then pure (some RecvResult.rejected, { es with h := p.2 })
    else
      let pos : Pos := ⟨P.other, t', i'⟩
      if es.g.trivial Δ pos then
        (commitE hk es.g P (es.g.st P) st' pos).run { es with h := p.2 } >>= fun q =>
          match q.1 with
          | none => pure (none, q.2)
          | some s₁ => pure (some (RecvResult.accepted t' i' (some m')), { q.2 with g := s₁ })
      else if cfg.injectFull t' then
        pure (some RecvResult.rejected, { es with g := { es.g with win := true }, h := p.2 })
      else pure (some RecvResult.rejected, { es with h := p.2 })

private theorem vRecv_inj_tail_run (Δ : ℕ) (cfg : Config M) (P : Party) (c : Header T × E)
    (badCond : ℕ → Prop) [DecidablePred badCond]
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :
    ((do
      match ← liftH (vRecv hk es.g P (es.g.st P) c none) with
      | none => abortE; return none
      | some none => return some .rejected
      | some (some (st', t', i', m')) =>
        if badCond t' then return some .rejected
        let pos : Pos := ⟨P.other, t', i'⟩
        if es.g.trivial Δ pos then
          match ← commitE hk es.g P (es.g.st P) st' pos with
          | none => return none
          | some s₁ => modify fun es => { es with g := s₁ }; return some (.accepted t' i' (some m'))
        else
          if cfg.injectFull t' then modify fun es => { es with g := { es.g with win := true } }
          return some .rejected :
      StateT (EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) (TComp tspec) (Option (RecvResult M))).run es) =
      ((vRecv hk es.g P (es.g.st P) c none).run es.h >>= vRecvInjTailStep hk Δ cfg P badCond es) := by
  simp only [StateT.run_bind, liftH_run, bind_assoc, pure_bind]
  congr 1; funext p; rcases p with ⟨(_ | _ | ⟨st', t', i', m'⟩), h'⟩
  · simp [vRecvInjTailStep, abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure]
  · simp [vRecvInjTailStep, StateT.run_pure]
  · simp only [vRecvInjTailStep, pure_bind]
    by_cases hlt : badCond t'
    · simp [hlt, StateT.run_pure]
    · simp only [hlt, ↓reduceIte]
      by_cases htriv : es.g.trivial Δ ⟨P.other, t', i'⟩ = true
      · simp only [htriv, ↓reduceIte, StateT.run_bind]
        congr 1; funext q; rcases q with ⟨(_ | s₁), es'⟩ <;> simp [StateT.run_modify, StateT.run_pure]
      · simp only [Bool.not_eq_true] at htriv; simp only [htriv, Bool.false_eq_true, ↓reduceIte]
        cases hinj : cfg.injectFull t' <;> simp [StateT.run_bind, StateT.run_modify, StateT.run_pure]

private theorem injectE_active_run (Δ qep : ℕ) (cfg : Config M) (P : Party) (c : Header T × E)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (hg : (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj Δ)) = false) :
    (injectE hk Δ qep cfg (P, c)).run es = ((vRecv hk es.g P (es.g.st P) c none).run es.h >>=
        vRecvInjTailStep hk Δ cfg P (fun t' => qep + 1 < t') es) := by
  unfold injectE; simp only [StateT.run_bind, StateT.run_get, pure_bind, hg, Bool.false_eq_true, ↓reduceIte]
  exact vRecv_inj_tail_run hk Δ cfg P c (fun t' => qep + 1 < t') es

private theorem deliverForgeE_active_run (Δ qep : ℕ) (cfg : Config M) (P : Party) (c c' : Header T × E)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) (r : Record M (Header T × E))
    (hhalt : (es.abort || es.g.win) = false) (htr : es.g.inTransit P.other c = some r)
    (hg : ((es.g.inTransit P.other c').isSome || es.g.comp.contains r.pos || c.1 != c'.1) = false) :
    (deliverForgeE hk Δ qep cfg (P, c, c')).run es =
      ((vRecv hk es.g P (es.g.st P) c' none).run es.h >>=
        vRecvInjTailStep hk Δ cfg P (fun t' => (decide (qep + 1 < t') || t' != r.pos.epoch) = true) es) := by
  unfold deliverForgeE
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hhalt, Bool.false_eq_true, ↓reduceIte, htr, hg]
  exact vRecv_inj_tail_run hk Δ cfg P c' (fun t' => (decide (qep + 1 < t') || t' != r.pos.epoch) = true) es

end VRecvRunHelpers

/-! ### 7C.2 `SyncPaperMulti` Preservation Helpers for `vRecv` -/

private theorem senderOf_tcur_lt_iff_of_vRecv {Γ T Sig SS RS : Type}
    (st : Party → VP Γ T Sig SS RS) (P : Party) (st' : VP Γ T Sig SS RS) (ep t : ℕ)
    (hsends : P.sendsIn ep = false) (hle : ep ≤ (st P).tcur + 1)
    (htcur : st'.tcur = max (st P).tcur ep) :
    (Function.update st P st' (Party.senderOf t)).tcur < t ↔ (st (Party.senderOf t)).tcur < t := by
  by_cases hPs : Party.senderOf t = P
  · have hep_ne : ep ≠ t := fun heq =>
      receiverOf_ne_senderOf ep (((not_sendsIn_iff_receiverOf P ep).mp hsends).symm.trans (heq ▸ hPs).symm)
    rw [hPs, Function.update_self, htcur]
    rcases max_choice (st P).tcur ep with h | h <;> omega
  · simp [hPs]

section SyncVRecvHelpers

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
  {Δcka M_sess t : ℕ} {tL : Option ℕ} {ks : ℕ → BitVec 256} {bs : ℕ → Bool}

private theorem hbook_after_startRecv_at_t {phase1 : Bool} {rem : ℕ}
    {esL : SlotES Pt ℓ} {esM : MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hsync : SyncPaperMulti C Dh ℓ encPt encT idOf Δcka M_sess t tL ks bs phase1 (rem + 1) esL esM tblM tblL)
    (hvR_none : (esL.g.st (Party.receiverOf t)).vR t = none)
    {hM₁ : MultiHSt Pt} (hbook_eq : hM₁.book = esM.h.book)
    (hsess_le : esM.h.sessions.length ≤ hM₁.sessions.length) :
    let fs := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
    (∀ i, hM₁.sessions.length ≤ i → hM₁.book i = none ∧ tblM i = hInit (bs i) (.seed (ks i)) ∧
        (phase1 = true → tblL i = hInit (bs i) (.seed (ks i)))) ∧
    (∀ i, i < hM₁.sessions.length → ∃ ss_i,
        ActiveSessInv C ℓ encT idOf phase1 (ks i) ss_i (fs.initReceiver (ks i))
          ((hM₁.book i).getD {}) (tblM i) (tblL i) ∧
        ((esL.g.st (Party.senderOf t)).tcur < t → ss_i = fs.initSender (ks i)) ∧
        (∀ Q ss, (esL.g.st Q).vS = some (ss, some i) → ss_i = ss)) := by
  intro fs
  refine ⟨fun i hi => by rw [hbook_eq]; exact hsync.hbook_out i (Nat.le_trans hsess_le hi), fun i hi => ?_⟩
  by_cases hi_old : i < esM.h.sessions.length
  · have hbi := hsync.hbook_in i hi_old; dsimp only at hbi; rwa [hvR_none, ← hbook_eq] at hbi
  · have hi_ge : esM.h.sessions.length ≤ i := Nat.le_of_not_lt hi_old
    rcases hsync.hbook_out i hi_ge with ⟨hb0, hm0, hl0⟩
    refine ⟨fs.initSender (ks i), ?_, fun _ => rfl, fun Q ss hQ_vS => by have hv := hsync.hvS Q; rw [hQ_vS] at hv; omega⟩
    rw [hbook_eq, hb0, Option.getD_none, hm0]
    cases phase1
    · exact activeSessInv_to_phase2 C ℓ encT idOf (activeSessInv_init C ℓ encT idOf true (ks i) (bs i))
    · rw [hl0 rfl]; exact activeSessInv_init C ℓ encT idOf true (ks i) (bs i)

private theorem syncPaperMulti_after_vRecv_reject {phase1 : Bool} {rem : ℕ}
    {esL : SlotES Pt ℓ} {esM : MultiES Pt ℓ} {tblM tblL tblM' tblL' : ℕ → SessHSt Pt ℓ}
    (hsync : SyncPaperMulti C Dh ℓ encPt encT idOf Δcka M_sess t tL ks bs phase1 (rem + 1) esL esM tblM tblL)
    {hL' : LocalHSt Pt} {hM' : MultiHSt Pt}
    (hbk' : HookBookInv M_sess t tL ks rem hL' hM')
    (hsess_le : esM.h.sessions.length ≤ hM'.sessions.length)
    (htH_sess : (tL.isSome && decide (t = (⟨true, tL, t⟩ : Mode).tH)) = true → hM'.sessions = esM.h.sessions)
    (hcacheL : hL'.loc.cache = esL.h.loc.cache) (hcacheM : hM'.cache = esM.h.cache)
    (hlfM : hM'.lfWin = esM.h.lfWin) (htbl_eq' : phase1 = false → tblL' = tblM')
    (hbook_out' : ∀ i, hM'.sessions.length ≤ i →
      hM'.book i = none ∧ tblM' i = hInit (bs i) (.seed (ks i)) ∧
        (phase1 = true → tblL' i = hInit (bs i) (.seed (ks i))))
    (hbook_in' : ∀ i, i < hM'.sessions.length →
      let fs := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
      let rs_i := match (esL.g.st (Party.receiverOf t)).vR t with
        | some (rs, some j) => if j = i then rs else fs.initReceiver (ks i)
        | _ => fs.initReceiver (ks i)
      ∃ ss_i, ActiveSessInv C ℓ encT idOf phase1 (ks i) ss_i rs_i
          ((hM'.book i).getD {}) (tblM' i) (tblL' i) ∧
        ((esL.g.st (Party.senderOf t)).tcur < t → ss_i = fs.initSender (ks i)) ∧
        (∀ Q ss, (esL.g.st Q).vS = some (ss, some i) → ss_i = ss)) :
    SyncPaperMulti C Dh ℓ encPt encT idOf Δcka M_sess t tL ks bs phase1 rem
      { esL with h := hL' } { esM with h := hM' } tblM' tblL' :=
  { hsync with
    hlf := fun hp => by dsimp; rw [hlfM]; exact hsync.hlf hp, htbl_eq := htbl_eq'
    hvS := fun Q => by
      dsimp; have hv := hsync.hvS Q
      cases hQ : (esL.g.st Q).vS with
      | none => rwa [hQ] at hv
      | some so =>
        rcases so with ⟨_, (_ | _)⟩
        · rwa [hQ] at hv
        · rw [hQ] at hv; exact ⟨hv.1, Nat.lt_of_lt_of_le hv.2.1 hsess_le, hv.2.2⟩
    hvR_eq := fun Q => by
      dsimp; have hv := hsync.hvR_eq Q
      cases hQ : (esL.g.st Q).vR t with
      | none => rwa [hQ] at hv
      | some _ => rw [hQ] at hv; rcases hv with ⟨sIdx, h1, h2, hlt, h3, h4⟩; exact ⟨sIdx, h1, h2, Nat.lt_of_lt_of_le hlt hsess_le, h3, h4⟩
    hsess := hbk'.hsess, hnodup := hbk'.hnodup, hlen := hbk'.hlen, hused := hbk'.hused
    htH_empty := fun htH hlt => by dsimp; rw [← hbk'.hsess, htH_sess htH, hsync.hsess]; exact hsync.htH_empty htH hlt
    htblL_lk := hbk'.htblL_lk, htblM_lk := hbk'.htblM_lk
    hcache_ne := fun ep hne => by dsimp; rw [hcacheL, hcacheM]; exact hsync.hcache_ne ep hne
    hcache_lt := fun hlt => by dsimp; rw [hcacheL, hcacheM]; exact hsync.hcache_lt hlt
    hcache_eq := by
      dsimp; rw [hcacheL, hcacheM]; have hc := hsync.hcache_eq
      cases hct : esL.h.loc.cache t with
      | none => rwa [hct] at hc
      | some _ => rw [hct] at hc; rcases hc with ⟨sIdx, kM, h1, h2, hlt, h4⟩; exact ⟨sIdx, kM, h1, h2, Nat.lt_of_lt_of_le hlt hsess_le, h4⟩
    hbook_out := hbook_out', hbook_in := hbook_in' }

private theorem syncPaperMulti_after_accept {phase1 : Bool} {rem : ℕ}
    {esL : SlotES Pt ℓ} {esM : MultiES Pt ℓ} {tblM tblL tblM' tblL' : ℕ → SessHSt Pt ℓ}
    (hsync : SyncPaperMulti C Dh ℓ encPt encT idOf Δcka M_sess t tL ks bs phase1 (rem + 1) esL esM tblM tblL)
    {P : Party} {ep : ℕ} {pos : Pos}
    (hpos_ep : pos.epoch = ep) (hsends_f : P.sendsIn ep = false)
    (hle_tcur : ep ≤ (esL.g.st P).tcur + 1) {stL' : SlotVP Pt} {stM' : MultiVP Pt}
    {rsvL' : pRS × Option ℕ} {rsvM' : pRS ⊕ ℕ} {hL' : LocalHSt Pt} {hM' : MultiHSt Pt}
    (hst_id : stL'.id = P ∧ stM'.id = P)
    (hst_tcur : stL'.tcur = max (esL.g.st P).tcur ep ∧ stM'.tcur = stL'.tcur)
    (hst_γ : stM'.γ = stL'.γ) (hst_root : stM'.root = stL'.root) (hst_cka : stM'.curCkaMsg = stL'.curCkaMsg)
    (hst_vS : stL'.vS = (esL.g.st P).vS ∧ stM'.vS = (esM.g.st P).vS)
    (hst_vR : stL'.vR = Function.update (esL.g.st P).vR ep (some rsvL') ∧
              stM'.vR = Function.update (esM.g.st P).vR ep (some rsvM'))
    (hrsv : (ep ≠ t ∧ ∃ rs', rsvL' = (rs', none) ∧ rsvM' = .inl rs') ∨
            (ep = t ∧ ∃ rsLoc' sIdx, rsvL' = (rsLoc', some sIdx) ∧ rsvM' = .inr sIdx ∧ sIdx < hM'.sessions.length))
    (hbk' : HookBookInv M_sess t tL ks rem hL' hM')
    (hsess_le : esM.h.sessions.length ≤ hM'.sessions.length)
    (htH_sess : (tL.isSome && decide (t = (⟨true, tL, t⟩ : Mode).tH)) = true → hM'.sessions = esM.h.sessions)
    (hcacheL : hL'.loc.cache = esL.h.loc.cache) (hcacheM : hM'.cache = esM.h.cache)
    (hlfM : hM'.lfWin = esM.h.lfWin) (htbl_eq' : phase1 = false → tblL' = tblM')
    (hbook_out' : ∀ i, hM'.sessions.length ≤ i →
      hM'.book i = none ∧ tblM' i = hInit (bs i) (.seed (ks i)) ∧
        (phase1 = true → tblL' i = hInit (bs i) (.seed (ks i))))
    (hbook_in' : ∀ i, i < hM'.sessions.length →
      let fs := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
      let rs_i := match (Function.update esL.g.st P stL' (Party.receiverOf t)).vR t with
        | some (rs, some j) => if j = i then rs else fs.initReceiver (ks i)
        | _ => fs.initReceiver (ks i)
      ∃ ss_i, ActiveSessInv C ℓ encT idOf phase1 (ks i) ss_i rs_i
          ((hM'.book i).getD {}) (tblM' i) (tblL' i) ∧
        ((esL.g.st (Party.senderOf t)).tcur < t → ss_i = fs.initSender (ks i)) ∧
        (∀ Q ss, (esL.g.st Q).vS = some (ss, some i) → ss_i = ss)) :
    SyncPaperMulti C Dh ℓ encPt encT idOf Δcka M_sess t tL ks bs phase1 rem
      { esL with g := esL.g.accept P stL' pos, h := hL' }
      { esM with g := esM.g.accept P stM' pos, h := hM' } tblM' tblL' := by
  have htcur_mono : ∀ Q, (esL.g.st Q).tcur ≤ (Function.update esL.g.st P stL' Q).tcur := fun Q => by
    by_cases hQ : Q = P <;> simp [hQ, hst_tcur.1]
  have htcur_sender_iff := senderOf_tcur_lt_iff_of_vRecv esL.g.st P stL' ep t hsends_f hle_tcur hst_tcur.1
  have hvS_stL : ∀ Q, (Function.update esL.g.st P stL' Q).vS = (esL.g.st Q).vS := fun Q => by
    by_cases hQ : Q = P <;> simp [hQ, hst_vS.1]
  have hvS_stM : ∀ Q, (Function.update esM.g.st P stM' Q).vS = (esM.g.st Q).vS := fun Q => by
    by_cases hQ : Q = P <;> simp [hQ, hst_vS.2]
  exact
    { habL := hsync.habL, habM := hsync.habM, hwinL := hsync.hwinL, hwinM := hsync.hwinM
      hbL := hsync.hbL, hbM := hsync.hbM, herase := eraseSt_accept hsync.herase P stL' stM' pos
      htrans_ep := fun r hr => hsync.htrans_ep r (List.mem_of_mem_filter hr)
      hlf := fun hp => by dsimp; rw [hlfM]; exact hsync.hlf hp, htbl_eq := htbl_eq', hhealed := hsync.hhealed
      hidL := fun Q => by dsimp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P <;> simp [hQ, hst_id.1, hsync.hidL]
      hidM := fun Q => by dsimp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P <;> simp [hQ, hst_id.2, hsync.hidM]
      htcurL := fun Q => by dsimp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P <;> simp [hQ, hst_tcur.1, hsync.htcurL, hpos_ep]
      htcurM := fun Q => by dsimp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P <;> simp [hQ, hst_tcur.2, hsync.htcurM]
      hγ := fun Q => by dsimp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P <;> simp [hQ, hst_γ, hsync.hγ]
      hroot := fun Q => by dsimp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P <;> simp [hQ, hst_root, hsync.hroot]
      hckaMsg := fun Q => by dsimp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P <;> simp [hQ, hst_cka, hsync.hckaMsg]
      hvS := fun Q => by
        dsimp only [GameState.accept, GameState.delete]; rw [hvS_stL Q, hvS_stM Q]; have hv := hsync.hvS Q
        cases hQ : (esL.g.st Q).vS with
        | none => rwa [hQ] at hv
        | some so =>
          rcases so with ⟨_, (_ | _)⟩
          · rwa [hQ] at hv
          · rw [hQ] at hv; exact ⟨hv.1, Nat.lt_of_lt_of_le hv.2.1 hsess_le, hv.2.2.1, Nat.le_trans hv.2.2.2 (htcur_mono Q)⟩
      hvR_hi := fun Q ep' hhi => by
        dsimp only [GameState.accept, GameState.delete] at hhi ⊢
        by_cases hQ : Q = P
        · subst hQ; simp only [Function.update_self] at hhi ⊢
          have hep_ne : ep' ≠ ep := fun heq => by
            subst heq
            rcases hhi with hlt | hs
            · rw [hst_tcur.1] at hlt; omega
            · rw [hsends_f] at hs; cases hs
          rw [hst_vR.1, hst_vR.2, Function.update_of_ne hep_ne, Function.update_of_ne hep_ne]
          exact hsync.hvR_hi Q ep' (hhi.imp (fun hlt => by rw [hst_tcur.1] at hlt; omega) id)
        · simp only [Function.update_of_ne hQ] at hhi ⊢; exact hsync.hvR_hi Q ep' hhi
      hvR_ne := fun Q ep' hne => by
        dsimp only [GameState.accept, GameState.delete]
        by_cases hQ : Q = P
        · subst hQ; simp only [Function.update_self, hst_vR.1, hst_vR.2]
          by_cases heq : ep' = ep
          · subst heq
            rcases hrsv with ⟨_, rs', rfl, rfl⟩ | ⟨rfl, _⟩
            · simp
            · exact absurd rfl hne
          · rw [Function.update_of_ne heq, Function.update_of_ne heq]; exact hsync.hvR_ne Q ep' hne
        · simp only [Function.update_of_ne hQ]; exact hsync.hvR_ne Q ep' hne
      hvR_eq := fun Q => by
        dsimp only [GameState.accept, GameState.delete]
        by_cases hQ : Q = P
        · subst hQ; simp only [Function.update_self, hst_vR.1, hst_vR.2]
          by_cases heq : t = ep
          · subst heq; rcases hrsv with ⟨hne, _⟩ | ⟨_, rsLoc', sIdx, rfl, rfl, hsIdx_lt⟩
            · exact absurd rfl hne
            · simp only [Function.update_self]
              exact ⟨sIdx, rfl, rfl, hsIdx_lt, by rw [hst_tcur.1]; exact Nat.le_max_right _ _, (not_sendsIn_iff_receiverOf Q t).mp hsends_f⟩
          · rw [Function.update_of_ne heq, Function.update_of_ne heq]; have hv := hsync.hvR_eq Q
            cases hQv : (esL.g.st Q).vR t with
            | none => rwa [hQv] at hv
            | some _ => rw [hQv] at hv; rcases hv with ⟨sIdx, h1, h2, hlt, hle, hPr⟩
                        exact ⟨sIdx, h1, h2, Nat.lt_of_lt_of_le hlt hsess_le, by rw [hst_tcur.1]; exact Nat.le_trans hle (Nat.le_max_left _ _), hPr⟩
        · simp only [Function.update_of_ne hQ]; have hv := hsync.hvR_eq Q
          cases hQv : (esL.g.st Q).vR t with
          | none => rwa [hQv] at hv
          | some _ => rw [hQv] at hv; rcases hv with ⟨sIdx, h1, h2, hlt, hle, hPr⟩
                      exact ⟨sIdx, h1, h2, Nat.lt_of_lt_of_le hlt hsess_le, hle, hPr⟩
      hsess := hbk'.hsess, hnodup := hbk'.hnodup, hlen := hbk'.hlen, hused := hbk'.hused
      htH_empty := fun htH hlt => by dsimp only [GameState.accept, GameState.delete] at hlt ⊢; rw [← hbk'.hsess, htH_sess htH, hsync.hsess]; exact hsync.htH_empty htH (htcur_sender_iff.mp hlt)
      htblL_lk := hbk'.htblL_lk, htblM_lk := hbk'.htblM_lk
      hcache_ne := fun ep' hne => by dsimp; rw [hcacheL, hcacheM]; exact hsync.hcache_ne ep' hne
      hcache_lt := fun hlt => by dsimp only [GameState.accept, GameState.delete] at hlt ⊢; rw [hcacheL, hcacheM]; exact hsync.hcache_lt (htcur_sender_iff.mp hlt)
      hcache_eq := by
        dsimp; rw [hcacheL, hcacheM]; have hc := hsync.hcache_eq
        cases hct : esL.h.loc.cache t with
        | none => rwa [hct] at hc
        | some _ => rw [hct] at hc; rcases hc with ⟨sIdx, kM, h1, h2, hlt, h4⟩; exact ⟨sIdx, kM, h1, h2, Nat.lt_of_lt_of_le hlt hsess_le, h4⟩
      hbook_out := hbook_out'
      hbook_in := fun i hi => by
        dsimp only [GameState.accept, GameState.delete]
        rcases hbook_in' i hi with ⟨ss_i, hinv, hss1, hss2⟩
        exact ⟨ss_i, hinv, fun hlt => hss1 (htcur_sender_iff.mp hlt), fun Q ss hQv => hss2 Q ss (hvS_stL Q ▸ hQv)⟩ }

end SyncVRecvHelpers



section PaperStepCoupling

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
  {Δcka qep M_sess t : ℕ} {tL : Option ℕ} {ks : ℕ → BitVec 256} {bs : ℕ → Bool}

local notation "SPM" => SyncPaperMulti C Dh ℓ encPt encT idOf Δcka M_sess t tL ks bs
local notation "pHkL" => PaperHkL C Dh ℓ encPt encT idOf M_sess t tL
local notation "pHkM" => PaperHkM C Dh ℓ encPt encT idOf Δcka t tL
local notation "pImpl" => PaperImpl C ℓ encT idOf
local notation "pFS" => lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
local notation "pASI" => ActiveSessInv C ℓ encT idOf
local notation "pMsg" => LibsignalMsgPublicPart × Plain ℓ
local notation "pKS" => keySlotFixedImpl ks

private theorem activeSessInv_phase1_to_false
    {phase1 : Bool} {k : BitVec 256} {ss : _} {rs : _} {bk : _} {sM sL : _}
    (h : pASI phase1 k ss rs bk sM sL) :
    pASI false k ss rs bk sM sL :=
  activeSessInv_mono_phase C ℓ encT idOf (fun h => Bool.noConfusion h)
    (fun h => Bool.noConfusion h) h

private theorem activeSessInv_to_phase_out
    {phase1_in phase1_out : Bool} (hph : phase1_out = true → phase1_in = true)
    {k : BitVec 256} {ss : _} {rs : _} {bk : _} {sM sL sL' : SessHSt Pt ℓ}
    (hsL : phase1_out = true → sL' = sL) (h : pASI phase1_in k ss rs bk sM sL) :
    pASI phase1_out k ss rs bk sM sL' :=
  activeSessInv_mono_phase C ℓ encT idOf hph hsL h

private def StepPost {R : Type} (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (ℓ : ℕ)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (Δcka qep M_sess t : ℕ) (tL : Option ℕ)
    (ks : ℕ → BitVec 256) (bs : ℕ → Bool) (phase1 : Bool) (rem : ℕ) (rL : R × SlotES Pt ℓ)
    (r₀ r₁ : (R × MultiES Pt ℓ) × ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))) : Prop :=
  rL.2.abort = true ∨
  (phase1 = true ∧ r₁.1.2.abort = true ∧ r₁.1.2.h.lfWin = true) ∨
  (rL.1 = r₀.1.1 ∧ rL.2.abort = false ∧ rL.2.g.win = true ∧ r₀.1.2.abort = false ∧ r₀.1.2.g.win = true ∧
    eraseSt rL.2.g = eraseSt r₀.1.2.g) ∨
  (∃ phase1', (phase1' = true → phase1 = true) ∧ rL.1 = r₀.1.1 ∧
    (phase1' = true → rL.1 = r₁.1.1 ∧ r₁.1.2 = r₀.1.2) ∧
    ∃ tblM' tblL', r₀.2 = (fun _ => false, tblM') ∧
      (phase1' = true → r₁.2 = (fun _ => false, tblL')) ∧
      EpochQepInv qep rL.2.g ∧
      SyncPaperMulti C Dh ℓ encPt encT idOf Δcka M_sess t tL ks bs phase1' rem rL.2 r₀.1.2 tblM' tblL')

local notation "SPP" => StepPost C Dh ℓ encPt encT idOf Δcka qep M_sess t tL ks bs

private theorem stepPost_sync {R : Type} {phase1 : Bool} {rem : ℕ}
    {rL : R × SlotES Pt ℓ} {r₀ r₁ : (R × MultiES Pt ℓ) × ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))}
    {tblM' tblL' : ℕ → SessHSt Pt ℓ}
    (h1 : rL.1 = r₀.1.1) (h2 : phase1 = true → rL.1 = r₁.1.1 ∧ r₁.1.2 = r₀.1.2)
    (h3 : r₀.2 = (fun _ => false, tblM')) (h4 : phase1 = true → r₁.2 = (fun _ => false, tblL'))
    (hqep : EpochQepInv qep rL.2.g) (hsync : SPM phase1 rem rL.2 r₀.1.2 tblM' tblL') :
    SPP phase1 rem rL r₀ r₁ :=
  Or.inr (Or.inr (Or.inr ⟨phase1, id, h1, h2, tblM', tblL', h3, h4, hqep, hsync⟩))

private theorem stepPost_false_to_true {R : Type} {rem : ℕ}
    {rL : R × SlotES Pt ℓ} {r₀ r₁ r₂ : (R × MultiES Pt ℓ) × ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))}
    (h : SPP false rem rL r₀ r₁) :
    SPP true rem rL r₀ r₂ := by
  rcases h with hab | ⟨hf, _⟩ | hwin | ⟨p', hp', h1, h2, tblM', tblL', h3, h4, hqep, hsync⟩
  · exact Or.inl hab
  · cases hf
  · exact Or.inr (Or.inr (Or.inl hwin))
  · cases p'
    · exact Or.inr (Or.inr (Or.inr ⟨false, fun h => Bool.noConfusion h, h1,
        fun h => Bool.noConfusion h, tblM', tblL', h3, fun h => Bool.noConfusion h, hqep, hsync⟩))
    · cases hp' rfl

private theorem Coupled3.phase2_to_phase1 {R : Type} {rem : ℕ} {mL : ProbComp (R × SlotES Pt ℓ)}
    {m₀ m₁ m₂ : ProbComp ((R × MultiES Pt ℓ) × ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ)))}
    (hc : Coupled3 (SPP false rem) mL m₀ m₁) :
    Coupled3 (SPP true rem) mL m₀ m₂ :=
  hc.to_coupled2.to_coupled3_m2 m₂ fun _ _ _ ⟨_, h⟩ => stepPost_false_to_true h

private theorem corrEOpt_run {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv : Type}
    (shift? : Option ℕ) (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (π : Policy) (P : Party) (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :
    (corrEOpt shift? hk π P).run es =
      ((if es.abort || es.g.win || !es.g.corrAllowedPaper P then pure none else
          let s₁ := afterCorrOpt shift? es.g P
          if π.leakDoom es.g s₁ || π.corrDoom es.g P then abortE >>= fun _ => pure none
          else do
            match ← liftH (hk.reveal es.g P (es.g.st P)) with
            | none => abortE; pure none
            | some st => modify fun es => { es with g := s₁ }; pure (some st) :
        _root_.CryptoGames.SM.Engine.EM tspec Γv T Sv SSv RSv M E HS _).run es) := by
  cases shift? <;>
    simp only [corrEOpt, corrEPaper,
      _root_.CryptoGames.SM.Construction.DeliverForge.corrEShiftedPaper, afterCorrOpt,
      StateT.run_bind, StateT.run_get, pure_bind] <;>
    rfl

private theorem corrEPaper_coupled_phase (shift? : Option ℕ)
    (hshift : ∀ l, shift? = some l → l < t)
    {phase1_in phase1_out : Bool} (hph : phase1_out = true → phase1_in = true) {rem : ℕ}
    (hvg : lastLeakGuessAdmissible (2 + Δcka) tL t = true) (P : Party)
    {esL : SlotES Pt ℓ} {esM : MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hqep : EpochQepInv qep esL.g) (hsync : SPM phase1_in (rem + 1) esL esM tblM tblL)
    (hheal_after : esL.g.corrAllowedPaper P = true →
      ((⟨true, tL, t⟩ : Mode).policy.leakDoom esL.g (afterCorrOpt shift? esL.g P) ||
        (⟨true, tL, t⟩ : Mode).policy.corrDoom esL.g P) = false →
      healedBy (afterCorrOpt shift? esL.g P).tL (2 + Δcka) t = phase1_out)
    (hheal_stay : esL.g.corrAllowedPaper P = false → phase1_out = false →
      healedBy esL.g.tL (2 + Δcka) t = false) :
    let mo : Mode := ⟨true, tL, t⟩
    let tbl₂ := if phase1_out then tblL else tblM
    Coupled3 (SPP phase1_out rem) (simulateQ (pKS)
        ((corrEOpt shift? (pHkL) mo.policy P).run esL))
      ((simulateQ (pubFsMultiImpl (pImpl false))
        ((corrEOpt shift? (pHkM false) mo.policy P).run esM)).run
        (fun _ => false, tblM))
      ((simulateQ (pubFsMultiImpl (pImpl phase1_out))
        ((corrEOpt shift? (pHkM phase1_out) mo.policy P).run esM)).run
        (fun _ => false, tbl₂)) := by
  intro mo tbl₂
  rw [corrEOpt_run, corrEOpt_run, corrEOpt_run]
  have hca_eq : esL.g.corrAllowedPaper P = esM.g.corrAllowedPaper P :=
    eraseSt_corrAllowedPaper hsync.herase P
  simp only [hsync.habL, hsync.habM, hsync.hwinL, hsync.hwinM, Bool.false_or]
  have hsync_same : ∀ (gL' : _) (gM' : _) (her : eraseSt gL' = eraseSt gM')
      (hstL : gL'.st = esL.g.st) (hstM : gM'.st = esM.g.st)
      (hwL : gL'.win = false) (hwM : gM'.win = false)
      (hbL : gL'.b = false) (hbM : gM'.b = false)
      (hepL : gL'.epoch = esL.g.epoch) (htrL : gL'.trans = esL.g.trans)
      (hh : phase1_out = false → healedBy gL'.tL (2 + Δcka) t = false),
      SPM phase1_out rem
        { esL with g := gL' } { esM with g := gM' } tblM tbl₂ := by
    intro gL' gM' her hstL hstM hwL hwM hbL hbM hepL htrL hh
    refine { (hsync.mono_rem (Nat.le_succ rem)) with
      hwinL := hwL, hwinM := hwM, hbL := hbL, hbM := hbM, herase := her
      htrans_ep := by simpa [htrL] using hsync.htrans_ep
      hlf := fun hp => hsync.hlf (hph hp)
      hhealed := hh
      htbl_eq := fun hp => by simp [tbl₂, hp]
      hidL := by simpa [hstL] using hsync.hidL
      hidM := by simpa [hstM] using hsync.hidM
      htcurL := by simpa [hstL, hepL] using hsync.htcurL
      htcurM := by simpa [hstL, hstM] using hsync.htcurM
      hγ := by simpa [hstL, hstM] using hsync.hγ
      hroot := by simpa [hstL, hstM] using hsync.hroot
      hckaMsg := by simpa [hstL, hstM] using hsync.hckaMsg
      hvS := by simpa [hstL, hstM] using hsync.hvS
      hvR_hi := by simpa [hstL, hstM] using hsync.hvR_hi
      hvR_ne := by simpa [hstL, hstM] using hsync.hvR_ne
      hvR_eq := by simpa [hstL, hstM] using hsync.hvR_eq
      htH_empty := by simpa [hstL] using hsync.htH_empty
      hcache_lt := by simpa [hstL] using hsync.hcache_lt
      hbook_out := fun i hi =>
        let ⟨hb, hm, hl⟩ := hsync.hbook_out i hi
        ⟨hb, hm, fun hp => by simpa [tbl₂, hp] using hl (hph hp)⟩
      hbook_in := fun i hi => by
        dsimp only
        rw [hstL]
        rcases hsync.hbook_in i hi with ⟨ss_i, hinv, hss1, hss2⟩
        exact ⟨ss_i, activeSessInv_to_phase_out hph (fun hp => by simp [tbl₂, hp]) hinv, hss1, hss2⟩ }
  by_cases hca : esL.g.corrAllowedPaper P = true
  · have hcaM : esM.g.corrAllowedPaper P = true := hca_eq.symm.trans hca
    simp only [hca, hcaM, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have herase1 : eraseSt (afterCorrOpt shift? esL.g P) = eraseSt (afterCorrOpt shift? esM.g P) :=
      eraseSt_afterCorrOpt shift? hsync.herase P
    have hdoom_eq :
        (mo.policy.leakDoom esL.g (afterCorrOpt shift? esL.g P) || mo.policy.corrDoom esL.g P) =
        (mo.policy.leakDoom esM.g (afterCorrOpt shift? esM.g P) || mo.policy.corrDoom esM.g P) := by
      rw [eraseSt_leakDoom hsync.herase herase1 mo.policy,
          eraseSt_corrDoom hsync.herase mo.policy P]
    by_cases hdoom : (mo.policy.leakDoom esL.g (afterCorrOpt shift? esL.g P) || mo.policy.corrDoom esL.g P) = true
    · have hdoomM := hdoom_eq.symm.trans hdoom
      simp only [hdoom, hdoomM, ↓reduceIte, abortE, StateT.run_bind, StateT.run_modify,
        pure_bind, StateT.run_pure, simulateQ_pure]
      exact Coupled3.pure (Or.inl rfl)
    · simp only [Bool.not_eq_true] at hdoom
      have hdoomM := hdoom_eq.symm.trans hdoom
      simp only [hdoom, hdoomM, Bool.false_eq_true, ↓reduceIte]
      have hheal1 := hheal_after hca hdoom
      have hcd_false : mo.policy.corrDoom esL.g P = false := by
        cases h : mo.policy.corrDoom esL.g P
        · rfl
        · rw [h, Bool.or_true] at hdoom; cases hdoom
      have hvRt_L : (esL.g.st P).vR t = none := by
        have hv := hsync.hvR_eq P
        cases hP : (esL.g.st P).vR t with
        | none => rfl
        | some ro =>
          rw [hP] at hv; rcases hv with ⟨_, _, _, _, hle, hP_eq⟩
          rw [hsync.htcurL P] at hle
          have hcd_true := corrDoom_of_receiverOf_le esL.g Δcka tL t P hvg hP_eq hle
          rw [hcd_true] at hcd_false; cases hcd_false
      have hvRt_M : (esM.g.st P).vR t = none := by
        have hv := hsync.hvR_eq P; rw [hvRt_L] at hv; exact hv
      have hvR_map : ∀ ep, ((esL.g.st P).vR ep).map Prod.fst =
          (match (esM.g.st P).vR ep with | some (.inl r) => some r | _ => none) := by
        intro ep
        by_cases hep : ep = t
        · subst hep; simp [hvRt_L, hvRt_M]
        · have hv := hsync.hvR_ne P ep hep
          cases hP : (esL.g.st P).vR ep with
          | none => rw [hP] at hv; simp [hv]
          | some ro => rw [hP] at hv; rcases hv with ⟨_, hvM⟩; simp [hvM]
      have hrealParty_eq : ∀ (vS : Option (pSS)) (fM : ℕ → Option (pRS)),
          (∀ ep, ((esL.g.st P).vR ep).map Prod.fst = fM ep) →
          realParty (esL.g.st P) (esL.g.st P).γ (esL.g.st P).root vS
            (fun ep => ((esL.g.st P).vR ep).map Prod.fst) =
          realParty (esM.g.st P) (esM.g.st P).γ (esM.g.st P).root vS fM := by
        intro vS fM hfM; dsimp only [realParty]
        have hid_eq : (esL.g.st P).id = (esM.g.st P).id := (hsync.hidL P).trans (hsync.hidM P).symm
        rw [hid_eq, ← hsync.hroot P, ← hsync.hγ P, ← hsync.hckaMsg P, ← hsync.htcurM P, funext hfM]
      have hpL := afterCorrOpt_props shift? esL.g P
      have hpM := afterCorrOpt_props shift? esM.g P
      have hsync_ac := hsync_same (afterCorrOpt shift? esL.g P) (afterCorrOpt shift? esM.g P) herase1
        hpL.1 hpM.1 (hpL.2.1.trans hsync.hwinL) (hpM.2.1.trans hsync.hwinM)
        (hpL.2.2.1.trans hsync.hbL) (hpM.2.2.1.trans hsync.hbM)
        hpL.2.2.2.1 hpL.2.2.2.2 (fun hp => by rw [hheal1, hp])
      have hvS_sync := hsync.hvS P
      cases hvSL : (esL.g.st P).vS with
      | none =>
        rw [hvSL] at hvS_sync
        dsimp only [PaperHkL, PaperHkM, hooksSlotLocal, hooksFSMulti, mo]
        simp only [liftH_run, hvSL, hvS_sync, hvRt_M, StateT.run_bind, StateT.run_pure, pure_bind,
          StateT.run_modify, Bool.false_eq_true, ↓reduceIte, simulateQ_pure, Option.map_none]
        refine Coupled3.pure (stepPost_sync ?_ (fun _ => ⟨?_, rfl⟩) rfl (fun _ => rfl)
          (epochQepInv_afterCorr shift? P hqep) hsync_ac)
        all_goals exact congrArg some (hrealParty_eq none _ fun ep => by
          cases h : (esM.g.st P).vR ep with | none => simpa [h] using hvR_map ep | some x => cases x <;> simpa [h] using hvR_map ep)
      | some so =>
        rcases so with ⟨ss, (_ | sIdx)⟩
        · rw [hvSL] at hvS_sync
          dsimp only [PaperHkL, PaperHkM, hooksSlotLocal, hooksFSMulti, mo]
          simp only [liftH_run, hvSL, hvS_sync, hvRt_M, StateT.run_bind, StateT.run_pure, pure_bind,
            StateT.run_modify, Bool.false_eq_true, ↓reduceIte, simulateQ_pure, Option.map_some]
          refine Coupled3.pure (stepPost_sync ?_ (fun _ => ⟨?_, rfl⟩) rfl (fun _ => rfl)
            (epochQepInv_afterCorr shift? P hqep) hsync_ac)
          all_goals exact congrArg some (hrealParty_eq (some ss) _ fun ep => by
            cases h : (esM.g.st P).vR ep with | none => simpa [h] using hvR_map ep | some x => cases x <;> simpa [h] using hvR_map ep)
        · rw [hvSL] at hvS_sync
          rcases hvS_sync with ⟨hvSM, hsIdx_lt, _, hle⟩
          cases phase1_out with
          | true =>
            rw [hsync.htcurL P] at hle
            rw [healedBy_afterCorrOpt_false shift? esL.g P Δcka t hshift hle] at hheal1
            cases hheal1
          | false =>
            rcases hsync.hbook_in sIdx hsIdx_lt with ⟨ss_sIdx, hinv_sIdx, hss1, hss2⟩
            have hss_eq : ss_sIdx = ss := hss2 P ss hvSL
            subst hss_eq
            have hinv_f := activeSessInv_phase1_to_false hinv_sIdx
            rcases activeSessInv_corruptSender C ℓ encT idOf hinv_f with ⟨sM', hcs_eval, hinv'⟩
            let bk_upd := Function.update esM.h.book sIdx (some { (esM.h.book sIdx).getD {} with sCorr := true })
            let tblM' := Function.update tblM sIdx sM'
            dsimp only [tbl₂, Bool.false_eq_true, ↓reduceIte]
            let mM' : ProbComp ((Option (PartyState (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt RootKey pSS pRS) × MultiES Pt ℓ) ×
                ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))) :=
              Pure.pure ((some (realParty (esM.g.st P) (esM.g.st P).γ (esM.g.st P).root
                (some ss_sIdx) (fun ep => ((esL.g.st P).vR ep).map Prod.fst)),
                { esM with g := afterCorrOpt shift? esM.g P, h := { esM.h with book := bk_upd } }),
                (fun _ => false, tblM'))
            refine Coupled3.eq
              (mL' := Pure.pure (some (realParty (esL.g.st P) (esL.g.st P).γ (esL.g.st P).root
                (some ss_sIdx) (fun ep => ((esL.g.st P).vR ep).map Prod.fst)),
                { esL with g := afterCorrOpt shift? esL.g P }))
              (m₁' := mM') (m₂' := mM')
              (by dsimp only [PaperHkL, hooksSlotLocal]
                  simp [hvSL, StateT.run_bind, StateT.run_pure, StateT.run_modify, simulateQ_pure])
              ?_ ?_ (Coupled3.pure (stepPost_sync (tblL' := tblM')
                (congrArg some (hrealParty_eq (some ss_sIdx) _ fun _ => rfl)) (fun h => Bool.noConfusion h)
                rfl (fun h => Bool.noConfusion h) (epochQepInv_afterCorr shift? P hqep)
                { hsync_ac with
                  htbl_eq := fun _ => rfl
                  hbook_out := fun i hi => by
                    dsimp only at hi; have hne : i ≠ sIdx := by omega
                    let ⟨hb, hm, _⟩ := hsync.hbook_out i hi
                    exact ⟨by dsimp [bk_upd]; rw [Function.update_of_ne hne]; exact hb,
                           by dsimp [tblM']; rw [Function.update_of_ne hne]; exact hm,
                           fun h => Bool.noConfusion h⟩
                  hbook_in := fun i hi => by
                    dsimp only; rw [hpL.1]
                    by_cases hi_eq : i = sIdx
                    · subst hi_eq
                      refine ⟨ss_sIdx, ?_, hss1, hss2⟩
                      dsimp [bk_upd, tblM']; rw [Function.update_self, Function.update_self]
                      exact activeSessInv_false_set_sL hinv'
                    · let ⟨ss_i, hinv_i, hss1_i, hss2_i⟩ := hsync.hbook_in i hi
                      refine ⟨ss_i, ?_, hss1_i, hss2_i⟩
                      dsimp [bk_upd, tblM']
                      rw [Function.update_of_ne hi_eq, Function.update_of_ne hi_eq]
                      exact activeSessInv_false_set_sL (activeSessInv_phase1_to_false hinv_i) }))
            all_goals
              dsimp only [PaperHkM, PaperImpl, hooksFSMulti, mo, mM']
              simp only [liftH_run, hvSM, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                simulateQ_bind, bind_assoc, pure_bind]
              rw [liftFSMulti_corruptSender_eval C encT idOf sIdx esM.h tblM hcs_eval]
              simp only [hvRt_M, bk_upd, tblM', StateT.run_bind, StateT.run_modify, StateT.run_pure,
                simulateQ_pure, pure_bind, Bool.false_eq_true, ↓reduceIte]
              congr 5; funext ep; cases h : (esM.g.st P).vR ep with
              | none => simpa [h] using (hvR_map ep).symm
              | some x => cases x <;> simpa [h] using (hvR_map ep).symm
  · simp only [Bool.not_eq_true] at hca
    have hcaM := hca_eq.symm.trans hca
    simp only [hca, hcaM, Bool.not_false, ↓reduceIte, StateT.run_pure, simulateQ_pure]
    exact Coupled3.pure (stepPost_sync rfl (fun _ => ⟨rfl, rfl⟩) rfl (fun _ => rfl) hqep
      (hsync_same esL.g esM.g hsync.herase rfl rfl hsync.hwinL hsync.hwinM hsync.hbL hsync.hbM
        rfl rfl (hheal_stay hca)))

private theorem corrEPaper_coupled (shift? : Option ℕ)
    (hshift : ∀ l, shift? = some l → l < t) {phase1 : Bool} {rem : ℕ}
    (hvg : lastLeakGuessAdmissible (2 + Δcka) tL t = true) (P : Party)
    {esL : SlotES Pt ℓ} {esM : MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hqep : EpochQepInv qep esL.g) (hheal : healedBy esL.g.tL (2 + Δcka) t = phase1)
    (hsync : SPM phase1 (rem + 1) esL esM tblM tblL) :
    let mo : Mode := ⟨true, tL, t⟩
    Coupled3 (SPP phase1 rem) (simulateQ (pKS) ((corrEOpt shift? (pHkL) mo.policy P).run esL))
      ((simulateQ (pubFsMultiImpl (pImpl false))
        ((corrEOpt shift? (pHkM false) mo.policy P).run esM)).run
        (fun _ => false, tblM))
      ((simulateQ (pubFsMultiImpl (pImpl phase1))
        ((corrEOpt shift? (pHkM phase1) mo.policy P).run esM)).run
        (fun _ => false, tblL)) := by
  cases phase1
  · rw [hsync.htbl_eq rfl]
    exact corrEPaper_coupled_phase shift? hshift (phase1_out := false)
      (fun h => Bool.noConfusion h) hvg P hqep hsync
      (fun _ _ => healedBy_afterCorrOpt_false_of_false shift? P hheal) (fun _ _ => hheal)
  · by_cases htrans : esL.g.corrAllowedPaper P = true ∧
        ((⟨true, tL, t⟩ : Mode).policy.leakDoom esL.g (afterCorrOpt shift? esL.g P) ||
          (⟨true, tL, t⟩ : Mode).policy.corrDoom esL.g P) = false ∧
        healedBy (afterCorrOpt shift? esL.g P).tL (2 + Δcka) t = false
    · rcases htrans with ⟨hca, hdoom, hhf⟩
      exact (corrEPaper_coupled_phase shift? hshift (phase1_out := false)
        (fun h => Bool.noConfusion h) hvg P hqep hsync
        (fun _ _ => hhf) (fun hf _ => by rw [hca] at hf; cases hf)).phase2_to_phase1
    · refine corrEPaper_coupled_phase shift? hshift (phase1_out := true) id hvg P hqep hsync ?_
        (fun _ h => Bool.noConfusion h)
      intro hca hdoom
      cases hh : healedBy (afterCorrOpt shift? esL.g P).tL (2 + Δcka) t
      · exact absurd ⟨hca, hdoom, hh⟩ htrans
      · rfl

private def FsRecvPost (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (t ep : ℕ) (ks : ℕ → BitVec 256) (phase1 : Bool)
    (hL : LocalHSt Pt) (hM : MultiHSt Pt) (tblM tblL : ℕ → SessHSt Pt ℓ) (rsvL : pRS × Option ℕ)
    (ssLoc : pSS) (hdr : Header Pt) (e : pCt) (rL : Option (Option ((pRS × Option ℕ) ×
            ℕ × (LibsignalMsgPublicPart × Plain ℓ))) × LocalHSt Pt)
    (r₀ r₁ : (Option (Option ((pRS ⊕ ℕ) × ℕ × (LibsignalMsgPublicPart × Plain ℓ))) × MultiHSt Pt) ×
            ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))) : Prop :=
  let fs := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
  (phase1 = true ∧ r₁.1.1 = none ∧ r₁.1.2.lfWin = true) ∨
  (rL.2.usedSlot = hL.usedSlot ∧
    rL.2.loc.cache = hL.loc.cache ∧ rL.2.loc.table = hL.loc.table ∧ rL.2.loc.sessions = hL.loc.sessions ∧
    r₁.1.2 = r₀.1.2 ∧
    match rsvL with
    | (rs, none) =>
      ep ≠ t ∧
      match fs.receive rs hdr e with
      | none =>
        rL.1 = some none ∧
        r₀ = ((some none, hM), (fun _ => false, tblM)) ∧
        r₁ = ((some none, hM), (fun _ => false, tblL))
      | some (rs', idxOut, pmOut) =>
        rL.1 = some (some ((rs', none), idxOut, pmOut)) ∧
        r₀ = ((some (some (.inl rs', idxOut, pmOut)), hM), (fun _ => false, tblM)) ∧
        r₁ = ((some (some (.inl rs', idxOut, pmOut)), hM), (fun _ => false, tblL))
    | (rsLoc, some sIdx) =>
      ep = t ∧
      ∃ hM' tblM' tblL', r₀ = ((r₀.1.1, hM'), (fun _ => false, tblM')) ∧
        r₁ = ((r₁.1.1, hM'), (fun _ => false, tblL')) ∧
        (phase1 = false → tblL' = tblM') ∧
        hM'.cache = hM.cache ∧ hM'.table = hM.table ∧
        hM'.sessions = hM.sessions ∧ hM'.lfWin = hM.lfWin ∧
        (∀ i, i ≠ sIdx → hM'.book i = hM.book i ∧ tblM' i = tblM i ∧ tblL' i = tblL i) ∧
        match fs.receive rsLoc hdr e with
        | none =>
          rL.1 = some none ∧ r₀.1.1 = some none ∧ r₁.1.1 = some none ∧
          ActiveSessInv C ℓ encT idOf phase1 (ks sIdx) ssLoc rsLoc ((hM'.book sIdx).getD {}) (tblM' sIdx) (tblL' sIdx)
        | some (rsLoc', idxOut, pmOut) =>
          rL.1 = some (some ((rsLoc', some sIdx), idxOut, pmOut)) ∧
          r₀.1.1 = some (some (.inr sIdx, idxOut, pmOut)) ∧
          r₁.1.1 = some (some (.inr sIdx, idxOut, pmOut)) ∧
          ActiveSessInv C ℓ encT idOf phase1 (ks sIdx) ssLoc rsLoc'
            ((hM'.book sIdx).getD {}) (tblM' sIdx) (tblL' sIdx))

private theorem fsRecv_coupled {ep : ℕ} {phase1 : Bool}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (ctxL : PaperCtxL Pt ℓ) (ctxM : PaperCtxM Pt ℓ) (P : Party)
    (hheal : ep = t → healedBy ctxM.tL (2 + Δcka) t = phase1)
    (hL : LocalHSt Pt) (hM : MultiHSt Pt) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (htbl_eq : phase1 = false → tblL = tblM) (rsvL : pRS × Option ℕ) (rsvM : pRS ⊕ ℕ)
    (ssLoc : pSS) (hdr : Header Pt) (e : pCt)
    (recL recM : Option (Record (pMsg) (Header Pt × pCt)))
    (hv : (ep ≠ t ∧ ∃ rs, rsvL = (rs, none) ∧ rsvM = .inl rs) ∨ (ep = t ∧ ∃ rsLoc sIdx,
        rsvL = (rsLoc, some sIdx) ∧ rsvM = .inr sIdx ∧ sIdx < hM.sessions.length ∧
        pASI phase1 (ks sIdx) ssLoc rsLoc ((hM.book sIdx).getD {}) (tblM sIdx) (tblL sIdx))) :
    Coupled3 (FsRecvPost C ℓ encT idOf t ep ks phase1 hL hM tblM tblL rsvL ssLoc hdr e)
      (simulateQ (pKS) (((pHkL).fsRecv ctxL P ep rsvL hdr e recL).run hL))
      ((simulateQ (pubFsMultiImpl (pImpl false))
        (((pHkM false).fsRecv ctxM P ep rsvM hdr e recM).run hM)).run
        (fun _ => false, tblM))
      ((simulateQ (pubFsMultiImpl (pImpl phase1))
        (((pHkM phase1).fsRecv ctxM P ep rsvM hdr e recM).run hM)).run
        (fun _ => false, tblL)) := by
  let fs := pFS
  rcases hv with ⟨hep, rs, rfl, rfl⟩ | ⟨heq_ep, rsLoc, sIdx, rfl, rfl, hsIdx_lt, hinv⟩
  · dsimp only [PaperHkL, PaperHkM, hooksSlotLocal, hooksFSMulti]
    cases hrec : fs.receive rs hdr e with
    | none =>
      simp only [StateT.run_pure, simulateQ_pure, Option.map_none]
      exact Coupled3.pure (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, hep, by simp [fs, hrec]⟩)
    | some o =>
      rcases o with ⟨rs', idxOut, pmOut⟩
      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
        simulateQ_pure, Option.map_some]
      exact Coupled3.pure (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, hep, by simp [fs, hrec]⟩)
  · subst ep
    have hheal' := hheal rfl
    let bk := (hM.book sIdx).getD {}
    have hL_none : fs.receive rsLoc hdr e = none → simulateQ (pKS)
        (((pHkL).fsRecv ctxL P t (rsLoc, some sIdx) hdr e recL).run hL) =
        Pure.pure (some none, hL) := fun hrec => by
      dsimp only [PaperHkL, hooksSlotLocal]; simp [fs, hrec, StateT.run_pure, simulateQ_pure]
    have hL_some : ∀ {rsLoc' idxOut pmOut}, fs.receive rsLoc hdr e = some (rsLoc', idxOut, pmOut) →
        simulateQ (pKS) (((pHkL).fsRecv ctxL P t (rsLoc, some sIdx) hdr e recL).run hL) =
          Pure.pure (some (some ((rsLoc', some sIdx), idxOut, pmOut)),
            { hL with loc := { hL.loc with lastIdx := some sIdx } }) := fun hrec => by
      dsimp only [PaperHkL, hooksSlotLocal]; simp [fs, hrec, StateT.run_modify, simulateQ_pure]
    cases hmatch : bk.fsTrans.find? (fun x => x.2 == (hdr, e)) with
    | some mEntry =>
      rcases activeSessInv_deliver C hD signalRoundTripShort_proto ℓ (hrt_and_len_check ℓ hℓ).2
        encT idOf hinv hdr e hmatch with ⟨p, hpub, hdeliv⟩
      have hM_deliv_ev : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) (u : ReceiveResult (Plain ℓ)) (s' : SessHSt Pt ℓ),
          (deliverH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
            (hp 0 0 la) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
            ((hdr, p), e)).run (tbl sIdx) = Pure.pure (some u, s') →
          (simulateQ (pubFsMultiImpl (pImpl la))
            (((pHkM la).fsRecv ctxM P t (.inr sIdx) hdr e recM).run hM)).run (fun _ => false, tbl) =
          match u with
          | .rejected => Pure.pure ((some none, hM), (fun _ => false, Function.update tbl sIdx s'))
          | .accepted i (some m') =>
            let bk' : FSMultiBook Pt pCt := { bk with fsTrans := bk.fsTrans.filter (·.1 != mEntry.1) }
            Pure.pure ((some (some (.inr sIdx, i, (p, m'))), { hM with book := Function.update hM.book sIdx (some bk') }),
              (fun _ => false, Function.update tbl sIdx s'))
          | .accepted _ none =>
            (simulateQ (pubFsMultiImpl (pImpl la))
              (((pHkM la).fsRecv ctxM P t (.inr sIdx) hdr e recM).run hM)).run (fun _ => false, tbl) := fun la tbl u s' hdel => by
        rcases u with _ | ⟨i, (_ | m')⟩
        · dsimp only [PaperHkM, PaperImpl, hooksFSMulti]; rw [StateT.run_bind, StateT.run_get]
          simp only [pure_bind, hdr_ct_beq_eq,
            show ((hM.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e)) = some mEntry from hmatch,
            Option.isNone_some, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            StateT.run_bind, simulateQ_bind, Bool.not_true, Option.isSome_some]
          rw [liftFSMulti_deliver_some_eval C encT idOf la sIdx hdr e p hpub hM tbl hdel]
          simp [map_withPub_rejected, StateT.run_pure, simulateQ_pure]
        · rfl
        · dsimp only [PaperHkM, PaperImpl, hooksFSMulti]; rw [StateT.run_bind, StateT.run_get]
          simp only [pure_bind, hdr_ct_beq_eq,
            show ((hM.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e)) = some mEntry from hmatch,
            Option.isNone_some, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            StateT.run_bind, simulateQ_bind, Bool.not_true, Option.isSome_some]
          rw [liftFSMulti_deliver_some_eval C encT idOf la sIdx hdr e p hpub hM tbl hdel]
          simp [map_withPub_accepted, StateT.run_modify, StateT.run_pure, simulateQ_pure, bk]
      cases hrec : fs.receive rsLoc hdr e with
      | none =>
        rw [hrec] at hdeliv; rcases hdeliv with ⟨sM', sL', hdelM, hdelL_fn, hinv'⟩
        let tblM' := Function.update tblM sIdx sM'
        let tblL' := if phase1 then Function.update tblL sIdx sL' else tblM'
        have h0_eq := hM_deliv_ev false tblM .rejected sM' hdelM
        have h1_eq : (simulateQ (pubFsMultiImpl (pImpl phase1))
            (((pHkM phase1).fsRecv ctxM P t (.inr sIdx) hdr e recM).run hM)).run (fun _ => false, tblL) =
            Pure.pure ((some none, hM), (fun _ => false, tblL')) := by
          cases phase1
          · rw [htbl_eq rfl]; simpa [tblL', tblM'] using h0_eq
          · simpa [tblL'] using hM_deliv_ev true tblL .rejected sL' (hdelL_fn rfl)
        refine Coupled3.eq (hL_none hrec) h0_eq h1_eq (Coupled3.pure (Or.inr
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, hM, tblM', tblL', rfl, rfl, fun hp => by simp [tblL', hp],
            rfl, rfl, rfl, rfl,
            fun i hne => by cases phase1 <;> [rw [htbl_eq rfl]; skip] <;> simp [tblM', tblL', Function.update_of_ne hne], ?_⟩))
        dsimp only [FsRecvPost]; rw [show pFS = fs from rfl, hrec]; refine ⟨rfl, rfl, rfl, ?_⟩
        cases phase1
        · simpa [tblM', tblL', bk, Function.update_self] using activeSessInv_false_set_sL hinv'
        · simpa [tblM', tblL', bk, Function.update_self] using hinv'
      | some o =>
        rcases o with ⟨rsLoc', idxOut, pmOut⟩
        rw [hrec] at hdeliv; rcases hdeliv with ⟨hm1, sM', sL', hdelM, hdelL_fn, hpm1, hinv'⟩
        have hpm_eq : (p, pmOut.2) = pmOut := Prod.ext hpm1.symm rfl
        let bk' : FSMultiBook Pt pCt := { bk with fsTrans := bk.fsTrans.filter (·.1 != mEntry.1) }
        let hM' := { hM with book := Function.update hM.book sIdx (some bk') }
        let tblM' := Function.update tblM sIdx sM'
        let tblL' := if phase1 then Function.update tblL sIdx sL' else tblM'
        have h0_eq : (simulateQ (pubFsMultiImpl (pImpl false))
            (((pHkM false).fsRecv ctxM P t (.inr sIdx) hdr e recM).run hM)).run (fun _ => false, tblM) =
            Pure.pure ((some (some (.inr sIdx, idxOut, pmOut)), hM'), (fun _ => false, tblM')) := by
          simpa [hpm_eq, hM', bk', tblM'] using hM_deliv_ev false tblM (.accepted idxOut (some pmOut.2)) sM' hdelM
        have h1_eq : (simulateQ (pubFsMultiImpl (pImpl phase1))
            (((pHkM phase1).fsRecv ctxM P t (.inr sIdx) hdr e recM).run hM)).run (fun _ => false, tblL) =
            Pure.pure ((some (some (.inr sIdx, idxOut, pmOut)), hM'), (fun _ => false, tblL')) := by
          cases phase1
          · rw [htbl_eq rfl]; simpa [tblL', tblM', hM'] using h0_eq
          · simpa [hpm_eq, hM', bk', tblL'] using hM_deliv_ev true tblL (.accepted idxOut (some pmOut.2)) sL' (hdelL_fn rfl)
        refine Coupled3.eq (hL_some hrec) h0_eq h1_eq (Coupled3.pure (Or.inr
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, hM', tblM', tblL', rfl, rfl, fun hp => by simp [tblL', hp],
            rfl, rfl, rfl, rfl,
            fun i hne => by cases phase1 <;> [rw [htbl_eq rfl]; skip] <;> simp [hM', tblM', tblL', Function.update_of_ne hne], ?_⟩))
        dsimp only [FsRecvPost]; rw [show pFS = fs from rfl, hrec]; refine ⟨rfl, rfl, rfl, ?_⟩
        cases phase1
        · simpa [hM', tblM', tblL', bk', Function.update_self] using activeSessInv_false_set_sL hinv'
        · simpa [hM', tblM', tblL', bk', Function.update_self] using hinv'
    | none =>
      cases phase1 with
      | false =>
        rw [htbl_eq rfl]
        have hpre_corr : ∃ (hM₁ : MultiHSt Pt) (tblM₁ : ℕ → SessHSt Pt ℓ),
            hM₁.cache = hM.cache ∧ hM₁.table = hM.table ∧
            hM₁.sessions = hM.sessions ∧ hM₁.lfWin = hM.lfWin ∧
            (∀ i, i ≠ sIdx → hM₁.book i = hM.book i ∧ tblM₁ i = tblM i) ∧
            ((hM₁.book sIdx).getD {}).sCorr = true ∧
            ((hM₁.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e)) = none ∧
            pASI false (ks sIdx) ssLoc rsLoc
              ((hM₁.book sIdx).getD {}) (tblM₁ sIdx) (tblM₁ sIdx) ∧
            ((simulateQ (pubFsMultiImpl (pImpl false))
              (((pHkM false).fsRecv ctxM P t (.inr sIdx) hdr e recM).run hM)).run
              (fun _ => false, tblM)) =
            ((simulateQ (pubFsMultiImpl (pImpl false)) ((do
                let res ← liftFSMulti sIdx (injectQuery (SenderState := pSS)
                  (ReceiverState := pRS)
                  (Message := pMsg) hdr e)
                match res with
                | none => pure none | some .rejected => pure (some none)
                | some (.accepted i mo') =>
                  let _ ← get
                  let drop := (Option.map (fun x : ℕ × (Header Pt × (pCt)) => x.1) none).getD i
                  modify fun (s : MultiHSt Pt) =>
                    let b := (s.book sIdx).getD {}
                    { s with book := Function.update s.book sIdx (some { b with fsTrans := b.fsTrans.filter (·.1 != drop) }) }
                  match mo', recM with
                  | some m, _ => pure (some (some ((Sum.inr sIdx : pRS ⊕ ℕ), i, m)))
                  | none, some r => pure (some (some ((Sum.inr sIdx : pRS ⊕ ℕ), i, r.msg)))
                  | none, none => pure none).run hM₁)).run (fun _ => false, tblM₁)) := by
          cases hsc : ((hM.book sIdx).getD {}).sCorr with
          | true =>
            refine ⟨hM, tblM, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, hsc, hmatch,
              activeSessInv_false_set_sL hinv, ?_⟩
            dsimp only [PaperHkM, hooksFSMulti]; rw [StateT.run_bind, StateT.run_get]
            simp only [pure_bind, hdr_ct_beq_eq,
              show ((hM.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e)) = none from hmatch,
              Option.isNone_none, hheal', hsc, Bool.not_true, Bool.not_false, Bool.true_and,
              Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Option.map_none, Option.getD_none]
            refine congrArg (fun f => ((simulateQ (pubFsMultiImpl (pImpl false))
              ((liftFSMulti sIdx (injectQuery hdr e) >>= f).run _)).run _))
              (funext fun res => by rcases res with _ | (_ | ⟨i, mo'⟩) <;> [rfl; rfl; cases mo' <;> cases recM <;> rfl])
          | false =>
            rcases activeSessInv_corruptSender C ℓ encT idOf hinv with ⟨sM₁, hcs_eval, hinv₁⟩
            let bk₁ : FSMultiBook Pt (pCt) := { bk with sCorr := true }
            let hM₁ := { hM with book := Function.update hM.book sIdx (some bk₁) }
            let tblM₁ := Function.update tblM sIdx sM₁
            refine ⟨hM₁, tblM₁, rfl, rfl, rfl, rfl,
              fun i hne => by simp [hM₁, tblM₁, Function.update_of_ne hne],
              by simp [hM₁, bk₁, Function.update_self],
              by simpa [hM₁, bk₁, bk, Function.update_self] using hmatch,
              by simpa [hM₁, tblM₁, bk₁, bk, Function.update_self] using activeSessInv_false_set_sL hinv₁, ?_⟩
            dsimp only [PaperHkM, PaperImpl, hooksFSMulti]; rw [StateT.run_bind, StateT.run_get]
            simp only [pure_bind, hdr_ct_beq_eq,
              show ((hM.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e)) = none from hmatch,
              Option.isNone_none, hheal', hsc, Bool.not_false, Bool.not_true, Bool.true_and,
              Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Option.map_none, Option.getD_none]
            rw [StateT.run_bind, simulateQ_bind, StateT.run_bind,
              liftFSMulti_corruptSender_eval C encT idOf sIdx hM tblM hcs_eval]
            simp only [pure_bind]; rw [StateT.run_bind, StateT.run_modify]; simp only [pure_bind, hM₁, tblM₁, bk₁, bk]
            refine congrArg (fun f => ((simulateQ (pubFsMultiImpl (pImpl false))
              ((liftFSMulti sIdx (injectQuery hdr e) >>= f).run _)).run _))
              (funext fun res => by rcases res with _ | (_ | ⟨i, mo'⟩) <;> [rfl; rfl; cases mo' <;> cases recM <;> rfl])
        rcases hpre_corr with ⟨hM₁, tblM₁, hc1, ht1, hs1, hlf1, hne1, hsc1, hmatch1, hinv₁, hM_unfold⟩
        cases hpub : lPubOf protoSignalCodec e.2 with
        | none =>
          have hrec_none : fs.receive rsLoc hdr e = none := by dsimp only [fs]; rw [lFS_receive_eq, hpub]
          have hM_eq : (simulateQ (pubFsMultiImpl (pImpl false))
              (((pHkM false).fsRecv ctxM P t (.inr sIdx) hdr e recM).run hM)).run
              (fun _ => false, tblM) = Pure.pure ((some none, hM₁), (fun _ => false, tblM₁)) := by
            rw [hM_unfold]; dsimp only [PaperImpl]; simp only [StateT.run_bind, simulateQ_bind]
            rw [liftFSMulti_inject_none_eval C encT idOf false sIdx hdr e hpub hM₁ tblM₁]
            simp [StateT.run_pure, simulateQ_pure]
          refine Coupled3.eq (hL_none hrec_none) hM_eq hM_eq (Coupled3.pure (Or.inr
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, hM₁, tblM₁, tblM₁, rfl, rfl, fun _ => rfl,
              hc1, ht1, hs1, hlf1, fun i hne => ⟨(hne1 i hne).1, (hne1 i hne).2, (hne1 i hne).2⟩, ?_⟩))
          dsimp only [FsRecvPost]; rw [show pFS = fs from rfl, hrec_none]
          exact ⟨rfl, rfl, rfl, hinv₁⟩
        | some p =>
          have hinj := activeSessInv_inject_phase2 C ℓ encT idOf hinv₁ hsc1 hdr e hmatch1 p hpub
          cases hrec : fs.receive rsLoc hdr e with
          | none =>
            rw [hrec] at hinj; rcases hinj with ⟨sM₂, hinjM, hinv₂⟩
            let tblM₂ := Function.update tblM₁ sIdx sM₂
            have hM_eq : (simulateQ (pubFsMultiImpl (pImpl false))
                (((pHkM false).fsRecv ctxM P t (.inr sIdx) hdr e recM).run hM)).run
                (fun _ => false, tblM) = Pure.pure ((some none, hM₁), (fun _ => false, tblM₂)) := by
              rw [hM_unfold]; dsimp only [PaperImpl]; simp only [StateT.run_bind, simulateQ_bind]
              rw [liftFSMulti_inject_some_eval C encT idOf false sIdx hdr e p hpub hM₁ tblM₁ hinjM]
              simp [map_withPub_rejected, StateT.run_pure, simulateQ_pure, tblM₂]
            refine Coupled3.eq (hL_none hrec) hM_eq hM_eq (Coupled3.pure (Or.inr
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, hM₁, tblM₂, tblM₂, rfl, rfl, fun _ => rfl,
                hc1, ht1, hs1, hlf1, fun i hne => by
                  rcases hne1 i hne with ⟨hb_i, ht_i⟩
                  exact ⟨hb_i, by simp [tblM₂, Function.update_of_ne hne, ht_i], by simp [tblM₂, Function.update_of_ne hne, ht_i]⟩, ?_⟩))
            dsimp only [FsRecvPost]; rw [show pFS = fs from rfl, hrec]
            exact ⟨rfl, rfl, rfl, by simpa [tblM₂, Function.update_self] using activeSessInv_false_set_sL hinv₂⟩
          | some o =>
            rcases o with ⟨rsLoc', idxOut, pmOut⟩
            rw [hrec] at hinj; rcases hinj with ⟨sM₂, hinjM, hpm1, hinv₂⟩
            have hpm_eq : (p, pmOut.2) = pmOut := Prod.ext hpm1.symm rfl
            let bk₂ : FSMultiBook Pt (pCt) :=
              { (hM₁.book sIdx).getD {} with fsTrans := ((hM₁.book sIdx).getD {}).fsTrans.filter (·.1 != idxOut) }
            let hM₂ := { hM₁ with book := Function.update hM₁.book sIdx (some bk₂) }
            let tblM₂ := Function.update tblM₁ sIdx sM₂
            have hM_eq : (simulateQ (pubFsMultiImpl (pImpl false))
                (((pHkM false).fsRecv ctxM P t (.inr sIdx) hdr e recM).run hM)).run
                (fun _ => false, tblM) = Pure.pure ((some (some (.inr sIdx, idxOut, pmOut)), hM₂), (fun _ => false, tblM₂)) := by
              rw [hM_unfold]; dsimp only [PaperImpl]; simp only [StateT.run_bind, simulateQ_bind]
              rw [liftFSMulti_inject_some_eval C encT idOf false sIdx hdr e p hpub hM₁ tblM₁ hinjM]
              simp [map_withPub_accepted, hpm_eq, StateT.run_modify, StateT.run_pure, simulateQ_pure, hM₂, tblM₂, bk₂]
            refine Coupled3.eq (hL_some hrec) hM_eq hM_eq (Coupled3.pure (Or.inr
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, hM₂, tblM₂, tblM₂, rfl, rfl, fun _ => rfl,
                hc1, ht1, hs1, hlf1, fun i hne => by
                  rcases hne1 i hne with ⟨hb_i, ht_i⟩
                  exact ⟨by simp [hM₂, Function.update_of_ne hne, hb_i],
                         by simp [tblM₂, Function.update_of_ne hne, ht_i],
                         by simp [tblM₂, Function.update_of_ne hne, ht_i]⟩, ?_⟩))
            dsimp only [FsRecvPost]; rw [show pFS = fs from rfl, hrec]
            exact ⟨rfl, rfl, rfl, by simpa [hM₂, tblM₂, bk₂, Function.update_self] using activeSessInv_false_set_sL hinv₂⟩
      | true =>
        cases hpub : lPubOf protoSignalCodec e.2 with
        | none =>
          have hrec_none : fs.receive rsLoc hdr e = none := by dsimp only [fs]; rw [lFS_receive_eq, hpub]
          have hM_inj_none : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ),
              (simulateQ (pubFsMultiImpl (pImpl la))
                (((pHkM la).fsRecv ctxM P t (.inr sIdx) hdr e recM).run hM)).run
                (fun _ => false, tbl) = Pure.pure ((some none, hM), (fun _ => false, tbl)) := fun la tbl => by
            dsimp only [PaperHkM, PaperImpl, hooksFSMulti]; rw [StateT.run_bind, StateT.run_get]
            simp only [pure_bind, hdr_ct_beq_eq,
              show ((hM.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e)) = none from hmatch,
              Option.isNone_none, hheal', Bool.not_true, Bool.false_and, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind, Option.isSome_none]
            rw [liftFSMulti_inject_none_eval C encT idOf la sIdx hdr e hpub hM tbl]
            simp [StateT.run_pure, simulateQ_pure]
          refine Coupled3.eq (hL_none hrec_none) (hM_inj_none false tblM) (hM_inj_none true tblL) (Coupled3.pure (Or.inr
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, hM, tblM, tblL, rfl, rfl, fun h => Bool.noConfusion h,
              rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, ?_⟩))
          dsimp only [FsRecvPost]; rw [show pFS = fs from rfl, hrec_none]
          exact ⟨rfl, rfl, rfl, hinv⟩
        | some p =>
          rcases activeSessInv_inject_phase1 C ℓ encT idOf hinv hdr e hmatch p hpub with
            ⟨msg, sL', hsc_f, hcnt_lt, hinjL⟩ | hinj2
          · let rL_val : Option (Option ((pRS × Option ℕ) ×
                ℕ × (pMsg))) × LocalHSt Pt :=
              match fs.receive rsLoc hdr e with
              | none => (some none, hL)
              | some (rs', i, m) =>
                (some (some ((rs', some sIdx), i, m)), { hL with loc := { hL.loc with lastIdx := some sIdx } })
            have hL_eq : simulateQ (pKS)
                (((pHkL).fsRecv ctxL P t (rsLoc, some sIdx) hdr e recL).run hL) =
                Pure.pure rL_val := by
              dsimp only [PaperHkL, hooksSlotLocal, rL_val]
              cases hrec : fs.receive rsLoc hdr e <;> simp [fs, hrec, StateT.run_modify, StateT.run_pure, simulateQ_pure]
            have h1_eq : (simulateQ (pubFsMultiImpl (pImpl true))
                (((pHkM true).fsRecv ctxM P t (.inr sIdx) hdr e recM).run hM)).run
                (fun _ => false, tblL) =
                Pure.pure ((none, { hM with lfWin := true }), (fun _ => false, Function.update tblL sIdx sL')) := by
              dsimp only [PaperHkM, PaperImpl, hooksFSMulti]; rw [StateT.run_bind, StateT.run_get]
              simp only [pure_bind, hdr_ct_beq_eq,
                show ((hM.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e)) = none from hmatch,
                Option.isNone_none, hheal', Bool.not_true, Bool.false_and, Bool.and_false,
                Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind, Option.isSome_none]
              rw [liftFSMulti_inject_some_eval C encT idOf true sIdx hdr e p hpub hM tblL hinjL]
              simp [map_withPub_accepted, StateT.run_get, StateT.run_modify, StateT.run_pure, simulateQ_pure, hsc_f, hcnt_lt]
            let m₀ := (simulateQ (pubFsMultiImpl (pImpl false))
              (((pHkM false).fsRecv ctxM P t (.inr sIdx) hdr e recM).run hM)).run
              (fun _ => false, tblM)
            exact Coupled3.eq hL_eq (bind_pure m₀).symm h1_eq
              (Coupled3.bind_dummy_m1 m₀ fun _ => Coupled3.pure (Or.inl ⟨rfl, rfl, rfl⟩))
          · cases hrec : fs.receive rsLoc hdr e with
            | none =>
              rw [hrec] at hinj2; rcases hinj2 with ⟨sM', sL', hinjM, hinjL, hinv'⟩
              let tblM' := Function.update tblM sIdx sM'; let tblL' := Function.update tblL sIdx sL'
              have hM_inj_rej : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) (s' : SessHSt Pt ℓ),
                  (injectH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
                    (hp 0 0 la) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
                    ((hdr, p), e)).run (tbl sIdx) = Pure.pure (some .rejected, s') →
                  (simulateQ (pubFsMultiImpl (pImpl la))
                    (((pHkM la).fsRecv ctxM P t (.inr sIdx) hdr e recM).run hM)).run
                    (fun _ => false, tbl) =
                  Pure.pure ((some none, hM), (fun _ => false, Function.update tbl sIdx s')) := fun la tbl s' hinj_ev => by
                dsimp only [PaperHkM, PaperImpl, hooksFSMulti]; rw [StateT.run_bind, StateT.run_get]
                simp only [pure_bind, hdr_ct_beq_eq,
                  show ((hM.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e)) = none from hmatch,
                  Option.isNone_none, hheal', Bool.not_true, Bool.false_and, Bool.and_false,
                  Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind, Option.isSome_none]
                rw [liftFSMulti_inject_some_eval C encT idOf la sIdx hdr e p hpub hM tbl hinj_ev]
                simp [map_withPub_rejected, StateT.run_pure, simulateQ_pure]
              refine Coupled3.eq (hL_none hrec) (hM_inj_rej false tblM sM' hinjM) (hM_inj_rej true tblL sL' hinjL)
                (Coupled3.pure (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, hM, tblM', tblL', rfl, rfl,
                  fun h => Bool.noConfusion h, rfl, rfl, rfl, rfl,
                  fun i hne => by simp [tblM', tblL', Function.update_of_ne hne], ?_⟩))
              dsimp only [FsRecvPost]; rw [show pFS = fs from rfl, hrec]
              exact ⟨rfl, rfl, rfl, by simpa [tblM', tblL', bk, Function.update_self] using hinv'⟩
            | some o =>
              rcases o with ⟨rsLoc', idxOut, pmOut⟩
              rw [hrec] at hinj2; rcases hinj2 with ⟨sM', sL', hinjM, hinjL, hcnt_le, hpm1, hinv'⟩
              have hpm_eq : (p, pmOut.2) = pmOut := Prod.ext hpm1.symm rfl
              have hnlf : ¬ (((hM.book sIdx).getD {}).sCorr = false ∧ ((hM.book sIdx).getD {}).fsCount < idxOut) :=
                fun ⟨hsc, hlt⟩ => Nat.not_lt.mpr (hcnt_le hsc) hlt
              let bk' : FSMultiBook Pt (pCt) :=
                { bk with fsTrans := bk.fsTrans.filter (·.1 != idxOut) }
              let hM' := { hM with book := Function.update hM.book sIdx (some bk') }
              let tblM' := Function.update tblM sIdx sM'; let tblL' := Function.update tblL sIdx sL'
              have hM_inj_acc : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) (s' : SessHSt Pt ℓ),
                  (injectH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
                    (hp 0 0 la) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
                    ((hdr, p), e)).run (tbl sIdx) = Pure.pure (some (.accepted idxOut (some pmOut.2)), s') →
                  (simulateQ (pubFsMultiImpl (pImpl la))
                    (((pHkM la).fsRecv ctxM P t (.inr sIdx) hdr e recM).run hM)).run
                    (fun _ => false, tbl) =
                  Pure.pure ((some (some (.inr sIdx, idxOut, pmOut)), hM'), (fun _ => false, Function.update tbl sIdx s')) := fun la tbl s' hinj_ev => by
                dsimp only [PaperHkM, PaperImpl, hooksFSMulti]; rw [StateT.run_bind, StateT.run_get]
                simp only [pure_bind, hdr_ct_beq_eq,
                  show ((hM.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e)) = none from hmatch,
                  Option.isNone_none, hheal', Bool.not_true, Bool.false_and, Bool.and_false,
                  Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind, Option.isSome_none]
                rw [liftFSMulti_inject_some_eval C encT idOf la sIdx hdr e p hpub hM tbl hinj_ev]
                cases la <;> simp [map_withPub_accepted, hpm_eq, StateT.run_get, StateT.run_map,
                  StateT.run_modify, StateT.run_pure, simulateQ_pure, hnlf, hM', bk', bk]
              refine Coupled3.eq (hL_some hrec) (hM_inj_acc false tblM sM' hinjM) (hM_inj_acc true tblL sL' hinjL)
                (Coupled3.pure (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, hM', tblM', tblL', rfl, rfl,
                  fun h => Bool.noConfusion h, rfl, rfl, rfl, rfl,
                  fun i hne => by simp [hM', tblM', tblL', Function.update_of_ne hne], ?_⟩))
              dsimp only [FsRecvPost]; rw [show pFS = fs from rfl, hrec]
              exact ⟨rfl, rfl, rfl, by simpa [hM', tblM', tblL', bk', Function.update_self] using hinv'⟩

private theorem fsSend_inr {phase1_in phase1_out : Bool} (hph : phase1_out = true → phase1_in = true)
    (hℓ : ℓ < 10 ^ 6) (ctx : PaperCtxM Pt ℓ) (P : Party) (ep sIdx : ℕ)
    (hsafe : phase1_out = true → ctx.safeCh (2 + Δcka) P = true) {k : BitVec 256} {ssLoc : pSS}
    {rsLoc : pRS}
    (hM₁ : MultiHSt Pt) (tblM₁ tblL₁ : ℕ → SessHSt Pt ℓ)
    (hinv : pASI phase1_in k ssLoc rsLoc ((hM₁.book sIdx).getD {}) (tblM₁ sIdx) (tblL₁ sIdx))
    (hdr : Header Pt) (pm : pMsg) (hshort : pm.1.shortB = true) :
    let fs := pFS
    let o := fs.send ssLoc hdr pm
    let tbl₂ := if phase1_out then tblL₁ else tblM₁
    ∃ bk_sIdx sM' sL', (phase1_out = false → sL' = sM') ∧
      (simulateQ (pubFsMultiImpl (pImpl false))
        (((pHkM false).fsSend ctx P ep (.inr sIdx) hdr pm none).run hM₁)).run
        (fun _ => false, tblM₁) =
      Pure.pure ((some (.inr sIdx, o.2), { hM₁ with book := Function.update hM₁.book sIdx (some bk_sIdx) }),
        (fun _ => false, Function.update tblM₁ sIdx sM')) ∧
      (simulateQ (pubFsMultiImpl (pImpl phase1_out))
        (((pHkM phase1_out).fsSend ctx P ep (.inr sIdx) hdr pm none).run hM₁)).run
        (fun _ => false, tbl₂) =
      Pure.pure ((some (.inr sIdx, o.2), { hM₁ with book := Function.update hM₁.book sIdx (some bk_sIdx) }),
        (fun _ => false, Function.update tbl₂ sIdx sL')) ∧
      pASI phase1_out k o.1 rsLoc bk_sIdx sM' sL' := by
  intro fs o tbl₂
  cases phase1_out with
  | true =>
    cases hph rfl
    have hsafe' := hsafe rfl
    rcases activeSessInv_transmit C signalRoundTripShort_proto ℓ
        (hrt_and_len_check ℓ hℓ).2 encT idOf hinv hdr pm hshort with
      ⟨sM', sL', htxM, htxL_fn, hinv_tx⟩
    let bk0 := (hM₁.book sIdx).getD {}
    let cnt' := bk0.fsCount + 1
    let bk_sIdx : FSMultiBook Pt (pCt) :=
      { bk0 with fsCount := cnt', fsTrans := (cnt', hdr, o.2) :: bk0.fsTrans }
    refine ⟨bk_sIdx, sM', sL', fun h => Bool.noConfusion h, ?_, ?_, hinv_tx⟩
    all_goals
      dsimp only [PaperHkM, PaperImpl, hooksFSMulti, tbl₂, ↓reduceIte]
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hsafe', Bool.not_true, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, simulateQ_bind]
      first
      | rw [liftFSMulti_transmit_eval C encT idOf false sIdx hdr pm hM₁ tblM₁ htxM]
      | rw [liftFSMulti_transmit_eval C encT idOf true sIdx hdr pm hM₁ tblL₁ (htxL_fn rfl)]
      simp [o, fs, bk0, bk_sIdx, cnt', StateT.run_modify, StateT.run_pure, simulateQ_pure]
  | false =>
    have hinv_f := activeSessInv_phase1_to_false hinv
    dsimp only [tbl₂, Bool.false_eq_true, ↓reduceIte]
    by_cases hcs_cond : (!(ctx.safeCh (2 + Δcka) P) && !((hM₁.book sIdx).getD {}).sCorr) = true
    · rcases activeSessInv_corruptSender C ℓ encT idOf hinv_f with ⟨sM_cs, hcs_eval, hinv_cs⟩
      let bk0 := (hM₁.book sIdx).getD {}
      let bk_cs : FSMultiBook Pt (pCt) := { bk0 with sCorr := true }
      let hM_cs := { hM₁ with book := Function.update hM₁.book sIdx (some bk_cs) }
      let tblM_cs := Function.update tblM₁ sIdx sM_cs
      have hinv_cs' : pASI false k ssLoc rsLoc
          ((hM_cs.book sIdx).getD {}) (tblM_cs sIdx) (tblL₁ sIdx) := by
        dsimp only [hM_cs, tblM_cs, bk_cs, bk0]; rw [Function.update_self, Function.update_self]; exact hinv_cs
      rcases activeSessInv_transmit C signalRoundTripShort_proto ℓ
          (hrt_and_len_check ℓ hℓ).2 encT idOf hinv_cs' hdr pm hshort with
        ⟨sM', _, htx_eval, _, hinv_tx⟩
      let cnt' := ((hM_cs.book sIdx).getD {}).fsCount + 1
      let bk_sIdx : FSMultiBook Pt (pCt) :=
        { (hM_cs.book sIdx).getD {} with fsCount := cnt', fsTrans := (cnt', hdr, o.2) :: ((hM_cs.book sIdx).getD {}).fsTrans }
      have hev : (simulateQ (pubFsMultiImpl (pImpl false))
          (((pHkM false).fsSend ctx P ep (.inr sIdx) hdr pm none).run hM₁)).run
          (fun _ => false, tblM₁) =
        Pure.pure ((some (.inr sIdx, o.2), { hM₁ with book := Function.update hM₁.book sIdx (some bk_sIdx) }),
          (fun _ => false, Function.update tblM₁ sIdx sM')) := by
        dsimp only [PaperHkM, PaperImpl, hooksFSMulti]
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hcs_cond, ↓reduceIte,
          Bool.false_eq_true, simulateQ_bind]
        rw [liftFSMulti_corruptSender_eval C encT idOf sIdx hM₁ tblM₁ hcs_eval]
        simp only [pure_bind, StateT.run_bind, StateT.run_modify,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, simulateQ_bind]
        change ((simulateQ (pubFsMultiImpl (pImpl false))
            ((liftFSMulti sIdx (transmitQuery hdr pm)).run hM_cs)).run (fun _ => false, tblM_cs)) >>= _ = _
        rw [liftFSMulti_transmit_eval C encT idOf false sIdx hdr pm hM_cs tblM_cs htx_eval]
        simp [o, fs, hM_cs, tblM_cs, bk_cs, bk0, bk_sIdx, cnt', Function.update_idem,
          StateT.run_modify, StateT.run_pure, simulateQ_pure]
      exact ⟨bk_sIdx, sM', sM', fun _ => rfl, hev, hev, activeSessInv_false_set_sL hinv_tx⟩
    · rcases activeSessInv_transmit C signalRoundTripShort_proto ℓ
          (hrt_and_len_check ℓ hℓ).2 encT idOf hinv_f hdr pm hshort with
        ⟨sM', _, htx_eval, _, hinv_tx⟩
      let bk0 := (hM₁.book sIdx).getD {}
      let cnt' := bk0.fsCount + 1
      let bk_sIdx : FSMultiBook Pt (pCt) :=
        { bk0 with fsCount := cnt', fsTrans := (cnt', hdr, o.2) :: bk0.fsTrans }
      have hev : (simulateQ (pubFsMultiImpl (pImpl false))
          (((pHkM false).fsSend ctx P ep (.inr sIdx) hdr pm none).run hM₁)).run
          (fun _ => false, tblM₁) =
        Pure.pure ((some (.inr sIdx, o.2), { hM₁ with book := Function.update hM₁.book sIdx (some bk_sIdx) }),
          (fun _ => false, Function.update tblM₁ sIdx sM')) := by
        dsimp only [PaperHkM, PaperImpl, hooksFSMulti]
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hcs_cond, Bool.false_eq_true,
          ↓reduceIte, Bool.not_true, simulateQ_bind]
        rw [liftFSMulti_transmit_eval C encT idOf false sIdx hdr pm hM₁ tblM₁ htx_eval]
        simp [o, fs, bk0, bk_sIdx, cnt', StateT.run_modify, StateT.run_pure, simulateQ_pure]
      exact ⟨bk_sIdx, sM', sM', fun _ => rfl, hev, hev, activeSessInv_false_set_sL hinv_tx⟩

private theorem transmitE_coupled_phase
    {phase1_in phase1_out : Bool} (hph : phase1_out = true → phase1_in = true) {rem : ℕ}
    (hℓ : ℓ < 10 ^ 6) (qry : Party × (pMsg) × Option (BitVec 256))
    (hshort : qry.2.1.1.shortB = true)
    {esL : SlotES Pt ℓ} {esM : MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hqep : EpochQepInv qep esL.g) (hsync : SPM phase1_in (rem + 1) esL esM tblM tblL)
    (hheal_none : esL.g.epMgmt (2 + Δcka) qep qry.1 qry.2.2.isSome = none →
      phase1_out = false → healedBy esL.g.tL (2 + Δcka) t = false)
    (hheal_some : ∀ s₁L, esL.g.epMgmt (2 + Δcka) qep qry.1 qry.2.2.isSome = some s₁L →
      (⟨true, tL, t⟩ : Mode).policy.leakDoom esL.g s₁L = false →
      healedBy s₁L.tL (2 + Δcka) t = phase1_out) :
    let mo : Mode := ⟨true, tL, t⟩
    let tbl₂ := if phase1_out then tblL else tblM
    Coupled3 (SPP phase1_out rem) (simulateQ (pKS)
        ((transmitE (pHkL) (2 + Δcka) qep mo.policy qry).run esL))
      ((simulateQ (pubFsMultiImpl (pImpl false))
        ((transmitE (pHkM false) (2 + Δcka) qep mo.policy qry).run esM)).run
        (fun _ => false, tblM))
      ((simulateQ (pubFsMultiImpl (pImpl phase1_out))
        ((transmitE (pHkM phase1_out) (2 + Δcka) qep mo.policy qry).run esM)).run
        (fun _ => false, tbl₂)) := by
  intro mo tbl₂
  let cka := dhScheme Dh
  let prng := rootPRNG C.F encPt
  let fs := pFS
  rcases qry with ⟨P, m, r⟩
  dsimp only at hshort hheal_none hheal_some
  unfold transmitE
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hsync.habL, hsync.habM,
    hsync.hwinL, hsync.hwinM, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have hep_sync := eraseSt_epMgmt_sync hsync.herase (2 + Δcka) qep P r.isSome
  cases hepL : esL.g.epMgmt (2 + Δcka) qep P r.isSome with
  | none =>
    rw [hepL, Option.map_none] at hep_sync
    have hepM : esM.g.epMgmt (2 + Δcka) qep P r.isSome = none :=
      Option.map_eq_none_iff.mp hep_sync.symm
    simp only [hepM, StateT.run_pure, simulateQ_pure]
    exact Coupled3.pure (stepPost_sync rfl (fun _ => ⟨rfl, rfl⟩) rfl (fun _ => rfl) hqep
      { (hsync.mono_rem (Nat.le_succ rem)) with
        hlf := fun hp => hsync.hlf (hph hp)
        hhealed := hheal_none hepL
        htbl_eq := fun hp => by simp [tbl₂, hp]
        hbook_out := fun i hi =>
          let ⟨hb, hm, hl⟩ := hsync.hbook_out i hi
          ⟨hb, hm, fun hp => by simpa [tbl₂, hp] using hl (hph hp)⟩
        hbook_in := fun i hi =>
          let ⟨ss_i, hinv, hss1, hss2⟩ := hsync.hbook_in i hi
          ⟨ss_i, activeSessInv_to_phase_out hph (fun hp => by simp [tbl₂, hp]) hinv, hss1, hss2⟩ })
  | some s₁L =>
    rw [hepL, Option.map_some] at hep_sync
    rcases Option.map_eq_some_iff.mp hep_sync.symm with ⟨s₁M, hepM, herase1'⟩
    have herase1 : eraseSt s₁L = eraseSt s₁M := herase1'.symm
    simp only [hepM]
    have hdoom_eq : mo.policy.leakDoom esL.g s₁L = mo.policy.leakDoom esM.g s₁M :=
      eraseSt_leakDoom hsync.herase herase1 mo.policy
    by_cases hdoom : mo.policy.leakDoom esL.g s₁L = true
    · have hdoomM := hdoom_eq.symm.trans hdoom
      simp only [hdoom, hdoomM, ↓reduceIte, abortE, StateT.run_bind, StateT.run_modify,
        pure_bind, StateT.run_pure, simulateQ_pure]
      exact Coupled3.pure (Or.inl rfl)
    · simp only [Bool.not_eq_true] at hdoom
      have hdoomM := hdoom_eq.symm.trans hdoom
      simp only [hdoom, hdoomM, Bool.false_eq_true, ↓reduceIte]
      have hheal1 := hheal_some s₁L hepL hdoom
      have hs₁_stL := epMgmt_st_eq hepL
      have hs₁_stM := epMgmt_st_eq hepM
      have hs₁_winL := (epMgmt_win_eq_of_some hepL).trans hsync.hwinL
      have hs₁_winM := (epMgmt_win_eq_of_some hepM).trans hsync.hwinM
      have hs₁_bL := (epMgmt_b_eq_of_some hepL).trans hsync.hbL
      have hs₁_bM := (epMgmt_b_eq_of_some hepM).trans hsync.hbM
      have hs₁_trans := epMgmt_trans_eq_of_some hepL
      have hsafe_of_le : ∀ (hle : t ≤ s₁L.epoch P), phase1_out = true → s₁M.safeCh (2 + Δcka) P = true := by
        intro hle hp1
        rw [← eraseSt_safeCh herase1 (2 + Δcka) P]
        cases hs : s₁L.safeCh (2 + Δcka) P
        · have hhf := healedBy_false_of_not_safeCh_le s₁L (2 + Δcka) t P hle hs
          rw [hhf, hp1] at hheal1; cases hheal1
        · rfl
      have hbook_same : ∀ (stL' : VP (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt RootKey
            (pSS × Option ℕ) (pRS × Option ℕ))
          (hmono : (esL.g.st (Party.senderOf t)).tcur ≤ (Function.update esL.g.st P stL' (Party.senderOf t)).tcur)
          (hvS_not_some : ∀ ss sIdx, stL'.vS ≠ some (ss, some sIdx)),
          (∀ i, esM.h.sessions.length ≤ i →
            esM.h.book i = none ∧ tblM i = hInit (bs i) (.seed (ks i)) ∧
              (phase1_out = true → tbl₂ i = hInit (bs i) (.seed (ks i)))) ∧
          (∀ i, i < esM.h.sessions.length → ∃ ss_i, pASI phase1_out (ks i) ss_i
                (match (esL.g.st (Party.receiverOf t)).vR t with
                  | some (rs, some j) => if j = i then rs else fs.initReceiver (ks i)
                  | _ => fs.initReceiver (ks i))
                ((esM.h.book i).getD {}) (tblM i) (tbl₂ i) ∧
              ((Function.update esL.g.st P stL' (Party.senderOf t)).tcur < t → ss_i = fs.initSender (ks i)) ∧
              (∀ Q ss, (Function.update esL.g.st P stL' Q).vS = some (ss, some i) → ss_i = ss)) :=
        fun stL' hmono hvS_not_some =>
          ⟨fun i hi => let ⟨hb, hm, hl⟩ := hsync.hbook_out i hi
              ⟨hb, hm, fun hp => by simpa [tbl₂, hp] using hl (hph hp)⟩,
           fun i hi => by
              rcases hsync.hbook_in i hi with ⟨ss_i, hinv, hss1, hss2⟩
              refine ⟨ss_i, activeSessInv_to_phase_out hph (fun hp => by simp [tbl₂, hp]) hinv,
                fun hlt => hss1 (Nat.lt_of_le_of_lt hmono hlt), fun Q ss hQ_vS => ?_⟩
              by_cases hQP : Q = P
              · subst hQP; simp only [Function.update_self] at hQ_vS; exact absurd hQ_vS (hvS_not_some ss i)
              · rw [Function.update_of_ne hQP] at hQ_vS; exact hss2 Q ss hQ_vS⟩
      unfold vSend
      simp only [hs₁_stL, hs₁_stM, hsync.hidL P, hsync.hidM P, hsync.htcurM P, hsync.htcurL P,
        hsync.hγ P, hsync.hroot P]
      by_cases hsends : P.sendsIn (esL.g.epoch P + 1) = true
      · have hs₁_ep := epMgmt_sendsIn_true hsends hepL
        have hep'_eq : esL.g.epoch P + 1 = s₁L.epoch P := by rw [hs₁_ep, Function.update_self]
        have hs₁_ep_other : ∀ Q, Q ≠ P → s₁L.epoch Q = esL.g.epoch Q := fun Q hQ => by
          rw [hs₁_ep, Function.update_of_ne hQ]
        have hs₁_ep_mono : esL.g.epoch P ≤ s₁L.epoch P := by omega
        simp only [hsends, ↓reduceIte]
        rw [hooksSlotLocal_startSend_eq, hooksFSMulti_startSend_eq, hooksFSMulti_startSend_eq]
        simp only [StateT.run_bind, liftH_run, simulateQ_bind, bind_assoc]
        refine Coupled3.bind (sampleOptCoins_coupled3 (impl₀ := pImpl false)
            (impl₁ := pImpl phase1_out) ks r esL.h esM.h
            (fun _ => false, tblM) (fun _ => false, tbl₂)) ?_
        rintro ⟨coins, hL0⟩ ⟨⟨coinsM0, hM0⟩, s0⟩ ⟨⟨coinsM1, hM1⟩, s1⟩
          ⟨hcoins0, hcoins1, rfl, rfl, rfl, rfl, rfl⟩
        dsimp only at hcoins0 hcoins1; subst coinsM0 coinsM1
        dsimp only
        let cc := cka.send (esL.g.st P).γ coins
        let ep' := esL.g.epoch P + 1
        have hempty_arg : ep' = t → (tL.isSome && decide (t = mo.tH)) = true →
            esL.h.loc.sessions = [] := by
          intro hep_t htH
          have hPs := (sendsIn_iff_senderOf P t).mp (by simpa [ep', hep_t] using hsends)
          apply hsync.htH_empty htH; rw [← hPs, hsync.htcurL P]; omega
        refine Coupled3.eq
          (by rw [hooksSlotLocal_startSend_some_eq, StateT.run_bind, simulateQ_bind, bind_assoc])
          (by rw [hooksFSMulti_startSend_some_eq, StateT.run_bind, simulateQ_bind, StateT.run_bind, bind_assoc])
          (by rw [hooksFSMulti_startSend_some_eq, StateT.run_bind, simulateQ_bind, StateT.run_bind, bind_assoc]) ?_
        refine Coupled3.bind (root_regSessOpt_coupled (impl₀ := pImpl false)
            (impl₁ := pImpl phase1_out)
            (s₀ := (fun _ => false, tblM)) (s₁ := (fun _ => false, tbl₂))
            prng hsync.hookBookInv hempty_arg cc.2.2 (esL.g.st P).root) ?_
        rintro ⟨⟨σ', kL, idxL⟩, hL₁⟩ ⟨⟨⟨σM0, kM0, idxM0⟩, hM₁⟩, s₀_st⟩ ⟨⟨⟨σM1, kM1, idxM1⟩, hM₁'⟩, s₁_st⟩
          ⟨hhM1_eq, rfl, rfl, hbk', hcacheL_eq, hcacheM_eq, hbookM_eq, hlfM_eq, ⟨J, hsess_step⟩, hsplit⟩
        dsimp only at hhM1_eq; subst hM₁'
        have hsess_le : esM.h.sessions.length ≤ hM₁.sessions.length := by
          rcases hsess_step with h | h <;> rw [h] <;> simp
        by_cases hep_t : ep' = t
        · simp only [hep_t, ↓reduceIte] at hsplit
          dsimp only [ep'] at hep_t
          rcases hsplit with ⟨sIdx, σ_out, kM_out, hrL, hrM0, hrM1, hsIdx_lt⟩
          rcases hrL with ⟨rfl, rfl, rfl⟩; rcases hrM0 with ⟨rfl, rfl, rfl⟩; rcases hrM1 with ⟨rfl, rfl, rfl⟩
          have hPs := (sendsIn_iff_senderOf P t).mp (by simpa [hep_t] using hsends)
          have htcur_lt : (esL.g.st (Party.senderOf t)).tcur < t := by rw [← hPs, hsync.htcurL P]; omega
          have hs₁_ep_t : s₁L.epoch P = t := hep'_eq.symm.trans hep_t
          have ⟨hbook_out1, hbook_in1⟩ := hbook_after_reg_at_t hsync htcur_lt hbookM_eq hsess_le
          let hL₂ : LocalHSt Pt :=
            { hL₁ with loc := { hL₁.loc with cache := Function.update hL₁.loc.cache t (some (cc.2.1, σ', ks sIdx, some sIdx)) } }
          let hM₂ : MultiHSt Pt :=
            { hM₁ with cache := Function.update hM₁.cache t (some (cc.2.1, σ', kM0, some sIdx)) }
          let hdr : Header Pt := (t, some cc.2.1)
          rcases fsSend_inr (Dh := Dh) (encPt := encPt) (t := t) (tL := tL)
              hph hℓ s₁M P t sIdx (hsafe_of_le (by omega)) hM₂ tblM tblL
              (hbook_in1 sIdx hsIdx_lt) hdr m hshort with
            ⟨bk_sIdx, sM', sL', hsL_eq, hfsM0_eval, hfsM1_eval, hinv_after⟩
          let o := fs.send (fs.initSender (ks sIdx)) hdr m
          let stL' : SlotVP Pt :=
            { esL.g.st P with tcur := t, γ := cc.1, curCkaMsg := some cc.2.1, root := σ', vS := some (o.1, some sIdx) }
          let stM' : MultiVP Pt :=
            { esM.g.st P with tcur := t, γ := cc.1, curCkaMsg := some cc.2.1, root := σ', vS := some (.inr sIdx) }
          let hM' := { hM₂ with book := Function.update hM₂.book sIdx (some bk_sIdx) }
          refine Coupled3.eq (mL' := Pure.pure (some (hdr, o.2),
              { esL with g := s₁L.record (2 + Δcka) P stL' ⟨⟨P, s₁L.epoch P, s₁L.idx P + 1⟩, m, (hdr, o.2)⟩ false, h := hL₂ }))
            (m₁' := Pure.pure ((some (hdr, o.2),
              { esM with g := s₁M.record (2 + Δcka) P stM' ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, (hdr, o.2)⟩ false, h := hM' }),
              (fun _ => false, Function.update tblM sIdx sM')))
            (m₂' := Pure.pure ((some (hdr, o.2),
              { esM with g := s₁M.record (2 + Δcka) P stM' ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, (hdr, o.2)⟩ false, h := hM' }),
              (fun _ => false, Function.update tbl₂ sIdx sL')))
            (by dsimp only [PaperHkL, hooksSlotLocal]
                simp [hep_t, StateT.run_modify, simulateQ_pure, hsync.hidL P, hL₂, hdr, o, stL', cc, cka, fs])
            ?_ ?_
            (Coupled3.pure (stepPost_sync rfl (fun _ => ⟨rfl, rfl⟩) rfl (fun _ => rfl)
              (epochQepInv_record (g := s₁L) _ _ _ _ (epochQepInv_epMgmt hqep hepL))
              (syncPaperMulti_after_record (stL' := stL') (stM' := stM') (hL' := hL₂) (hM' := hM')
                hsync herase1 hs₁_stL hs₁_stM hs₁_winL hs₁_winM
                hs₁_bL hs₁_bM hs₁_trans hs₁_ep_other hs₁_ep_mono
                hs₁_ep_t.symm ⟨hsync.hidL P, hsync.hidM P⟩ ⟨hs₁_ep_t.symm, hs₁_ep_t.symm⟩
                rfl rfl rfl ⟨rfl, rfl⟩ ⟨rfl, hsIdx_lt, hPs, Nat.le_refl t⟩ hsess_le
                (fun hp => by dsimp [hM', hM₂]; rw [hlfM_eq]; exact hsync.hlf (hph hp))
                (fun hp => by rw [hheal1, hp]) (fun hp => by simp [tbl₂, hp, hsL_eq hp])
                ⟨hbk'.hsess, hbk'.hnodup, hbk'.hlen, hbk'.hused, hbk'.htblL_lk, hbk'.htblM_lk⟩
                (fun _ hlt => by subst hPs; simp [stL'] at hlt)
                (fun ep hne => by dsimp only [hL₂, hM₂, hM']; rw [Function.update_of_ne hne, Function.update_of_ne hne, hcacheL_eq, hcacheM_eq]; exact hsync.hcache_ne ep hne)
                (fun hlt => by subst hPs; simp [stL'] at hlt)
                (by dsimp only [hL₂, hM₂, hM']; rw [Function.update_self, Function.update_self]; exact ⟨sIdx, kM0, rfl, rfl, hsIdx_lt, rfl⟩)
                (fun i hi => by
                  have hne : i ≠ sIdx := by dsimp [hM', hM₂] at hi; omega
                  rcases hbook_out1 i hi with ⟨hb, hm, hl⟩
                  exact ⟨by dsimp [hM', hM₂]; rw [Function.update_of_ne hne]; exact hb,
                         by rw [Function.update_of_ne hne]; exact hm,
                         fun hp => by rw [Function.update_of_ne hne]; simpa [tbl₂, hp] using hl (hph hp)⟩)
                (fun i hi => by
                  by_cases hi_eq : i = sIdx
                  · subst hi_eq
                    refine ⟨o.1, (by dsimp [hM', hM₂]; rw [Function.update_self, Function.update_self, Function.update_self]; exact hinv_after),
                      (fun hlt => by subst hPs; simp [stL'] at hlt), fun Q ss hQ_vS => ?_⟩
                    by_cases hQP : Q = P
                    · subst hQP; simp [stL'] at hQ_vS; exact hQ_vS
                    · rw [Function.update_of_ne hQP] at hQ_vS; have hv := hsync.hvS Q; rw [hQ_vS] at hv
                      rcases hv with ⟨_, _, hQs, hle⟩; subst hQs; omega
                  · refine ⟨fs.initSender (ks i),
                      (by dsimp [hM', hM₂]; rw [Function.update_of_ne hi_eq, Function.update_of_ne hi_eq, Function.update_of_ne hi_eq]
                          exact activeSessInv_to_phase_out hph (fun hp => by simp [tbl₂, hp]) (hbook_in1 i hi)),
                      (fun _ => rfl), fun Q ss hQ_vS => ?_⟩
                    by_cases hQP : Q = P
                    · subst hQP; simp [stL'] at hQ_vS; exact absurd hQ_vS.2.symm hi_eq
                    · rw [Function.update_of_ne hQP] at hQ_vS; have hv := hsync.hvS Q; rw [hQ_vS] at hv
                      rcases hv with ⟨_, _, hQs, hle⟩; subst hQs; omega))))
          all_goals
            simp only [hep_t, pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure,
              simulateQ_bind, simulateQ_pure, bind_assoc]
            first | (dsimp only [hdr, hM₂, cc, cka] at hfsM0_eval; rw [hfsM0_eval]) | (dsimp only [hdr, hM₂, cc, cka] at hfsM1_eval; rw [hfsM1_eval])
            dsimp only [fs, hM', hM₂, stM', hdr, o, cc, cka, tbl₂]
            simp [StateT.run_modify, StateT.run_pure, simulateQ_pure, hsync.hidM P]
        · simp only [hep_t, ↓reduceIte] at hsplit
          rcases hsplit with ⟨σ_out, k_out, hrL, hrM0, hrM1, rfl, rfl⟩
          rcases hrL with ⟨rfl, rfl, rfl⟩; rcases hrM0 with ⟨rfl, rfl, rfl⟩; rcases hrM1 with ⟨rfl, rfl, rfl⟩
          let hL₂ : LocalHSt Pt :=
            { esL.h with loc := { esL.h.loc with cache := Function.update esL.h.loc.cache ep' (some (cc.2.1, σ', kL, none)) } }
          let hM₂ : MultiHSt Pt :=
            { esM.h with cache := Function.update esM.h.cache ep' (some (cc.2.1, σ', kL, none)) }
          let hdr : Header Pt := (ep', some cc.2.1)
          let o := fs.send (fs.initSender kL) hdr m
          let stL' : SlotVP Pt :=
            { esL.g.st P with tcur := ep', γ := cc.1, curCkaMsg := some cc.2.1, root := σ', vS := some (o.1, none) }
          let stM' : MultiVP Pt :=
            { esM.g.st P with tcur := ep', γ := cc.1, curCkaMsg := some cc.2.1, root := σ', vS := some (.inl o.1) }
          have htcur_mono_s : (esL.g.st (Party.senderOf t)).tcur ≤
              (Function.update esL.g.st P stL' (Party.senderOf t)).tcur := by
            by_cases hPs : Party.senderOf t = P
            · subst hPs; simp only [Function.update_self, stL', ep', hsync.htcurL]; exact Nat.le_succ _
            · simp [Function.update_of_ne hPs]
          have ⟨hb_out, hb_in⟩ := hbook_same stL' htcur_mono_s (fun _ _ h => by simp [stL'] at h)
          refine Coupled3.eq (mL' := Pure.pure (some (hdr, o.2),
              { esL with g := s₁L.record (2 + Δcka) P stL' ⟨⟨P, s₁L.epoch P, s₁L.idx P + 1⟩, m, (hdr, o.2)⟩ false, h := hL₂ }))
            (m₁' := Pure.pure ((some (hdr, o.2),
              { esM with g := s₁M.record (2 + Δcka) P stM' ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, (hdr, o.2)⟩ false, h := hM₂ }), (fun _ => false, tblM)))
            (m₂' := Pure.pure ((some (hdr, o.2),
              { esM with g := s₁M.record (2 + Δcka) P stM' ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, (hdr, o.2)⟩ false, h := hM₂ }), (fun _ => false, tbl₂)))
            (by dsimp only [PaperHkL, hooksSlotLocal, hL₂, hdr, o, stL', ep', cc, cka, fs]
                simp [StateT.run_modify, simulateQ_pure, hsync.hidL P])
            ?_ ?_
            (Coupled3.pure (stepPost_sync rfl (fun _ => ⟨rfl, rfl⟩) rfl (fun _ => rfl)
              (epochQepInv_record (g := s₁L) _ _ _ _ (epochQepInv_epMgmt hqep hepL))
              (syncPaperMulti_after_record (stL' := stL') (stM' := stM') (hL' := hL₂) (hM' := hM₂)
                hsync herase1 hs₁_stL hs₁_stM hs₁_winL hs₁_winM
                hs₁_bL hs₁_bM hs₁_trans hs₁_ep_other hs₁_ep_mono hep'_eq ⟨hsync.hidL P, hsync.hidM P⟩ ⟨hep'_eq, hep'_eq⟩
                rfl rfl rfl ⟨rfl, rfl⟩ rfl (Nat.le_refl _)
                (fun hp => hsync.hlf (hph hp)) (fun hp => by rw [hheal1, hp]) (fun hp => by simp [tbl₂, hp])
                ⟨hbk'.hsess, hbk'.hnodup, hbk'.hlen, hbk'.hused, hbk'.htblL_lk, hbk'.htblM_lk⟩
                (fun htH hlt => hsync.htH_empty htH (Nat.lt_of_le_of_lt htcur_mono_s hlt))
                (fun ep hne => by
                  dsimp only [hL₂, hM₂]; by_cases he : ep = ep'
                  · subst he; simp
                  · rw [Function.update_of_ne he, Function.update_of_ne he]; exact hsync.hcache_ne ep hne)
                (fun hlt => by
                  dsimp only [hL₂, hM₂]; rw [Function.update_of_ne (Ne.symm hep_t), Function.update_of_ne (Ne.symm hep_t)]
                  exact hsync.hcache_lt (Nat.lt_of_le_of_lt htcur_mono_s hlt))
                (by dsimp only [hL₂, hM₂]; rw [Function.update_of_ne (Ne.symm hep_t), Function.update_of_ne (Ne.symm hep_t)]
                    exact hsync.hcache_eq) hb_out hb_in)))
          all_goals
            dsimp only [PaperHkM, hooksFSMulti, hM₂, hdr, o, stM', ep', cc, cka, fs]
            simp [StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, hsync.hidM P]
      · simp only [Bool.not_eq_true] at hsends
        have hs₁L_eq := epMgmt_sendsIn_false hsends hepL
        have hs₁M_eq : s₁M = esM.g := epMgmt_sendsIn_false (by
          have heq_ep : esM.g.epoch P = esL.g.epoch P := congrFun (congrArg GameState.epoch hsync.herase.symm) P
          rw [heq_ep]; exact hsends) hepM
        subst hs₁L_eq hs₁M_eq
        simp only [hsends, Bool.false_eq_true, ↓reduceIte, pure_bind]
        have hvS_sync := hsync.hvS P
        let hdr : Header Pt := ((esL.g.st P).tcur, (esL.g.st P).curCkaMsg)
        have hhdrM : ((esM.g.st P).tcur, (esM.g.st P).curCkaMsg) = hdr := by simp [hdr, hsync.htcurM P, hsync.hckaMsg P]
        cases hvSL : (esL.g.st P).vS with
        | none =>
          rw [hvSL] at hvS_sync
          let ct : Header Pt × pCt := (hdr, default)
          have ⟨hb_out, hb_in⟩ := hbook_same (esL.g.st P) (by simp [Function.update_eq_self]) (fun _ _ h => by rw [hvSL] at h; cases h)
          refine Coupled3.eq
            (mL' := Pure.pure (some ct, { esL with g := esL.g.record (2 + Δcka) P (esL.g.st P) ⟨⟨P, esL.g.epoch P, esL.g.idx P + 1⟩, m, ct⟩ false }))
            (m₁' := Pure.pure ((some ct, { esM with g := esM.g.record (2 + Δcka) P (esM.g.st P) ⟨⟨P, esM.g.epoch P, esM.g.idx P + 1⟩, m, ct⟩ false }), (fun _ => false, tblM)))
            (m₂' := Pure.pure ((some ct, { esM with g := esM.g.record (2 + Δcka) P (esM.g.st P) ⟨⟨P, esM.g.epoch P, esM.g.idx P + 1⟩, m, ct⟩ false }), (fun _ => false, tbl₂)))
            (by simp [liftH_run, hvSL, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, hdr, ct])
            ?_ ?_
            (Coupled3.pure (stepPost_sync rfl (fun _ => ⟨rfl, rfl⟩) rfl (fun _ => rfl)
              (epochQepInv_record (g := esL.g) _ _ _ _ hqep)
              (syncPaperMulti_after_record hsync hsync.herase rfl rfl hsync.hwinL hsync.hwinM
                hsync.hbL hsync.hbM rfl (fun _ _ => rfl) (Nat.le_refl _) (hsync.htcurL P) ⟨hsync.hidL P, hsync.hidM P⟩
                ⟨hsync.htcurL P, (hsync.htcurM P).trans (hsync.htcurL P)⟩ (hsync.hγ P) (hsync.hroot P) (hsync.hckaMsg P)
                ⟨rfl, rfl⟩ (by rw [hvSL]; exact hvS_sync) (Nat.le_refl _)
                (fun hp => hsync.hlf (hph hp)) (fun hp => by rw [hheal1, hp]) (fun hp => by simp [tbl₂, hp])
                (let hbk0 := hsync.hookBookInv.mono_rem (Nat.le_succ rem); ⟨hbk0.hsess, hbk0.hnodup, hbk0.hlen, hbk0.hused, hbk0.htblL_lk, hbk0.htblM_lk⟩)
                (by simpa [Function.update_eq_self] using hsync.htH_empty)
                hsync.hcache_ne (by simpa [Function.update_eq_self] using hsync.hcache_lt) hsync.hcache_eq hb_out hb_in)))
          all_goals simp [liftH_run, hvS_sync, hhdrM, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, ct]
        | some so =>
          rcases so with ⟨ss, (_ | sIdx)⟩
          · rw [hvSL] at hvS_sync
            let o := fs.send ss hdr m
            let stL' := { esL.g.st P with vS := some (o.1, (none : Option ℕ)) }
            let stM' := { esM.g.st P with vS := some (Sum.inl o.1 : pSS ⊕ ℕ) }
            have htcur_same : (Function.update esL.g.st P stL' (Party.senderOf t)).tcur = (esL.g.st (Party.senderOf t)).tcur := by
              by_cases hPs : Party.senderOf t = P <;> [subst hPs; skip] <;> simp [stL', *]
            have ⟨hb_out, hb_in⟩ := hbook_same stL' (by omega) (fun _ _ h => by simp [stL'] at h)
            refine Coupled3.eq
              (mL' := Pure.pure (some (hdr, o.2), { esL with g := esL.g.record (2 + Δcka) P stL' ⟨⟨P, esL.g.epoch P, esL.g.idx P + 1⟩, m, (hdr, o.2)⟩ false }))
              (m₁' := Pure.pure ((some (hdr, o.2), { esM with g := esM.g.record (2 + Δcka) P stM' ⟨⟨P, esM.g.epoch P, esM.g.idx P + 1⟩, m, (hdr, o.2)⟩ false }), (fun _ => false, tblM)))
              (m₂' := Pure.pure ((some (hdr, o.2), { esM with g := esM.g.record (2 + Δcka) P stM' ⟨⟨P, esM.g.epoch P, esM.g.idx P + 1⟩, m, (hdr, o.2)⟩ false }), (fun _ => false, tbl₂)))
              (by dsimp only [PaperHkL, hooksSlotLocal]; simp [liftH_run, hvSL, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, hdr, o, stL', fs])
              ?_ ?_
              (Coupled3.pure (stepPost_sync rfl (fun _ => ⟨rfl, rfl⟩) rfl (fun _ => rfl)
                (epochQepInv_record (g := esL.g) _ _ _ _ hqep)
                (syncPaperMulti_after_record (stL' := stL') (stM' := stM') (hL' := esL.h) (hM' := esM.h)
                  hsync hsync.herase rfl rfl hsync.hwinL hsync.hwinM
                  hsync.hbL hsync.hbM rfl (fun _ _ => rfl) (Nat.le_refl _) (hsync.htcurL P) ⟨hsync.hidL P, hsync.hidM P⟩
                  ⟨hsync.htcurL P, (hsync.htcurM P).trans (hsync.htcurL P)⟩ (hsync.hγ P) (hsync.hroot P) (hsync.hckaMsg P)
                  ⟨rfl, rfl⟩ rfl (Nat.le_refl _)
                  (fun hp => hsync.hlf (hph hp)) (fun hp => by rw [hheal1, hp]) (fun hp => by simp [tbl₂, hp])
                  (let hbk0 := hsync.hookBookInv.mono_rem (Nat.le_succ rem); ⟨hbk0.hsess, hbk0.hnodup, hbk0.hlen, hbk0.hused, hbk0.htblL_lk, hbk0.htblM_lk⟩)
                  (fun htH hlt => hsync.htH_empty htH (htcur_same ▸ hlt))
                  hsync.hcache_ne (fun hlt => hsync.hcache_lt (htcur_same ▸ hlt)) hsync.hcache_eq hb_out hb_in)))
            all_goals (dsimp only [PaperHkM, hooksFSMulti]; simp [liftH_run, hvS_sync, hhdrM, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, o, stM', fs])
          · rw [hvSL] at hvS_sync
            rcases hvS_sync with ⟨hvSM, hsIdx_lt, hPs, hle_t⟩
            rcases hsync.hbook_in sIdx hsIdx_lt with ⟨ss_sIdx, hinv_sIdx, hss1, hss2⟩
            have hss_eq : ss_sIdx = ss := hss2 P ss hvSL; subst hss_eq
            rcases fsSend_inr (Dh := Dh) (encPt := encPt) (t := t) (tL := tL)
                hph hℓ esM.g P (esM.g.st P).tcur sIdx
                (hsafe_of_le (by rw [← hsync.htcurL P]; exact hle_t)) esM.h tblM tblL hinv_sIdx hdr m hshort with
              ⟨bk_sIdx, sM', sL', hsL_eq, hfsM0_eval, hfsM1_eval, hinv_after⟩
            let o := fs.send ss_sIdx hdr m
            let stL' := { esL.g.st P with vS := some (o.1, some sIdx) }
            let stM' := { esM.g.st P with vS := some (Sum.inr sIdx : pSS ⊕ ℕ) }
            let hM' := { esM.h with book := Function.update esM.h.book sIdx (some bk_sIdx) }
            have htcur_same : (Function.update esL.g.st P stL' (Party.senderOf t)).tcur =
                (esL.g.st (Party.senderOf t)).tcur := by
              by_cases hPs' : Party.senderOf t = P <;> [subst hPs'; skip] <;> simp [stL', *]
            refine Coupled3.eq (mL' := Pure.pure (some (hdr, o.2),
                { esL with g := esL.g.record (2 + Δcka) P stL' ⟨⟨P, esL.g.epoch P, esL.g.idx P + 1⟩, m, (hdr, o.2)⟩ false }))
              (m₁' := Pure.pure ((some (hdr, o.2),
                { esM with g := esM.g.record (2 + Δcka) P stM' ⟨⟨P, esM.g.epoch P, esM.g.idx P + 1⟩, m, (hdr, o.2)⟩ false, h := hM' }),
                (fun _ => false, Function.update tblM sIdx sM')))
              (m₂' := Pure.pure ((some (hdr, o.2),
                { esM with g := esM.g.record (2 + Δcka) P stM' ⟨⟨P, esM.g.epoch P, esM.g.idx P + 1⟩, m, (hdr, o.2)⟩ false, h := hM' }),
                (fun _ => false, Function.update tbl₂ sIdx sL')))
              (by dsimp only [PaperHkL, hooksSlotLocal]
                  simp [liftH_run, hvSL, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, hdr, o, stL', fs])
              ?_ ?_
              (Coupled3.pure (stepPost_sync rfl (fun _ => ⟨rfl, rfl⟩) rfl (fun _ => rfl)
                (epochQepInv_record (g := esL.g) _ _ _ _ hqep)
                (syncPaperMulti_after_record (stL' := stL') (stM' := stM') (hL' := esL.h) (hM' := hM')
                  hsync hsync.herase rfl rfl hsync.hwinL hsync.hwinM
                  hsync.hbL hsync.hbM rfl (fun _ _ => rfl) (Nat.le_refl _) (hsync.htcurL P) ⟨hsync.hidL P, hsync.hidM P⟩
                  ⟨hsync.htcurL P, (hsync.htcurM P).trans (hsync.htcurL P)⟩
                  (hsync.hγ P) (hsync.hroot P) (hsync.hckaMsg P) ⟨rfl, rfl⟩ ⟨rfl, hsIdx_lt, hPs, hle_t⟩ (Nat.le_refl _)
                  (fun hp => hsync.hlf (hph hp)) (fun hp => by rw [hheal1, hp]) (fun hp => by simp [tbl₂, hp, hsL_eq hp])
                  (let hbk0 := hsync.hookBookInv.mono_rem (Nat.le_succ rem); ⟨hbk0.hsess, hbk0.hnodup, hbk0.hlen, hbk0.hused, hbk0.htblL_lk, hbk0.htblM_lk⟩)
                  (fun htH hlt => hsync.htH_empty htH (htcur_same ▸ hlt))
                  hsync.hcache_ne (fun hlt => hsync.hcache_lt (htcur_same ▸ hlt)) hsync.hcache_eq
                  (fun i hi => by
                    have hne : i ≠ sIdx := by dsimp [hM'] at hi; omega
                    rcases hsync.hbook_out i hi with ⟨hb, hm, hl⟩
                    exact ⟨by dsimp [hM']; rw [Function.update_of_ne hne]; exact hb,
                           by rw [Function.update_of_ne hne]; exact hm,
                           fun hp => by rw [Function.update_of_ne hne]; simpa [tbl₂, hp] using hl (hph hp)⟩)
                  (fun i hi => by
                    by_cases hi_eq : i = sIdx
                    · subst hi_eq
                      refine ⟨o.1, (by dsimp [hM']; rw [Function.update_self, Function.update_self, Function.update_self]; exact hinv_after),
                        (fun hlt => by rw [htcur_same, ← hPs] at hlt; omega), fun Q ss' hQ_vS => ?_⟩
                      by_cases hQP : Q = P
                      · subst hQP; simp [stL'] at hQ_vS; exact hQ_vS
                      · rw [Function.update_of_ne hQP] at hQ_vS; have hv := hsync.hvS Q; rw [hQ_vS] at hv
                        rcases hv with ⟨_, _, hQs, _⟩; exact absurd (hQs.trans hPs.symm) hQP
                    · rcases hsync.hbook_in i hi with ⟨ss_i, hinv_i, hss1_i, hss2_i⟩
                      refine ⟨ss_i,
                        (by dsimp [hM']; rw [Function.update_of_ne hi_eq, Function.update_of_ne hi_eq, Function.update_of_ne hi_eq]
                            exact activeSessInv_to_phase_out hph (fun hp => by simp [tbl₂, hp]) hinv_i),
                        fun hlt => hss1_i (htcur_same ▸ hlt), fun Q ss' hQ_vS => ?_⟩
                      by_cases hQP : Q = P
                      · subst hQP; simp [stL'] at hQ_vS; exact absurd hQ_vS.2.symm hi_eq
                      · rw [Function.update_of_ne hQP] at hQ_vS; exact hss2_i Q ss' hQ_vS))))
            all_goals
              simp only [liftH_run, hvSM, hhdrM, StateT.run_bind, StateT.run_pure, pure_bind,
                simulateQ_bind, simulateQ_pure, bind_assoc]
              first | (dsimp only [hdr] at hfsM0_eval; rw [hfsM0_eval]) | (dsimp only [hdr] at hfsM1_eval; rw [hfsM1_eval])
              dsimp only [fs, hM', stM', hdr, o, tbl₂]
              simp [StateT.run_modify, StateT.run_pure, simulateQ_pure, hsync.hidM P]

private theorem transmitE_coupled {phase1 : Bool} {rem : ℕ} (hℓ : ℓ < 10 ^ 6)
    (qry : Party × (pMsg) × Option (BitVec 256)) (hshort : qry.2.1.1.shortB = true)
    {esL : SlotES Pt ℓ} {esM : MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hqep : EpochQepInv qep esL.g) (hheal : healedBy esL.g.tL (2 + Δcka) t = phase1)
    (hsync : SPM phase1 (rem + 1) esL esM tblM tblL) :
    let mo : Mode := ⟨true, tL, t⟩
    Coupled3 (SPP phase1 rem) (simulateQ (pKS)
        ((transmitE (pHkL) (2 + Δcka) qep mo.policy qry).run esL))
      ((simulateQ (pubFsMultiImpl (pImpl false))
        ((transmitE (pHkM false) (2 + Δcka) qep mo.policy qry).run esM)).run
        (fun _ => false, tblM))
      ((simulateQ (pubFsMultiImpl (pImpl phase1))
        ((transmitE (pHkM phase1) (2 + Δcka) qep mo.policy qry).run esM)).run
        (fun _ => false, tblL)) := by
  cases phase1
  · rw [hsync.htbl_eq rfl]
    exact transmitE_coupled_phase (phase1_out := false) (fun h => Bool.noConfusion h) hℓ qry hshort hqep hsync
      (fun _ _ => hheal) (fun s₁L hep _ => healedBy_epMgmt_false esL.g s₁L (2 + Δcka) qep qry.1 qry.2.2.isSome t hep hheal)
  · by_cases htrans : ∃ s₁L, esL.g.epMgmt (2 + Δcka) qep qry.1 qry.2.2.isSome = some s₁L ∧
        (⟨true, tL, t⟩ : Mode).policy.leakDoom esL.g s₁L = false ∧
        healedBy s₁L.tL (2 + Δcka) t = false
    · rcases htrans with ⟨s₁L, hep, hdoom, hhf⟩
      exact (transmitE_coupled_phase (phase1_out := false) (fun h => Bool.noConfusion h) hℓ qry hshort hqep hsync
        (fun hn _ => by rw [hep] at hn; cases hn)
        (fun s₁L' hep' _ => by rw [hep] at hep'; injection hep' with heq; subst heq; exact hhf)).phase2_to_phase1
    · refine transmitE_coupled_phase (phase1_out := true) id hℓ qry hshort hqep hsync
        (fun _ h => Bool.noConfusion h) ?_
      intro s₁L hep hdoom
      cases hh : healedBy s₁L.tL (2 + Δcka) t
      · exact absurd ⟨s₁L, hep, hdoom, hh⟩ htrans
      · rfl

private def VRecvPost (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (ℓ : ℕ)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (Δcka qep M_sess t : ℕ) (tL : Option ℕ)
    (ks : ℕ → BitVec 256) (bs : ℕ → Bool) (phase1 : Bool) (rem : ℕ)
    (P : Party) (ep : ℕ) (esL : SlotES Pt ℓ) (esM : MultiES Pt ℓ)
    (rL : Option (Option (SlotVP Pt × ℕ × ℕ × (LibsignalMsgPublicPart × Plain ℓ))) × LocalHSt Pt)
    (r₀ r₁ : (Option (Option (MultiVP Pt × ℕ × ℕ × (LibsignalMsgPublicPart × Plain ℓ))) × MultiHSt Pt) ×
      ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))) : Prop :=
  rL.1 = none ∨
  (phase1 = true ∧ r₁.1.1 = none ∧ r₁.1.2.lfWin = true) ∨
  (rL.1 = some none ∧ r₀.1.1 = some none ∧ r₁.1.1 = some none ∧ r₁.1.2 = r₀.1.2 ∧
    ∃ tblM' tblL', r₀.2 = (fun _ => false, tblM') ∧ r₁.2 = (fun _ => false, tblL') ∧
      SyncPaperMulti C Dh ℓ encPt encT idOf Δcka M_sess t tL ks bs phase1 rem
        { esL with h := rL.2 } { esM with h := r₀.1.2 } tblM' tblL') ∨
  (∃ stL' stM' i' m' tblM' tblL', rL.1 = some (some (stL', ep, i', m')) ∧
    r₀.1.1 = some (some (stM', ep, i', m')) ∧
    r₁.1.1 = some (some (stM', ep, i', m')) ∧
    r₁.1.2 = r₀.1.2 ∧
    r₀.2 = (fun _ => false, tblM') ∧ r₁.2 = (fun _ => false, tblL') ∧
    P.sendsIn ep = false ∧ ep ≤ qep + 1 ∧
    (∀ pos : Pos, pos.epoch = ep → SyncPaperMulti C Dh ℓ encPt encT idOf Δcka M_sess t tL ks bs phase1 rem
        { esL with g := esL.g.accept P stL' pos, h := rL.2 }
        { esM with g := esM.g.accept P stM' pos, h := r₀.1.2 } tblM' tblL') ∧
    (ep ≠ t → SyncPaperMulti C Dh ℓ encPt encT idOf Δcka M_sess t tL ks bs phase1 rem
        { esL with h := rL.2 } { esM with h := r₀.1.2 } tblM' tblL'))

private theorem vRecv_coupled {phase1 : Bool} {rem : ℕ}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6) (P : Party) (c : Fig8C Pt)
    (recL recM : Option (Record (pMsg) (Fig8C Pt)))
    {esL : SlotES Pt ℓ} {esM : MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hqep : EpochQepInv qep esL.g) (hheal : healedBy esL.g.tL (2 + Δcka) t = phase1)
    (hsync : SPM phase1 (rem + 1) esL esM tblM tblL) :
    Coupled3 (VRecvPost C Dh ℓ encPt encT idOf Δcka qep M_sess t tL ks bs phase1 rem P c.1.1 esL esM)
      (simulateQ (pKS) ((vRecv (pHkL) esL.g P (esL.g.st P) c recL).run esL.h))
      ((simulateQ (pubFsMultiImpl (pImpl false))
        ((vRecv (pHkM false) esM.g P (esM.g.st P) c recM).run esM.h)).run
        (fun _ => false, tblM))
      ((simulateQ (pubFsMultiImpl (pImpl phase1))
        ((vRecv (pHkM phase1) esM.g P (esM.g.st P) c recM).run esM.h)).run
        (fun _ => false, tblL)) := by
  let fs := pFS
  let mo : Mode := ⟨true, tL, t⟩
  have hheal_M : healedBy esM.g.tL (2 + Δcka) t = phase1 := by
    rw [← eraseSt_tL hsync.herase]; exact hheal
  by_cases hgL : ((esL.g.st P).id.sendsIn c.1.1 || decide ((esL.g.st P).tcur + 1 < c.1.1)) = true
  · have hgM : ((esM.g.st P).id.sendsIn c.1.1 || decide ((esM.g.st P).tcur + 1 < c.1.1)) = true := by
      simpa [hsync.hidL P, hsync.hidM P, hsync.htcurM P] using hgL
    rw [vRecv_guard_true_run _ _ _ _ _ _ _ hgL, vRecv_guard_true_run _ _ _ _ _ _ _ hgM,
        vRecv_guard_true_run _ _ _ _ _ _ _ hgM]
    simp only [simulateQ_pure, StateT.run_pure]
    exact Coupled3.pure (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, tblM, tblL, rfl, rfl,
      hsync.mono_rem (Nat.le_succ rem)⟩)))
  · simp only [Bool.not_eq_true] at hgL
    have hgM : ((esM.g.st P).id.sendsIn c.1.1 || decide ((esM.g.st P).tcur + 1 < c.1.1)) = false := by
      simpa [hsync.hidL P, hsync.hidM P, hsync.htcurM P] using hgL
    have ⟨hsends_id, hnot_lt⟩ := Bool.or_eq_false_iff.mp hgL
    have hsends_f : P.sendsIn c.1.1 = false := by rwa [hsync.hidL P] at hsends_id
    have hle_tcur : c.1.1 ≤ (esL.g.st P).tcur + 1 := by simp only [decide_eq_false_iff_not] at hnot_lt; omega
    have hle_qep : c.1.1 ≤ qep + 1 := epochQepInv_vRecv_le hqep hsends_f (by rwa [hsync.htcurL P] at hle_tcur)
    have hcont_at_t : ∀ (hep_t : c.1.1 = t) (hPr : P = Party.receiverOf t)
        (rsLoc : pRS) (sIdx : ℕ)
        (sL' : SlotVP Pt) (sM' : MultiVP Pt)
        (hid' : sL'.id = P ∧ sM'.id = P)
        (htcur' : sL'.tcur = max (esL.g.st P).tcur c.1.1 ∧ sM'.tcur = sL'.tcur)
        (hγ' : sM'.γ = sL'.γ) (hroot' : sM'.root = sL'.root) (hcka' : sM'.curCkaMsg = sL'.curCkaMsg)
        (hvS' : sL'.vS = (esL.g.st P).vS ∧ sM'.vS = (esM.g.st P).vS)
        (hvR' : sL'.vR = (esL.g.st P).vR ∧ sM'.vR = (esM.g.st P).vR)
        (hL₁ : LocalHSt Pt) (hM₁ : MultiHSt Pt) (hbk1 : HookBookInv M_sess t tL ks rem hL₁ hM₁)
        (hcacheL1 : hL₁.loc.cache = esL.h.loc.cache) (hcacheM1 : hM₁.cache = esM.h.cache)
        (hlfM1 : hM₁.lfWin = esM.h.lfWin)
        (hsess_le1 : esM.h.sessions.length ≤ hM₁.sessions.length)
        (htH_sess1 : (tL.isSome && decide (t = mo.tH)) = true → hM₁.sessions = esM.h.sessions)
        (hsIdx_lt : sIdx < hM₁.sessions.length)
        (hbook_out1 : ∀ i, hM₁.sessions.length ≤ i →
          hM₁.book i = none ∧ tblM i = hInit (bs i) (.seed (ks i)) ∧
            (phase1 = true → tblL i = hInit (bs i) (.seed (ks i))))
        (hbook_in1 : ∀ i, i < hM₁.sessions.length → ∃ ssLoc, pASI phase1 (ks i) ssLoc
              (match (esL.g.st (Party.receiverOf t)).vR t with
                | some (rs, some j) => if j = i then rs else fs.initReceiver (ks i)
                | _ => fs.initReceiver (ks i))
              ((hM₁.book i).getD {}) (tblM i) (tblL i) ∧
            ((esL.g.st (Party.senderOf t)).tcur < t → ssLoc = fs.initSender (ks i)) ∧
            (∀ Q ss, (esL.g.st Q).vS = some (ss, some i) → ssLoc = ss))
        (ssLoc : pSS)
        (hinv1 : pASI phase1 (ks sIdx) ssLoc rsLoc
          ((hM₁.book sIdx).getD {}) (tblM sIdx) (tblL sIdx))
        (hss1 : (esL.g.st (Party.senderOf t)).tcur < t → ssLoc = fs.initSender (ks sIdx))
        (hss2 : ∀ Q ss, (esL.g.st Q).vS = some (ss, some sIdx) → ssLoc = ss)
        (hbi_ne_vR : ∀ i, i < hM₁.sessions.length → i ≠ sIdx →
          (match (esL.g.st (Party.receiverOf t)).vR t with
          | some (rs, some j) => if j = i then rs else fs.initReceiver (ks i)
          | _ => fs.initReceiver (ks i)) = fs.initReceiver (ks i))
        (hcur_eq : (match (esL.g.st (Party.receiverOf t)).vR t with
          | some (rs, some j) => if j = sIdx then rs else fs.initReceiver (ks sIdx)
          | _ => fs.initReceiver (ks sIdx)) = rsLoc),
        Coupled3 (VRecvPost C Dh ℓ encPt encT idOf Δcka qep M_sess t tL ks bs phase1 rem P c.1.1 esL esM)
          (simulateQ (pKS) (((pHkL).fsRecv esL.g P c.1.1
            (rsLoc, some sIdx) c.1 c.2 recL).run hL₁) >>= fun r =>
            Pure.pure (wrapVRecvOut sL' c.1.1 r.1, r.2))
          ((simulateQ (pubFsMultiImpl (pImpl false)) (((pHkM false).fsRecv
            esM.g P c.1.1 (.inr sIdx) c.1 c.2 recM).run hM₁)).run (fun _ => false, tblM) >>= fun r =>
            Pure.pure ((wrapVRecvOut sM' c.1.1 r.1.1, r.1.2), r.2))
          ((simulateQ (pubFsMultiImpl (pImpl phase1)) (((pHkM phase1).fsRecv
            esM.g P c.1.1 (.inr sIdx) c.1 c.2 recM).run hM₁)).run (fun _ => false, tblL) >>= fun r =>
            Pure.pure ((wrapVRecvOut sM' c.1.1 r.1.1, r.1.2), r.2)) := by
      intro hep_t hPr rsLoc sIdx sL' sM' hid' htcur' hγ' hroot' hcka' hvS' hvR' hL₁ hM₁ hbk1 hcacheL1 hcacheM1 hlfM1
        hsess_le1 htH_sess1 hsIdx_lt hbook_out1 hbook_in1 ssLoc hinv1 hss1 hss2 hbi_ne_vR hcur_eq
      refine Coupled3.bind
        (fsRecv_coupled hD hℓ esL.g esM.g P (fun _ => hheal_M) hL₁ hM₁ tblM tblL hsync.htbl_eq
          (rsLoc, some sIdx) (.inr sIdx) ssLoc c.1 c.2 recL recM
          (Or.inr ⟨hep_t, rsLoc, sIdx, rfl, rfl, hsIdx_lt, hinv1⟩)) ?_
      rintro ⟨r2L_val, hL₂⟩ ⟨⟨r2₀_val, hM₂⟩, s2₀⟩ ⟨⟨r2₁_val, hM₂'⟩, s2₁⟩ hfs3
      rcases hfs3 with ⟨hp1, hr2₁_none, hlf2⟩ |
        ⟨hused2, hcacheL2, htableL2, hsessL2, hhM2_eq, _, hM', tblM', tblL',
          hr0_eq, hr1_eq, htbl_eq', hcacheM2, htableM2, hsessM2, hlfM2, hother2, hrec_cases⟩
      · dsimp only at hr2₁_none hlf2; subst r2₁_val
        exact Coupled3.pure (Or.inr (Or.inl ⟨hp1, rfl, hlf2⟩))
      · rcases Prod.mk.inj hr0_eq with ⟨hr0_1, hr0_2⟩; rcases Prod.mk.inj hr0_1 with ⟨_, hhM_eq⟩
        rcases Prod.mk.inj hr1_eq with ⟨hr1_1, hr1_2⟩; rcases Prod.mk.inj hr1_1 with ⟨_, hhM1_eq⟩
        subst hM₂ hM₂' s2₀ s2₁
        have hbk2 : HookBookInv M_sess t tL ks rem hL₂ hM' :=
          { hsess := hsessM2.trans (hbk1.hsess.trans hsessL2.symm)
            hnodup := hsessL2 ▸ hbk1.hnodup, hlen := hsessL2 ▸ hbk1.hlen
            hused := fun i => by rw [hused2, hsessL2]; exact hbk1.hused i
            htblL_lk := fun htH Ik => by rw [htableL2, hsessL2]; exact hbk1.htblL_lk htH Ik
            htblM_lk := fun htH Ik => by rw [htableM2, hsessM2]; exact hbk1.htblM_lk htH Ik }
        have hsess_le2 : esM.h.sessions.length ≤ hM'.sessions.length := by rw [hsessM2]; exact hsess_le1
        have htH_sess2 : (tL.isSome && decide (t = mo.tH)) = true → hM'.sessions = esM.h.sessions :=
          fun htH => hsessM2.trans (htH_sess1 htH)
        have hbook_out2 : ∀ i, hM'.sessions.length ≤ i →
            hM'.book i = none ∧ tblM' i = hInit (bs i) (.seed (ks i)) ∧
              (phase1 = true → tblL' i = hInit (bs i) (.seed (ks i))) := by
          intro i hi; rw [hsessM2] at hi; have hne : i ≠ sIdx := by omega
          rcases hother2 i hne with ⟨hb_i, hm_i, hl_i⟩; rw [hb_i, hm_i, hl_i]; exact hbook_out1 i hi
        cases hrec : fs.receive rsLoc c.1 c.2 with
        | none =>
          rw [show pFS = fs from rfl, hrec] at hrec_cases
          rcases hrec_cases with ⟨hr2L, hr20, hr21, hinv2⟩
          dsimp only at hr2L hr20 hr21; subst r2L_val r2₀_val r2₁_val
          refine Coupled3.pure (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, tblM', tblL', rfl, rfl, ?_⟩)))
          refine syncPaperMulti_after_vRecv_reject hsync hbk2 hsess_le2 htH_sess2
            (hcacheL2.trans hcacheL1) (hcacheM2.trans hcacheM1) (hlfM2.trans hlfM1) htbl_eq' hbook_out2 ?_
          intro i hi; by_cases hi_eq : i = sIdx
          · subst hi_eq; dsimp only at hcur_eq ⊢; rw [hcur_eq]; exact ⟨ssLoc, hinv2, hss1, hss2⟩
          · rcases hother2 i hi_eq with ⟨hb_i, hm_i, hl_i⟩
            rw [hb_i, hm_i, hl_i]; exact hbook_in1 i (by rwa [← hsessM2])
        | some o =>
          rcases o with ⟨rsLoc', idxOut, pmOut⟩
          rw [show pFS = fs from rfl, hrec] at hrec_cases
          rcases hrec_cases with ⟨hr2L, hr20, hr21, hinv2⟩
          dsimp only at hr2L hr20 hr21; subst r2L_val r2₀_val r2₁_val
          refine Coupled3.pure (Or.inr (Or.inr (Or.inr ⟨_, _, idxOut, pmOut, tblM', tblL',
            rfl, rfl, rfl, rfl, rfl, rfl, hsends_f, hle_qep, ?_, fun hne => absurd hep_t hne⟩)))
          intro pos hpos_ep
          refine syncPaperMulti_after_accept hsync hpos_ep hsends_f hle_tcur
            hid' htcur' hγ' hroot' hcka' hvS' ⟨congrArg (fun f => Function.update f c.1.1 _) hvR'.1, congrArg (fun f => Function.update f c.1.1 _) hvR'.2⟩
            (Or.inr ⟨hep_t, rsLoc', sIdx, rfl, rfl, by rwa [hsessM2]⟩)
            hbk2 hsess_le2 htH_sess2 (hcacheL2.trans hcacheL1) (hcacheM2.trans hcacheM1)
            (hlfM2.trans hlfM1) htbl_eq' hbook_out2 ?_
          intro i hi; rw [← hPr, Function.update_self]; dsimp only; rw [hep_t, Function.update_self]
          by_cases hi_eq : i = sIdx
          · subst hi_eq; simp only [↓reduceIte]; exact ⟨ssLoc, hinv2, hss1, hss2⟩
          · simp only [show ¬(sIdx = i) from Ne.symm hi_eq, ↓reduceIte]
            rcases hother2 i hi_eq with ⟨hb_i, hm_i, hl_i⟩; rw [hb_i, hm_i, hl_i]
            have hbi_i := hbook_in1 i (by rwa [← hsessM2])
            rw [hbi_ne_vR i (by rwa [← hsessM2]) hi_eq] at hbi_i; exact hbi_i
    have hcont_ne_t : ∀ (hep_ne : c.1.1 ≠ t) (rs : pRS) (sL' : SlotVP Pt) (sM' : MultiVP Pt)
        (hid' : sL'.id = P ∧ sM'.id = P)
        (htcur' : sL'.tcur = max (esL.g.st P).tcur c.1.1 ∧ sM'.tcur = sL'.tcur)
        (hγ' : sM'.γ = sL'.γ) (hroot' : sM'.root = sL'.root) (hcka' : sM'.curCkaMsg = sL'.curCkaMsg)
        (hvS' : sL'.vS = (esL.g.st P).vS ∧ sM'.vS = (esM.g.st P).vS)
        (hvR' : sL'.vR = (esL.g.st P).vR ∧ sM'.vR = (esM.g.st P).vR),
        Coupled3 (VRecvPost C Dh ℓ encPt encT idOf Δcka qep M_sess t tL ks bs phase1 rem P c.1.1 esL esM)
          (simulateQ (pKS) (((pHkL).fsRecv esL.g P c.1.1
            (rs, none) c.1 c.2 recL).run esL.h) >>= fun r =>
            Pure.pure (wrapVRecvOut sL' c.1.1 r.1, r.2))
          ((simulateQ (pubFsMultiImpl (pImpl false)) (((pHkM false).fsRecv
            esM.g P c.1.1 (.inl rs) c.1 c.2 recM).run esM.h)).run (fun _ => false, tblM) >>= fun r =>
            Pure.pure ((wrapVRecvOut sM' c.1.1 r.1.1, r.1.2), r.2))
          ((simulateQ (pubFsMultiImpl (pImpl phase1)) (((pHkM phase1).fsRecv
            esM.g P c.1.1 (.inl rs) c.1 c.2 recM).run esM.h)).run (fun _ => false, tblL) >>= fun r =>
            Pure.pure ((wrapVRecvOut sM' c.1.1 r.1.1, r.1.2), r.2)) := by
      intro hep_ne rs sL' sM' hid' htcur' hγ' hroot' hcka' hvS' hvR'
      refine Coupled3.bind
        (fsRecv_coupled hD hℓ esL.g esM.g P (fun _ => hheal_M) esL.h esM.h tblM tblL hsync.htbl_eq
          (rs, none) (.inl rs) (fs.initSender (ks 0)) c.1 c.2 recL recM (Or.inl ⟨hep_ne, rs, rfl, rfl⟩)) ?_
      rintro ⟨r2L_val, hL₂⟩ r2₀ r2₁ hfs3
      rcases hfs3 with ⟨hp1, hr2₁_none, hlf2⟩ | ⟨hused2, hcacheL2, htableL2, hsessL2, _, _, hrec_cases⟩
      · rcases r2₀ with ⟨⟨r2₀_val, _⟩, _⟩; rcases r2₁ with ⟨⟨r2₁_val, hM₂'⟩, s2₁⟩
        dsimp only at hr2₁_none hlf2; subst r2₁_val
        exact Coupled3.pure (Or.inr (Or.inl ⟨hp1, rfl, hlf2⟩))
      · cases hrec : fs.receive rs c.1 c.2 with
        | none =>
          rw [show pFS = fs from rfl, hrec] at hrec_cases
          rcases hrec_cases with ⟨hr2L, hr20, hr21⟩; subst hr20 hr21; dsimp only at hr2L; subst r2L_val
          exact Coupled3.pure (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, tblM, tblL, rfl, rfl,
            (hsync.mono_rem (Nat.le_succ rem)).with_hL_eq hused2 hcacheL2 htableL2 hsessL2⟩)))
        | some o =>
          rcases o with ⟨rs', idxOut, pmOut⟩
          rw [show pFS = fs from rfl, hrec] at hrec_cases
          rcases hrec_cases with ⟨hr2L, hr20, hr21⟩; subst hr20 hr21; dsimp only at hr2L; subst r2L_val
          refine Coupled3.pure (Or.inr (Or.inr (Or.inr ⟨_, _, idxOut, pmOut, tblM, tblL,
            rfl, rfl, rfl, rfl, rfl, rfl, hsends_f, hle_qep, ?_,
            fun _ => (hsync.mono_rem (Nat.le_succ rem)).with_hL_eq hused2 hcacheL2 htableL2 hsessL2⟩)))
          intro pos hpos_ep
          have hsync_hL := (hsync.mono_rem (Nat.le_succ rem)).with_hL_eq hused2 hcacheL2 htableL2 hsessL2
          refine syncPaperMulti_after_accept (hsync.with_hL_eq hused2 hcacheL2 htableL2 hsessL2)
            hpos_ep hsends_f hle_tcur hid' htcur' hγ' hroot' hcka' hvS'
            ⟨congrArg (fun f => Function.update f c.1.1 _) hvR'.1, congrArg (fun f => Function.update f c.1.1 _) hvR'.2⟩
            (Or.inl ⟨hep_ne, rs', rfl, rfl⟩)
            hsync_hL.hookBookInv (Nat.le_refl _) (fun _ => rfl) rfl rfl rfl hsync.htbl_eq hsync.hbook_out ?_
          intro i hi
          have hvR_unch : (Function.update esL.g.st P
              { sL' with vR := Function.update sL'.vR c.1.1 (some (rs', none)) }
              (Party.receiverOf t)).vR t = (esL.g.st (Party.receiverOf t)).vR t := by
            by_cases hQ : Party.receiverOf t = P
            · rw [hQ, Function.update_self]; dsimp only; rw [Function.update_of_ne (Ne.symm hep_ne), hvR'.1]
            · rw [Function.update_of_ne hQ]
          rw [hvR_unch]; exact hsync.hbook_in i hi
    by_cases hfresh : c.1.1 = (esL.g.st P).tcur + 1
    · have hfreshM : c.1.1 = (esM.g.st P).tcur + 1 := by rw [hsync.htcurM P]; exact hfresh
      cases hTn : c.1.2 with
      | none =>
        rw [vRecv_fresh_none_run _ _ _ _ _ _ _ hgL hfresh hTn,
            vRecv_fresh_none_run _ _ _ _ _ _ _ hgM hfreshM hTn,
            vRecv_fresh_none_run _ _ _ _ _ _ _ hgM hfreshM hTn]
        simp only [simulateQ_pure, StateT.run_pure]
        exact Coupled3.pure (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, tblM, tblL, rfl, rfl,
          hsync.mono_rem (Nat.le_succ rem)⟩)))
      | some Tn =>
        rw [vRecv_fresh_some_run _ _ _ _ _ _ _ Tn hgL hfresh hTn,
            vRecv_fresh_some_run _ _ _ _ _ _ _ Tn hgM hfreshM hTn,
            vRecv_fresh_some_run _ _ _ _ _ _ _ Tn hgM hfreshM hTn,
            hsync.hγ P, hsync.hroot P,
            simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
        refine Coupled3.bind (startRecv_coupled3 (impl₀ := pImpl false) (impl₁ := pImpl phase1)
            (s₀ := (fun _ => false, tblM)) (s₁ := (fun _ => false, tblL))
            C Dh encPt encT idOf Δcka M_sess t c.1.1 rem tL ks esL.g esM.g P
            hsync.hookBookInv hsync.hcache_ne hsync.hcache_eq (esL.g.st P).γ (esL.g.st P).root Tn) ?_
        rintro ⟨r1L_val, hL₁⟩ ⟨⟨r1₀_val, hM₁⟩, s₀⟩ ⟨⟨r1₁_val, hM₁'⟩, s₁⟩
          ⟨hhM1_eq, rfl, rfl, hbk1, hcacheL1, hcacheM1, hbookM1, hlfM1, ⟨J, hsess1⟩, hcases1⟩
        dsimp only at hhM1_eq; subst hM₁'
        have hsess_le1 : esM.h.sessions.length ≤ hM₁.sessions.length := by
          rcases hsess1 with h | ⟨_, h⟩ <;> rw [h] <;> simp
        have htH_sess1 : (tL.isSome && decide (t = mo.tH)) = true → hM₁.sessions = esM.h.sessions := fun htH => by
          rcases hsess1 with h | ⟨hf, _⟩
          · exact h
          · rw [htH] at hf; cases hf
        rcases hcases1 with ⟨hrL, hr0, hr1, hhL, hhM⟩ | ⟨hrL, hr0, hr1, hhL, hhM⟩ |
            ⟨hep_t, γ', σ', sIdx, hrL, hr0, hr1, hsIdx_lt⟩ | ⟨hep_ne, γ', σ', k, hrL, hr0, hr1, hhL, hhM⟩
        · dsimp only at hrL hr0 hr1; subst r1L_val r1₀_val r1₁_val
          simp only [simulateQ_pure, StateT.run_pure]; exact Coupled3.pure (Or.inl rfl)
        · dsimp only at hrL hr0 hr1 hhL hhM; subst r1L_val r1₀_val r1₁_val hL₁ hM₁
          simp only [simulateQ_pure, StateT.run_pure]
          exact Coupled3.pure (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, tblM, tblL, rfl, rfl,
            hsync.mono_rem (Nat.le_succ rem)⟩)))
        · dsimp only at hep_t hrL hr0 hr1 hsIdx_lt; subst r1L_val r1₀_val r1₁_val
          simp only [simulateQ_bind, StateT.run_bind]
          have hPr := (not_sendsIn_iff_receiverOf P t).mp (by simpa [hep_t] using hsends_f)
          have hvR_none : (esL.g.st (Party.receiverOf t)).vR t = none :=
            (hsync.hvR_hi (Party.receiverOf t) t (Or.inl (by rw [← hPr]; omega))).1
          have ⟨hbook_out1, hbook_in1⟩ := hbook_after_startRecv_at_t hsync hvR_none hbookM1 hsess_le1
          rcases hbook_in1 sIdx hsIdx_lt with ⟨ssLoc, hinv1, hss1, hss2⟩
          simpa only [simulateQ_pure, StateT.run_pure] using
            hcont_at_t hep_t hPr (fs.initReceiver (ks sIdx)) sIdx
              { esL.g.st P with tcur := c.1.1, γ := γ', root := σ' }
              { esM.g.st P with tcur := c.1.1, γ := γ', root := σ' }
              ⟨hsync.hidL P, hsync.hidM P⟩
              ⟨(Nat.max_eq_right (show (esL.g.st P).tcur ≤ c.1.1 by omega)).symm, rfl⟩
              rfl rfl (hsync.hckaMsg P) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
              hL₁ hM₁ hbk1 hcacheL1 hcacheM1 hlfM1 hsess_le1 htH_sess1 hsIdx_lt hbook_out1
              (fun i hi => by rw [hvR_none]; exact hbook_in1 i hi) ssLoc hinv1 hss1 hss2
              (fun _ _ _ => by simp [hvR_none]) (by simp [hvR_none])
        · dsimp only at hep_ne hrL hr0 hr1 hhL hhM; subst r1L_val r1₀_val r1₁_val hL₁ hM₁
          simp only [simulateQ_bind, StateT.run_bind]
          simpa only [simulateQ_pure, StateT.run_pure] using
            hcont_ne_t hep_ne (fs.initReceiver k)
              { esL.g.st P with tcur := c.1.1, γ := γ', root := σ' }
              { esM.g.st P with tcur := c.1.1, γ := γ', root := σ' }
              ⟨hsync.hidL P, hsync.hidM P⟩
              ⟨(Nat.max_eq_right (show (esL.g.st P).tcur ≤ c.1.1 by omega)).symm, rfl⟩
              rfl rfl (hsync.hckaMsg P) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    · have hfreshM : c.1.1 ≠ (esM.g.st P).tcur + 1 := by rw [hsync.htcurM P]; exact hfresh
      have hep_le : c.1.1 ≤ (esL.g.st P).tcur := by omega
      cases hvRL : (esL.g.st P).vR c.1.1 with
      | none =>
        have hvRM : (esM.g.st P).vR c.1.1 = none := by
          by_cases hep_t : c.1.1 = t
          · subst hep_t; have hv := hsync.hvR_eq P; rw [hvRL] at hv; exact hv
          · have hv := hsync.hvR_ne P c.1.1 hep_t; rw [hvRL] at hv; exact hv
        rw [vRecv_reuse_none_run _ _ _ _ _ _ _ hgL hfresh hvRL,
            vRecv_reuse_none_run _ _ _ _ _ _ _ hgM hfreshM hvRM,
            vRecv_reuse_none_run _ _ _ _ _ _ _ hgM hfreshM hvRM]
        simp only [simulateQ_pure, StateT.run_pure]
        exact Coupled3.pure (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, tblM, tblL, rfl, rfl,
          hsync.mono_rem (Nat.le_succ rem)⟩)))
      | some rsvL =>
        by_cases hep_t : c.1.1 = t
        · have hv := hsync.hvR_eq P
          have hvRL_t : (esL.g.st P).vR t = some rsvL := hep_t ▸ hvRL
          rw [hvRL_t] at hv; rcases hv with ⟨sIdx, hopt, hvRM_t, hsIdx_lt, _, hPr⟩
          rcases rsvL with ⟨rsLoc, optIdx⟩; dsimp only at hopt; subst optIdx
          have hvRM : (esM.g.st P).vR c.1.1 = some (.inr sIdx) := by simpa [hep_t] using hvRM_t
          rw [vRecv_reuse_some_run _ _ _ _ _ _ _ _ hgL hfresh hvRL,
              vRecv_reuse_some_run _ _ _ _ _ _ _ _ hgM hfreshM hvRM,
              vRecv_reuse_some_run _ _ _ _ _ _ _ _ hgM hfreshM hvRM,
              simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
          have hbi_sIdx := hsync.hbook_in sIdx hsIdx_lt
          dsimp only at hbi_sIdx; rw [← hPr, hvRL_t] at hbi_sIdx; simp only [↓reduceIte] at hbi_sIdx
          rcases hbi_sIdx with ⟨ssLoc, hinv0, hss1, hss2⟩
          simpa only [simulateQ_pure, StateT.run_pure] using
            hcont_at_t hep_t hPr rsLoc sIdx (esL.g.st P) (esM.g.st P)
              ⟨hsync.hidL P, hsync.hidM P⟩ ⟨(Nat.max_eq_left hep_le).symm, hsync.htcurM P⟩
              (hsync.hγ P) (hsync.hroot P) (hsync.hckaMsg P) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
              esL.h esM.h (hsync.mono_rem (Nat.le_succ rem)).hookBookInv rfl rfl rfl (Nat.le_refl _)
              (fun _ => rfl) hsIdx_lt hsync.hbook_out hsync.hbook_in ssLoc hinv0 hss1 hss2
              (fun i _ hi_ne => by rw [← hPr, hvRL_t]; simp [Ne.symm hi_ne])
              (by rw [← hPr, hvRL_t]; simp)
        · have hv := hsync.hvR_ne P c.1.1 hep_t; rw [hvRL] at hv
          rcases rsvL with ⟨rs, optIdx⟩; rcases hv with ⟨rfl, hvRM⟩
          rw [vRecv_reuse_some_run _ _ _ _ _ _ _ _ hgL hfresh hvRL,
              vRecv_reuse_some_run _ _ _ _ _ _ _ _ hgM hfreshM hvRM,
              vRecv_reuse_some_run _ _ _ _ _ _ _ _ hgM hfreshM hvRM,
              simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
          simpa only [simulateQ_pure, StateT.run_pure] using
            hcont_ne_t hep_t rs (esL.g.st P) (esM.g.st P)
              ⟨hsync.hidL P, hsync.hidM P⟩ ⟨(Nat.max_eq_left hep_le).symm, hsync.htcurM P⟩
              (hsync.hγ P) (hsync.hroot P) (hsync.hckaMsg P) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

private theorem deliverE_coupled {phase1 : Bool} {rem : ℕ}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6) (qry : Party × Fig8C Pt)
    {esL : SlotES Pt ℓ} {esM : MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hqep : EpochQepInv qep esL.g) (hheal : healedBy esL.g.tL (2 + Δcka) t = phase1)
    (hsync : SPM phase1 (rem + 1) esL esM tblM tblL) :
    let mo : Mode := ⟨true, tL, t⟩
    Coupled3 (SPP phase1 rem) (simulateQ (pKS)
        ((deliverE (pHkL) maxForwardJumps mo.cfg qry).run esL))
      ((simulateQ (pubFsMultiImpl (pImpl false))
        ((deliverE (pHkM false) maxForwardJumps mo.cfg qry).run esM)).run
        (fun _ => false, tblM))
      ((simulateQ (pubFsMultiImpl (pImpl phase1))
        ((deliverE (pHkM phase1) maxForwardJumps mo.cfg qry).run esM)).run
        (fun _ => false, tblL)) := by
  intro mo
  rcases qry with ⟨P, c⟩
  have hhaltL : (esL.abort || esL.g.win) = false := by simp [hsync.habL, hsync.hwinL]
  have hhaltM : (esM.abort || esM.g.win) = false := by simp [hsync.habM, hsync.hwinM]
  have htr_eq := _root_.CryptoGames.SM.Construction.AuthL11.eraseSt_inTransit hsync.herase P.other c
  cases htrL : esL.g.inTransit P.other c with
  | none =>
    have htrM := htr_eq.symm.trans htrL
    unfold deliverE
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hhaltL, hhaltM, Bool.false_eq_true,
      ↓reduceIte, htrL, htrM, StateT.run_pure, simulateQ_pure]
    exact Coupled3.pure (stepPost_sync rfl (fun _ => ⟨rfl, rfl⟩) rfl (fun _ => rfl) hqep
      (hsync.mono_rem (Nat.le_succ rem)))
  | some r =>
    have htrM := htr_eq.symm.trans htrL
    have hr_ep : r.pos.epoch = c.1.1 := hsync.inTransit_ep htrL
    rw [deliverE_some_run _ _ _ _ P c esL r hhaltL htrL,
        deliverE_some_run _ _ _ _ P c esM r hhaltM htrM,
        deliverE_some_run _ _ _ _ P c esM r hhaltM htrM,
        simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
    refine Coupled3.bind (vRecv_coupled hD hℓ P c (some r) (some r) hqep hheal hsync) ?_
    rintro ⟨pL_val, hL'⟩ ⟨⟨p₀_val, hM₀'⟩, s₀⟩ ⟨⟨p₁_val, hM₁'⟩, s₁⟩ hpost
    rcases hpost with hpL | ⟨hp1, hp₁, hlf⟩ | ⟨hpL, hp₀, hp₁, hhM_eq, tblM', tblL', rfl, rfl, hsync'⟩ |
        ⟨stL', stM', i', m', tblM', tblL', hpL, hp₀, hp₁, hhM_eq, rfl, rfl, hsends_f, hle_qep, hacc, _⟩
    · dsimp only at hpL; subst pL_val; simp only [simulateQ_pure]
      exact Coupled3.eq rfl (bind_pure _).symm (bind_pure _).symm
        (Coupled3.bind_dummy_m1 _ fun _ => Coupled3.bind_dummy_m2 _ fun _ => Coupled3.pure (Or.inl rfl))
    · dsimp only at hp₁ hlf; subst p₁_val; simp only [simulateQ_pure, StateT.run_pure]
      rcases pL_val with _ | _ | ⟨st', t', i', m'⟩ <;>
        (try dsimp only; try rw [commitE_trivial_run _ (fun _ _ _ _ => rfl)]) <;>
        simp only [pure_bind, simulateQ_pure] <;>
        exact Coupled3.eq rfl (bind_pure _).symm rfl
          (Coupled3.bind_dummy_m1 _ fun _ => Coupled3.pure (Or.inr (Or.inl ⟨hp1, rfl, hlf⟩)))
    · dsimp only at hpL hp₀ hp₁ hhM_eq; subst pL_val p₀_val p₁_val hM₁'
      simp only [simulateQ_pure, StateT.run_pure]
      exact Coupled3.pure (stepPost_sync rfl (fun _ => ⟨rfl, rfl⟩) rfl (fun _ => rfl) hqep hsync')
    · dsimp only at hpL hp₀ hp₁ hhM_eq; subst pL_val p₀_val p₁_val hM₁'
      dsimp only
      rw [commitE_trivial_run _ (fun _ _ _ _ => rfl), commitE_trivial_run _ (fun _ _ _ _ => rfl),
          commitE_trivial_run _ (fun _ _ _ _ => rfl)]
      simp only [pure_bind, simulateQ_pure, StateT.run_pure,
        _root_.CryptoGames.SM.Construction.AuthL11.eraseSt_chall hsync.herase]
      exact Coupled3.pure (stepPost_sync rfl (fun _ => ⟨rfl, rfl⟩) rfl (fun _ => rfl)
        (epochQepInv_accept P stL' r.pos hqep (by rwa [hr_ep]) (by rwa [hr_ep])) (hacc r.pos hr_ep))

private theorem vRecv_inj_tail_coupled {phase1 : Bool} {rem : ℕ}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (P : Party) (c : Fig8C Pt) (cfg : Config (pMsg)) (hcfg : cfg = (⟨true, tL, t⟩ : Mode).cfg)
    (badCond : ℕ → Prop) [DecidablePred badCond] (hbad_f : c.1.1 ≤ qep + 1 → ¬ badCond c.1.1)
    {esL : SlotES Pt ℓ} {esM : MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hqep : EpochQepInv qep esL.g) (hheal : healedBy esL.g.tL (2 + Δcka) t = phase1)
    (hsync : SPM phase1 (rem + 1) esL esM tblM tblL) :
    Coupled3 (SPP phase1 rem) (simulateQ (pKS)
        ((vRecv (pHkL) esL.g P (esL.g.st P) c none).run esL.h) >>= fun p =>
        simulateQ (pKS) (vRecvInjTailStep (pHkL) (2 + Δcka) cfg P badCond esL p))
      ((simulateQ (pubFsMultiImpl (pImpl false))
        ((vRecv (pHkM false) esM.g P (esM.g.st P) c none).run esM.h)).run
        (fun _ => false, tblM) >>= fun p =>
        (simulateQ (pubFsMultiImpl (pImpl false))
          (vRecvInjTailStep (pHkM false) (2 + Δcka) cfg P badCond esM p.1)).run p.2)
      ((simulateQ (pubFsMultiImpl (pImpl phase1))
        ((vRecv (pHkM phase1) esM.g P (esM.g.st P) c none).run esM.h)).run
        (fun _ => false, tblL) >>= fun p =>
        (simulateQ (pubFsMultiImpl (pImpl phase1))
          (vRecvInjTailStep (pHkM phase1) (2 + Δcka) cfg P badCond esM p.1)).run p.2) := by
  subst hcfg
  refine Coupled3.bind (vRecv_coupled hD hℓ P c none none hqep hheal hsync) ?_
  rintro ⟨pL_val, hL'⟩ ⟨⟨p₀_val, hM₀'⟩, s₀⟩ ⟨⟨p₁_val, hM₁'⟩, s₁⟩ hpost
  rcases hpost with hpL | ⟨hp1, hp₁, hlf⟩ | ⟨hpL, hp₀, hp₁, hhM_eq, tblM', tblL', rfl, rfl, hsync'⟩ |
      ⟨stL', stM', i', m', tblM', tblL', hpL, hp₀, hp₁, hhM_eq, rfl, rfl, hsends_f, hle_qep, hacc, hnocommit⟩
  · dsimp only at hpL; subst pL_val; simp only [vRecvInjTailStep, simulateQ_pure]
    exact Coupled3.eq rfl (bind_pure _).symm (bind_pure _).symm
      (Coupled3.bind_dummy_m1 _ fun _ => Coupled3.bind_dummy_m2 _ fun _ => Coupled3.pure (Or.inl rfl))
  · dsimp only at hp₁ hlf; subst p₁_val; simp only [vRecvInjTailStep, simulateQ_pure, StateT.run_pure]
    rcases pL_val with _ | _ | ⟨st', t', i', m'⟩ <;> (try dsimp only; try split_ifs) <;>
      (try rw [commitE_trivial_run _ (fun _ _ _ _ => rfl)]) <;>
      (try simp only [pure_bind, simulateQ_pure]) <;>
      exact Coupled3.eq rfl (bind_pure _).symm rfl
        (Coupled3.bind_dummy_m1 _ fun _ => Coupled3.pure (Or.inr (Or.inl ⟨hp1, rfl, hlf⟩)))
  · dsimp only at hpL hp₀ hp₁ hhM_eq; subst pL_val p₀_val p₁_val hM₁'
    simp only [vRecvInjTailStep, simulateQ_pure, StateT.run_pure]
    exact Coupled3.pure (stepPost_sync rfl (fun _ => ⟨rfl, rfl⟩) rfl (fun _ => rfl) hqep hsync')
  · dsimp only at hpL hp₀ hp₁ hhM_eq; subst pL_val p₀_val p₁_val hM₁'
    dsimp only [vRecvInjTailStep]
    simp only [hbad_f hle_qep, ↓reduceIte]
    have htriv_eq := _root_.CryptoGames.SM.Construction.AuthL11.eraseSt_trivial hsync.herase (2 + Δcka) ⟨P.other, c.1.1, i'⟩
    by_cases htriv : esL.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = true
    · have htrivM := htriv_eq.symm.trans htriv
      simp only [htriv, htrivM, ↓reduceIte]
      rw [commitE_trivial_run _ (fun _ _ _ _ => rfl), commitE_trivial_run _ (fun _ _ _ _ => rfl),
          commitE_trivial_run _ (fun _ _ _ _ => rfl)]
      simp only [pure_bind, simulateQ_pure, StateT.run_pure]
      exact Coupled3.pure (stepPost_sync rfl (fun _ => ⟨rfl, rfl⟩) rfl (fun _ => rfl)
        (epochQepInv_accept P stL' ⟨P.other, c.1.1, i'⟩ hqep hsends_f hle_qep) (hacc ⟨P.other, c.1.1, i'⟩ rfl))
    · simp only [Bool.not_eq_true] at htriv
      have htrivM := htriv_eq.symm.trans htriv
      simp only [htriv, htrivM, Bool.false_eq_true, ↓reduceIte]
      by_cases hep_t : c.1.1 = t
      · have hinj : (⟨true, tL, t⟩ : Mode).cfg.injectFull (Msg := pMsg) c.1.1 = true := by
          simp [Mode.cfg, Config.auth, hep_t]
        simp only [hinj, ↓reduceIte, simulateQ_pure, StateT.run_pure]
        exact Coupled3.pure (Or.inr (Or.inr (Or.inl ⟨rfl, hsync.habL, rfl, hsync.habM, rfl,
          eraseSt_win_true hsync.herase⟩)))
      · have hinj : (⟨true, tL, t⟩ : Mode).cfg.injectFull (Msg := pMsg) c.1.1 = false :=
          injectFull_auth_of_ne hep_t
        simp only [hinj, Bool.false_eq_true, ↓reduceIte, simulateQ_pure, StateT.run_pure]
        exact Coupled3.pure (stepPost_sync rfl (fun _ => ⟨rfl, rfl⟩) rfl (fun _ => rfl) hqep (hnocommit hep_t))

private theorem injectE_coupled {phase1 : Bool} {rem : ℕ}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6) (qry : Party × Fig8C Pt)
    {esL : SlotES Pt ℓ} {esM : MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hqep : EpochQepInv qep esL.g) (hheal : healedBy esL.g.tL (2 + Δcka) t = phase1)
    (hsync : SPM phase1 (rem + 1) esL esM tblM tblL) :
    let mo : Mode := ⟨true, tL, t⟩
    Coupled3 (SPP phase1 rem) (simulateQ (pKS)
        ((injectE (pHkL) (2 + Δcka) qep mo.cfg qry).run esL))
      ((simulateQ (pubFsMultiImpl (pImpl false))
        ((injectE (pHkM false) (2 + Δcka) qep mo.cfg qry).run esM)).run
        (fun _ => false, tblM))
      ((simulateQ (pubFsMultiImpl (pImpl phase1))
        ((injectE (pHkM phase1) (2 + Δcka) qep mo.cfg qry).run esM)).run
        (fun _ => false, tblL)) := by
  intro mo; rcases qry with ⟨P, c⟩
  have hg_eq : (esL.abort || esL.g.win || (esL.g.inTransit P.other c).isSome || !(esL.g.safeInj (2 + Δcka))) =
      (esM.abort || esM.g.win || (esM.g.inTransit P.other c).isSome || !(esM.g.safeInj (2 + Δcka))) := by
    rw [hsync.habL, hsync.habM, hsync.hwinL, hsync.hwinM,
        _root_.CryptoGames.SM.Construction.AuthL11.eraseSt_inTransit hsync.herase P.other c,
        _root_.CryptoGames.SM.Construction.AuthL11.eraseSt_safeInj hsync.herase (2 + Δcka)]
  by_cases hgL : (esL.abort || esL.g.win || (esL.g.inTransit P.other c).isSome || !(esL.g.safeInj (2 + Δcka))) = true
  · have hgM := hg_eq.symm.trans hgL
    unfold injectE
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hgL, hgM, ↓reduceIte,
      StateT.run_pure, simulateQ_pure]
    exact Coupled3.pure (stepPost_sync rfl (fun _ => ⟨rfl, rfl⟩) rfl (fun _ => rfl) hqep
      (hsync.mono_rem (Nat.le_succ rem)))
  · simp only [Bool.not_eq_true] at hgL
    have hgM := hg_eq.symm.trans hgL
    rw [injectE_active_run _ _ _ _ P c esL hgL, injectE_active_run _ _ _ _ P c esM hgM,
        injectE_active_run _ _ _ _ P c esM hgM,
        simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
    exact vRecv_inj_tail_coupled hD hℓ P c mo.cfg rfl (fun t' => qep + 1 < t') (fun hle => by omega)
      hqep hheal hsync

private theorem deliverForgeE_coupled {phase1 : Bool} {rem : ℕ}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6) (qry : Party × Fig8C Pt × Fig8C Pt)
    {esL : SlotES Pt ℓ} {esM : MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hqep : EpochQepInv qep esL.g) (hheal : healedBy esL.g.tL (2 + Δcka) t = phase1)
    (hsync : SPM phase1 (rem + 1) esL esM tblM tblL) :
    let mo : Mode := ⟨true, tL, t⟩
    Coupled3 (SPP phase1 rem) (simulateQ (pKS)
        ((deliverForgeE (pHkL) (2 + Δcka) qep mo.cfg qry).run esL))
      ((simulateQ (pubFsMultiImpl (pImpl false))
        ((deliverForgeE (pHkM false) (2 + Δcka) qep mo.cfg qry).run esM)).run
        (fun _ => false, tblM))
      ((simulateQ (pubFsMultiImpl (pImpl phase1))
        ((deliverForgeE (pHkM phase1) (2 + Δcka) qep mo.cfg qry).run esM)).run
        (fun _ => false, tblL)) := by
  intro mo; rcases qry with ⟨P, c, c'⟩
  have hhaltL : (esL.abort || esL.g.win) = false := by simp [hsync.habL, hsync.hwinL]
  have hhaltM : (esM.abort || esM.g.win) = false := by simp [hsync.habM, hsync.hwinM]
  have htr_eq := _root_.CryptoGames.SM.Construction.AuthL11.eraseSt_inTransit hsync.herase P.other c
  cases htrL : esL.g.inTransit P.other c with
  | none =>
    have htrM := htr_eq.symm.trans htrL
    unfold deliverForgeE
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hhaltL, hhaltM, Bool.false_eq_true,
      ↓reduceIte, htrL, htrM, StateT.run_pure, simulateQ_pure]
    exact Coupled3.pure (stepPost_sync rfl (fun _ => ⟨rfl, rfl⟩) rfl (fun _ => rfl) hqep
      (hsync.mono_rem (Nat.le_succ rem)))
  | some r =>
    have htrM := htr_eq.symm.trans htrL
    have hr_ep : r.pos.epoch = c.1.1 := hsync.inTransit_ep htrL
    have hg_eq : ((esL.g.inTransit P.other c').isSome || esL.g.comp.contains r.pos || c.1 != c'.1) =
        ((esM.g.inTransit P.other c').isSome || esM.g.comp.contains r.pos || c.1 != c'.1) := by
      rw [_root_.CryptoGames.SM.Construction.AuthL11.eraseSt_inTransit hsync.herase P.other c',
          _root_.CryptoGames.SM.Construction.AuthL11.eraseSt_comp hsync.herase]
    by_cases hgL : ((esL.g.inTransit P.other c').isSome || esL.g.comp.contains r.pos || c.1 != c'.1) = true
    · have hgM := hg_eq.symm.trans hgL
      unfold deliverForgeE
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hhaltL, hhaltM, Bool.false_eq_true,
        ↓reduceIte, htrL, htrM, hgL, hgM, StateT.run_pure, simulateQ_pure]
      exact Coupled3.pure (stepPost_sync rfl (fun _ => ⟨rfl, rfl⟩) rfl (fun _ => rfl) hqep
        (hsync.mono_rem (Nat.le_succ rem)))
    · simp only [Bool.not_eq_true] at hgL
      have hgM := hg_eq.symm.trans hgL
      have hc1_eq : c.1 = c'.1 := bne_eq_false_iff_eq.mp (Bool.or_eq_false_iff.mp hgL).2
      have hc'_ep : c'.1.1 = r.pos.epoch := by rw [← hc1_eq, hr_ep]
      rw [deliverForgeE_active_run _ _ _ _ P c c' esL r hhaltL htrL hgL,
          deliverForgeE_active_run _ _ _ _ P c c' esM r hhaltM htrM hgM,
          deliverForgeE_active_run _ _ _ _ P c c' esM r hhaltM htrM hgM,
          simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
      exact vRecv_inj_tail_coupled hD hℓ P c' mo.cfg rfl
        (fun t' => (decide (qep + 1 < t') || t' != r.pos.epoch) = true)
        (fun hle => by simp [hc'_ep, show ¬(qep + 1 < r.pos.epoch) by omega])
        hqep hheal hsync

private theorem challE_coupled {phase1 : Bool} {rem : ℕ}
    (qry : Party × (pMsg) × (pMsg) × Option (BitVec 256))
    {esL : SlotES Pt ℓ} {esM : MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hqep : EpochQepInv qep esL.g) (hsync : SPM phase1 (rem + 1) esL esM tblM tblL) :
    let mo : Mode := ⟨true, tL, t⟩
    Coupled3 (SPP phase1 rem) (simulateQ (pKS)
        ((challE (pHkL) (2 + Δcka) qep mo.cfg mo.policy qry).run esL))
      ((simulateQ (pubFsMultiImpl (pImpl false))
        ((challE (pHkM false) (2 + Δcka) qep mo.cfg mo.policy qry).run esM)).run
        (fun _ => false, tblM))
      ((simulateQ (pubFsMultiImpl (pImpl phase1))
        ((challE (pHkM phase1) (2 + Δcka) qep mo.cfg mo.policy qry).run esM)).run
        (fun _ => false, tblL)) := by
  intro mo
  rw [challE_auth_run_gen, challE_auth_run_gen, challE_auth_run_gen]
  simp only [simulateQ_pure, StateT.run_pure]
  exact Coupled3.pure (stepPost_sync rfl (fun _ => ⟨rfl, rfl⟩) rfl (fun _ => rfl) hqep
    (hsync.mono_rem (Nat.le_succ rem)))

private theorem implEDFPaper_inr_coupled_healed (shift? : Option ℕ)
    (hshift : ∀ l, shift? = some l → l < t) {phase1 : Bool} {rem : ℕ}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) tL t = true)
    (qry : (specDF (Fig8St Pt) (pMsg) (BitVec 256) (Fig8C Pt)).Domain)
    (hbad : _root_.CryptoVerification.LibsignalSession.HeadlineV1.badSendMsgDF
      (St := Fig8St Pt) (Coins := BitVec 256) (C := Fig8C Pt)
      (fun m : pMsg => atomicShortPubB m.1) (.inr qry) = false)
    {esL : SlotES Pt ℓ} {esM : MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hqep : EpochQepInv qep esL.g) (hheal : healedBy esL.g.tL (2 + Δcka) t = phase1)
    (hsync : SPM phase1 (rem + 1) esL esM tblM tblL) :
    let mo : Mode := ⟨true, tL, t⟩
    let fs := pFS
    Coupled3 (SPP phase1 rem) (simulateQ (pKS)
        ((implEDFOpt shift? (pHkL) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy (.inr qry)).run esL))
      ((simulateQ (pubFsMultiImpl (pImpl false))
        ((implEDFOpt shift? (pHkM false) (2 + Δcka) qep maxForwardJumps mo.cfg mo.policy (.inr qry)).run esM)).run
        (fun _ => false, tblM))
      ((simulateQ (pubFsMultiImpl (pImpl phase1))
        ((implEDFOpt shift? (pHkM phase1) (2 + Δcka) qep maxForwardJumps mo.cfg mo.policy (.inr qry)).run esM)).run
        (fun _ => false, tblL)) := by
  intro mo fs
  have hms : fs.maxSkip = maxForwardJumps := rfl
  rw [hms]
  rcases qry with ((((qryTx | qryCh) | qryDel) | qryInj) | P) | qryDf
  · have hshA : atomicShortPubB qryTx.2.1.1 = true := by
      rcases qryTx with ⟨_, m, _⟩
      simpa [_root_.CryptoVerification.LibsignalSession.HeadlineV1.badSendMsgDF] using hbad
    cases shift? <;>
      exact transmitE_coupled hℓ qryTx (atomicShortPubB_imp_shortB hshA) hqep hheal hsync
  · cases shift? <;> exact challE_coupled qryCh hqep hsync
  · cases shift? <;> exact deliverE_coupled hD hℓ qryDel hqep hheal hsync
  · cases shift? <;> exact injectE_coupled hD hℓ qryInj hqep hheal hsync
  · have hcorr : ∀ {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
        (hk : Hooks tspec HS (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
          (pSS) (pRS)
          (pMsg) (pCt) (BitVec 256)
          Γv Sv SSv RSv) (es),
        (implEDFOpt shift? hk (2 + Δcka) qep maxForwardJumps mo.cfg mo.policy
          (.inr (.inl (.inr P)))).run es = (corrEOpt shift? hk mo.policy P).run es := by
      intro _ _ _ _ _ _ _ hk es; cases shift? <;> rfl
    rw [hcorr, hcorr, hcorr]
    exact corrEPaper_coupled shift? hshift hvg P hqep hheal hsync
  · cases shift? <;> exact deliverForgeE_coupled hD hℓ qryDf hqep hheal hsync

private theorem implEDFPaper_inr_coupled (shift? : Option ℕ)
    (hshift : ∀ l, shift? = some l → l < t) {phase1 : Bool} {rem : ℕ}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) tL t = true)
    (qry : (specDF (Fig8St Pt) (pMsg) (BitVec 256) (Fig8C Pt)).Domain)
    (hbad : _root_.CryptoVerification.LibsignalSession.HeadlineV1.badSendMsgDF
      (St := Fig8St Pt) (Coins := BitVec 256) (C := Fig8C Pt)
      (fun m : pMsg => atomicShortPubB m.1) (.inr qry) = false)
    {esL : SlotES Pt ℓ} {esM : MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hqep : EpochQepInv qep esL.g) (hsync : SPM phase1 (rem + 1) esL esM tblM tblL) :
    let mo : Mode := ⟨true, tL, t⟩
    let fs := pFS
    Coupled3 (SPP phase1 rem) (simulateQ (pKS)
        ((implEDFOpt shift? (pHkL) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy (.inr qry)).run esL))
      ((simulateQ (pubFsMultiImpl (pImpl false))
        ((implEDFOpt shift? (pHkM false) (2 + Δcka) qep maxForwardJumps mo.cfg mo.policy (.inr qry)).run esM)).run
        (fun _ => false, tblM))
      ((simulateQ (pubFsMultiImpl (pImpl phase1))
        ((implEDFOpt shift? (pHkM phase1) (2 + Δcka) qep maxForwardJumps mo.cfg mo.policy (.inr qry)).run esM)).run
        (fun _ => false, tblL)) := by
  cases phase1
  · exact implEDFPaper_inr_coupled_healed shift? hshift hD hℓ hvg qry hbad hqep (hsync.hhealed rfl) hsync
  · cases hheal : healedBy esL.g.tL (2 + Δcka) t
    · exact (implEDFPaper_inr_coupled_healed shift? hshift (phase1 := false) hD hℓ hvg qry hbad hqep hheal
        (syncPaperMulti_to_phase2 hsync hheal)).phase2_to_phase1
    · exact implEDFPaper_inr_coupled_healed shift? hshift hD hℓ hvg qry hbad hqep hheal hsync

private theorem Coupled3.to_lePhase {phase1 : Bool} {α β₁ β₂ : Type} {R : α → β₁ → β₂ → Prop}
    {mL : ProbComp α} {m₁ : ProbComp β₁} {m₂ : ProbComp β₂}
    {kL : α → ProbComp Bool} {k₁ : β₁ → ProbComp Bool} {k₂ : β₂ → ProbComp Bool}
    (hc : Coupled3 R mL m₁ m₂)
    (hk : ∀ a b₁ b₂, R a b₁ b₂ → LePhase phase1 (kL a) (k₁ b₁) (k₂ b₂)) :
    LePhase phase1 (mL >>= kL) (m₁ >>= k₁) (m₂ >>= k₂) := by
  cases phase1
  · exact hc.to_coupled2.to_leOne fun a b₁ ⟨b₂, hr⟩ => hk a b₁ b₂ hr
  · exact hc.to_leAdd hk

private theorem run_coupled (shift? : Option ℕ)
    (hshift : ∀ l, shift? = some l → l < t) {phase1 : Bool}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) tL t = true) (q_rem : ℕ)
    (oa : AdversaryDF (Fig8St Pt) (pMsg) (BitVec 256) (Fig8C Pt))
    (hq : oa.IsQueryBoundP (fun x => x.isRight = true) q_rem)
    (hsh : SendMsgsOkDF (fun m : pMsg => atomicShortPubB m.1) oa)
    (esL : SlotES Pt ℓ) (esM : MultiES Pt ℓ) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (hqep : EpochQepInv qep esL.g) (hsync : SPM phase1 q_rem esL esM tblM tblL) :
    LePhase phase1 (runSlotFixed shift? (dhScheme Dh) (rootPRNG C.F encPt)
        (pFS) Δcka qep M_sess ⟨true, tL, t⟩ oa esL ks)
      (runMultiPaper shift? C Dh encPt encT idOf Δcka qep ⟨true, tL, t⟩ false oa esM (fun _ => false, tblM))
      (runMultiPaper shift? C Dh encPt encT idOf Δcka qep ⟨true, tL, t⟩ phase1 oa esM (fun _ => false, tblL)) := by
  induction oa using OracleComp.inductionOn generalizing phase1 q_rem esL esM tblM tblL with
  | pure _ =>
    have hauth : authOut (2 + Δcka) (⟨true, tL, t⟩ : Mode).policy esL =
        authOut (2 + Δcka) (⟨true, tL, t⟩ : Mode).policy esM := by
      simp only [authOut, hsync.habL, hsync.habM, hsync.hwinL, hsync.hwinM,
        _root_.CryptoGames.SM.Construction.AuthL11.eraseSt_authOK hsync.herase]
    cases phase1
    · simp only [LePhase, Bool.false_eq_true, ↓reduceIte, runSlotFixed, runMultiPaper,
        simulateQ_pure, StateT.run_pure, pure_bind, map_pure, LeOne, hauth]; exact le_rfl
    · refine leAdd_of_le_main ?_
      simp only [runSlotFixed, runMultiPaper, simulateQ_pure, StateT.run_pure, pure_bind,
        Bool.false_eq_true, ↓reduceIte, map_pure, LeOne, hauth]; exact le_rfl
  | query_bind x cont ih =>
    unfold SendMsgsOkDF at hsh
    rw [isQueryBoundP_query_bind_iff] at hq hsh
    unfold runSlotFixed runMultiPaper
    rw [simulateQ_query_bind, simulateQ_query_bind, simulateQ_query_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
    rw [StateT.run_bind, StateT.run_bind, StateT.run_bind, bind_assoc, bind_assoc, bind_assoc,
      simulateQ_bind, simulateQ_bind, simulateQ_bind,
      StateT.run_bind, StateT.run_bind, map_bind, map_bind]
    rcases x with n | qry
    · have hq' : ∀ u, (cont u).IsQueryBoundP (fun x => x.isRight = true) q_rem := fun u => by simpa using hq.2 u
      have hsh' : ∀ u, SendMsgsOkDF (fun m : pMsg => atomicShortPubB m.1) (cont u) :=
        fun u => by unfold SendMsgsOkDF; simpa [_root_.CryptoVerification.LibsignalSession.HeadlineV1.badSendMsgDF] using hsh.2 u
      rw [implEDFPaper_inl_run, implEDFPaper_inl_run, implEDFPaper_inl_run,
        simulateQ_query_bind, simulateQ_query_bind, simulateQ_query_bind]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
        keySlotFixedImpl, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply,
        pubFsMultiImpl_inl_run, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        bind_assoc, pure_bind]
      cases phase1
      · exact leOne_bind (liftM (OracleSpec.query (spec := unifSpec) n)) fun u _ =>
          ih u (phase1 := false) q_rem (hq' u) (hsh' u) esL esM tblM tblL hqep hsync
      · exact leAdd_bind (liftM (OracleSpec.query (spec := unifSpec) n)) fun u _ =>
          ih u (phase1 := true) q_rem (hq' u) (hsh' u) esL esM tblM tblL hqep hsync
    · cases q_rem with
      | zero => simp at hq
      | succ q' =>
        have hq' : ∀ u, (cont u).IsQueryBoundP (fun x => x.isRight = true) q' := fun u => by simpa using hq.2 u
        have hbad : _root_.CryptoVerification.LibsignalSession.HeadlineV1.badSendMsgDF
            (St := Fig8St Pt) (Coins := BitVec 256) (C := Fig8C Pt)
            (fun m : pMsg => atomicShortPubB m.1) (.inr qry) = false := by
          rcases hsh.1 with h0 | h0
          · exact Bool.eq_false_iff.mpr h0
          · omega
        have hsh' : ∀ u, SendMsgsOkDF (fun m : pMsg => atomicShortPubB m.1) (cont u) :=
          fun u => by unfold SendMsgsOkDF; simpa [hbad] using hsh.2 u
        refine (implEDFPaper_inr_coupled shift? hshift hD hℓ hvg qry hbad hqep hsync).to_lePhase fun rL r₀ r₁ hpost => ?_
        rcases hpost with habL | ⟨hp1, habR, hlfR⟩ | ⟨hans, hab1, hw1, hab2, hw2, her⟩ |
            ⟨phase1', hph', hans0, h1_eq, tblM', tblL', hst0, hst1, hqep', hsync'⟩
        · cases phase1
          · exact leOne_slot_abort_terminal shift? _ _ _ _ _ _ _ (cont rL.1) rL.2 ks habL
          · exact leAdd_of_le_main (leOne_slot_abort_terminal shift? _ _ _ _ _ _ _ (cont rL.1) rL.2 ks habL)
        · subst hp1
          exact leAdd_of_la_one (evalDist_runMultiPaper_true_eq_one_of_lfWin shift? C Dh encPt encT idOf
            Δcka qep ⟨true, tL, t⟩ (cont r₁.1.1) r₁.1.2 r₁.2 habR hlfR)
        · rw [hans]
          have h1 := leOne_both_halt_terminal shift? C Dh encPt encT idOf Δcka qep M_sess ⟨true, tL, t⟩
            (cont r₀.1.1) rL.2 r₀.1.2 ks r₀.2 (by simp [hw1]) (hab1.trans hab2.symm) (hw1.trans hw2.symm) her
          cases phase1
          · exact h1
          · exact leAdd_of_le_main h1
        · cases phase1'
          · rw [hans0, hst0]
            have hrec := ih r₀.1.1 (phase1 := false) q' (hq' r₀.1.1) (hsh' r₀.1.1) rL.2 r₀.1.2 tblM' tblL' hqep' hsync'
            cases phase1
            · exact hrec
            · exact leAdd_of_le_main hrec
          · cases hph' rfl
            rcases h1_eq rfl with ⟨hans1, hes1⟩
            rw [← hans0, ← hans1, hes1, hst0, hst1 rfl]
            exact ih rL.1 (phase1 := true) q' (hq' rL.1) (hsh' rL.1) rL.2 r₀.1.2 tblM' tblL' hqep' hsync'

end PaperStepCoupling


private def redFSAuthDFOptMulti {KC KR Γ T RSt SS RS M E CCoins K I : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K] (shift? : Option ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ) (la : Bool)
    (tL : Option ℕ) (t : ℕ) (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E) :
    TComp (FSMultiSpec SS RS T M E) Bool := do
  let mo : Mode := ⟨true, tL, t⟩
  let es₀ ← initFSMultiRaw cka prng fs lam mo false
  let (_, es) ← (simulateQ (implEDFOpt shift?
    (hooksFSMulti cka prng fs Δcka mo false la) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) A).run es₀
  return (if la then es.h.lfWin else authOut (2 + Δcka) mo.policy es)

private theorem localAuthDFPaper_perKey_coupling {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (shift? : Option ℕ) (ℓ : ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (hD : ∀ k x, C.D k (C.E k x) = x) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (hℓ : ℓ < 10 ^ 6)
    (q M_sess Δcka qep : ℕ) (hM : q + 1 ≤ M_sess) (tL : Option ℕ) (t : ℕ)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) tL t = true)
    (hshift : ∀ l, shift? = some l → l < t)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q)
    (hsh : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A)
    (ks : ℕ → BitVec 256) (bs : ℕ → Bool) :
    LeAdd (simulateQ (keySlotFixedImpl ks)
        (localAuthDFPaperSlot shift? (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps)
          lam Δcka qep M_sess tL t A))
      (Prod.fst <$> (simulateQ (pubFsMultiImpl (PaperImpl C ℓ encT idOf false))
          (redFSAuthDFOptMulti shift? (dhScheme Dh) (rootPRNG C.F encPt)
            (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep false tL t A)).run
        (fun _ => false, fun i => hInit (bs i) (.seed (ks i))))
      (Prod.fst <$> (simulateQ (pubFsMultiImpl (PaperImpl C ℓ encT idOf true))
          (redFSAuthDFOptMulti shift? (dhScheme Dh) (rootPRNG C.F encPt)
            (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep true tL t A)).run
        (fun _ => false, fun i => hInit (bs i) (.seed (ks i)))) := by
  have hA_inr : A.IsQueryBoundP (fun x => x.isRight = true) q :=
    hq.of_imp fun x hx => by cases x <;> [cases hx; rfl]
  have hInit := init_coupled3 (ℓ := ℓ) C Dh encPt encT idOf lam Δcka q M_sess t hM tL ks bs
  simp only [localAuthDFPaperSlot, redFSAuthDFOptMulti, bind_assoc]
  rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, map_bind,
    simulateQ_bind, StateT.run_bind, map_bind]
  refine hInit.to_leAdd fun rL r₀ r₁ hpost => ?_
  rcases hpost with ⟨vA, vB, hrL, hr1, hst0, hst1, hsync0⟩
  have hqep0 := epochQepInv_init (Msg := LibsignalMsgPublicPart × Plain ℓ)
    (C := Header Pt × pCt)
    qep (fun P => match P with | .A => vA | .B => vB) false
  rcases rL with ⟨vsL, hL⟩
  dsimp only at hrL hsync0
  subst hrL
  rw [hr1, hst0, hst1]
  cases hp1 : healedBy (none : Option ℕ) (2 + Δcka) t
  · rw [hp1] at hsync0
    exact leAdd_of_le_main (run_coupled shift? hshift hD hℓ hvg q A hA_inr hsh _ r₀.1 _ _ hqep0 hsync0)
  · rw [hp1] at hsync0
    exact run_coupled shift? hshift hD hℓ hvg q A hA_inr hsh _ r₀.1 _ _ hqep0 hsync0

section SlotLocalEquiv

variable {T Sig K I : Type}

private theorem off_sampleOrSlot [SampleableType K] (M_sess sIdx : ℕ) (st : LocalSlotState T Sig K I) :
    OffZeroBound (sessOffRange M_sess) (fun _ => True) ((sampleOrSlot M_sess sIdx).run st) := by
  dsimp only [sampleOrSlot]; rw [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hc : (decide (sIdx < M_sess) && !st.usedSlot sIdx) = true
  · have hlt : sIdx < M_sess := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1
    have hoff : sessOffRange M_sess (.inr ⟨sIdx, ()⟩ : (unifSpec + multiSessSpec (keySlotSpec K)).Domain) = false := by
      simp [sessOffRange, Nat.not_le.mpr hlt]
    simp only [hc, ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_lift, pure_bind]
    exact (OffZeroBound.query_false hoff).bind fun _ _ => OffZeroBound.pure trivial
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact off_lift_sampleT (sessOffRange M_sess) (fun _ => rfl) K (fun _ => True) st trivial

private theorem off_lookupSlotFL [DecidableEq I] [SampleableType K]
    (M_sess : ℕ) (Ik : I) (st : LocalSlotState T Sig K I) :
    OffZeroBound (sessOffRange M_sess) (fun _ => True) ((lookupSlotFL M_sess Ik).run st) := by
  dsimp only [lookupSlotFL]; rw [StateT.run_bind, StateT.run_get, pure_bind]; split
  · exact OffZeroBound.pure trivial
  · rw [StateT.run_bind]
    refine (off_sampleOrSlot M_sess _ st).bind fun _ _ => ?_
    simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact OffZeroBound.pure trivial

private theorem off_regSessSlot [DecidableEq I] (M_sess : ℕ) (Ik : I) (st : LocalSlotState T Sig K I) :
    OffZeroBound (sessOffRange M_sess) (fun _ => True) ((regSessSlot Ik).run st) := by
  dsimp only [regSessSlot]; rw [StateT.run_bind, StateT.run_get, pure_bind]
  split <;> simp only [StateT.run_pure, StateT.run_bind, StateT.run_modify, pure_bind] <;> exact OffZeroBound.pure trivial

private theorem off_regSessOfSlot [DecidableEq I] (M_sess : ℕ) (sid : Option I) (st : LocalSlotState T Sig K I) :
    OffZeroBound (sessOffRange M_sess) (fun _ => True) ((regSessOfSlot sid).run st) := by
  cases sid with
  | none => exact OffZeroBound.pure trivial
  | some Ik =>
    dsimp only [regSessOfSlot]; rw [map_eq_bind_pure_comp, StateT.run_bind]
    exact (off_regSessSlot M_sess Ik st).bind fun _ _ => OffZeroBound.pure trivial

private theorem off_rootSlotL {KR : Type} [DecidableEq I] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (mo : Mode) (M_sess ep : ℕ) (Ik : I) (σ : Sig)
    (st : LocalSlotState T Sig K I) :
    OffZeroBound (sessOffRange M_sess) (fun _ => True) ((rootSlotL prng mo M_sess ep Ik σ).run st) := by
  dsimp only [rootSlotL]; split
  · exact OffZeroBound.pure trivial
  · split
    · split
      · rw [StateT.run_bind]
        refine (off_lift_sampleT (sessOffRange M_sess) (fun _ => rfl) I (fun _ => True) st trivial).bind fun p1 _ => ?_
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        exact (off_sampleOrSlot M_sess _ p1.2).bind fun _ _ => OffZeroBound.pure trivial
      · rw [StateT.run_bind]; exact (off_lookupSlotFL M_sess Ik st).bind fun _ _ => OffZeroBound.pure trivial
    · split
      · rw [StateT.run_bind]
        exact (off_lift_sampleT (sessOffRange M_sess) (fun _ => rfl) I (fun _ => True) st trivial).bind fun _ _ => OffZeroBound.pure trivial
      · exact OffZeroBound.pure trivial

private def LazySlotSyncPaper (hLoc : LState T Sig K I) (st : LocalSlotState T Sig K I)
    (tbl : ℕ → Option K) : Prop :=
  st.loc = hLoc ∧ ∀ i, st.usedSlot i = false → tbl i = none

private theorem eqDist_sampleOrSlot [SampleableType K] (M_sess sIdx : ℕ)
    {hLoc : LState T Sig K I} {st : LocalSlotState T Sig K I} {tbl : ℕ → Option K}
    (hsync : LazySlotSyncPaper hLoc st tbl) :
    EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ LazySlotSyncPaper z₁.2 z₂.1.2 z₂.2)
      (simulateQ lImpl ((StateT.lift (sampleT (tspec := nilSpec) K)).run hLoc))
      ((simulateQ (lazyKeyImpl K) ((sampleOrSlot M_sess sIdx).run st)).run tbl) := by
  by_cases hc : (decide (sIdx < M_sess) && !st.usedSlot sIdx) = true
  · have hus : st.usedSlot sIdx = false := by simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc; exact hc.2
    have hL : simulateQ lImpl ((StateT.lift (sampleT (tspec := nilSpec) K)).run hLoc) =
        (($ᵗ K : ProbComp K) >>= fun k => pure (k, hLoc)) := by
      simp [StateT.run_lift, simulateQ_bind, simulateQ_pure, _root_.CryptoGames.SM.Construction.AuthL11.simulateQ_lImpl_sampleT]
    have hR : (sampleOrSlot M_sess sIdx).run st =
        (liftM (OracleSpec.query (spec := unifSpec + multiSessSpec (keySlotSpec K)) (.inr ⟨sIdx, ()⟩)) >>=
          fun k => pure ((k : K), { st with usedSlot := Function.update st.usedSlot sIdx true })) := by
      simp only [sampleOrSlot, hc, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_modify, pure_bind]; rfl
    rw [hL, hR]
    refine eqDist_keySlot_fresh (R := LazySlotSyncPaper) (hsync.2 sIdx hus) fun _ => ⟨hsync.1, fun i hi => ?_⟩
    by_cases his : i = sIdx
    · subst his; simp at hi
    · simp only [Function.update_of_ne his] at hi ⊢; exact hsync.2 i hi
  · dsimp only [sampleOrSlot]; rw [StateT.run_bind, StateT.run_get, pure_bind]
    simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact eqDist_sampleT_lazyKey hsync

private theorem eqDist_lookupSlotFL [DecidableEq I] [SampleableType K] (M_sess : ℕ) (Ik : I)
    {hLoc : LState T Sig K I} {st : LocalSlotState T Sig K I} {tbl : ℕ → Option K}
    (hsync : LazySlotSyncPaper hLoc st tbl) :
    EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ LazySlotSyncPaper z₁.2 z₂.1.2 z₂.2)
      (simulateQ lImpl ((lookupFL Ik).run hLoc))
      ((simulateQ (lazyKeyImpl K) ((lookupSlotFL M_sess Ik).run st)).run tbl) := by
  dsimp only [lookupFL, lookupSlotFL]
  rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind, hsync.1]
  cases hLoc.table.lookup Ik with
  | some k => exact EqDistRel.pure ⟨rfl, hsync⟩
  | none =>
    simp only [StateT.run_bind, simulateQ_bind]
    refine (eqDist_sampleOrSlot M_sess hLoc.sessions.length hsync).bind ?_
    rintro ⟨k₁, s₁⟩ ⟨⟨k₂, s₂⟩, tbl'⟩ ⟨hk, hs'⟩; dsimp only at hk hs'; subst hk
    simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
    exact EqDistRel.pure ⟨rfl, by simp [hs'.1], hs'.2⟩

private theorem eqDist_regSessOfSlot [DecidableEq I] [SampleableType K] (sid : Option I)
    {hLoc : LState T Sig K I} {st : LocalSlotState T Sig K I} {tbl : ℕ → Option K}
    (hsync : LazySlotSyncPaper hLoc st tbl) :
    EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ LazySlotSyncPaper z₁.2 z₂.1.2 z₂.2)
      (simulateQ lImpl ((regSessOf sid).run hLoc))
      ((simulateQ (lazyKeyImpl K) ((regSessOfSlot sid).run st)).run tbl) := by
  cases sid with
  | none => exact EqDistRel.pure ⟨rfl, hsync⟩
  | some Ik =>
    dsimp only [regSessOf, regSessOfSlot, regSess, regSessSlot]
    rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hsync.1]
    split_ifs <;> simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure] <;>
      exact EqDistRel.pure ⟨rfl, by simp [hsync.1], hsync.2⟩

private theorem eqDist_rootSlotL {KR : Type} [DecidableEq I] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (mo : Mode) (M_sess ep : ℕ) (Ik : I) (σ : Sig)
    {hLoc : LState T Sig K I} {st : LocalSlotState T Sig K I} {tbl : ℕ → Option K}
    (hsync : LazySlotSyncPaper hLoc st tbl) :
    EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ LazySlotSyncPaper z₁.2 z₂.1.2 z₂.2)
      (simulateQ lImpl ((rootL prng mo ep Ik σ).run hLoc))
      ((simulateQ (lazyKeyImpl K) ((rootSlotL prng mo M_sess ep Ik σ).run st)).run tbl) := by
  dsimp only [rootL, rootSlotL]; split
  · exact EqDistRel.pure ⟨rfl, hsync⟩
  · split
    · split
      · simp only [StateT.run_bind, simulateQ_bind]
        refine (eqDist_sampleT_lazyKey hsync).bind ?_
        rintro ⟨Ir₁, s₁⟩ ⟨⟨Ir₂, s₂⟩, tbl₁⟩ ⟨hIr, hs₁⟩; subst hIr
        simp only [StateT.run_bind, StateT.run_get, pure_bind, simulateQ_bind]
        refine (eqDist_sampleOrSlot M_sess s₂.loc.sessions.length hs₁).bind ?_
        rintro ⟨k₁, s₂'⟩ ⟨⟨k₂, st₂'⟩, tbl₂⟩ ⟨hk, hs₂⟩; subst hk; exact EqDistRel.pure ⟨rfl, hs₂⟩
      · simp only [StateT.run_bind, simulateQ_bind]
        refine (eqDist_lookupSlotFL M_sess Ik hsync).bind ?_
        rintro ⟨k₁, s₁⟩ ⟨⟨k₂, s₂⟩, tbl₁⟩ ⟨hk, hs₁⟩; subst hk; exact EqDistRel.pure ⟨rfl, hs₁⟩
    · split
      · simp only [StateT.run_bind, simulateQ_bind]
        refine (eqDist_sampleT_lazyKey hsync).bind ?_
        rintro ⟨Ir₁, s₁⟩ ⟨⟨Ir₂, s₂⟩, tbl₁⟩ ⟨hIr, hs₁⟩; subst hIr; exact EqDistRel.pure ⟨rfl, hs₁⟩
      · exact EqDistRel.pure ⟨rfl, hsync⟩

section SlotLocalScheme

variable {KC KR Γ SS RS M E CCoins : Type}
  [DecidableEq T] [DecidableEq I] [SampleableType CCoins] [SampleableType I] [SampleableType K]
  (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E)

private theorem hooksSlotLocal_inRange (mo : Mode) (M_sess : ℕ) :
    HooksInRange (sessOffRange M_sess) (fun _ _ => True) (fun _ => True) (fun _ => True)
      (hooksSlotLocal cka prng fs mo M_sess) where
  hInl _ := rfl
  mono _ _ := trivial
  startSend _ _ _ ep γ σ r0 st _ _ := by
    dsimp only [hooksSlotLocal]
    have hrest : ∀ c (st1 : LocalSlotState T Sig K I), OffZeroBound (sessOffRange M_sess)
          (fun z => True ∧ ∀ γ' T' σ' ssv, z.1 = some (γ', T', σ', ssv) → True)
          ((do
            let cc := cka.send γ c
            let (σ', k, sid) ← rootSlotL prng mo M_sess ep cc.2.2 σ
            let idx? ← regSessOfSlot sid
            modify fun s => { s with loc := { s.loc with cache := Function.update s.loc.cache ep (some (cc.2.1, σ', k, idx?)) } }
            return some (cc.1, cc.2.1, σ', (fs.initSender k, idx?)) : SlotHM T Sig K I _).run st1) := fun c st1 => by
      rw [StateT.run_bind]
      refine (off_rootSlotL prng mo M_sess ep _ σ st1).bind fun ⟨⟨_, _, sid⟩, st2⟩ _ => ?_
      rw [StateT.run_bind]
      refine (off_regSessOfSlot M_sess sid st2).bind fun _ _ => ?_
      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
      exact OffZeroBound.pure ⟨trivial, fun _ _ _ _ _ => trivial⟩
    cases r0 with
    | none => rw [StateT.run_bind]; exact (off_lift_sampleT (sessOffRange M_sess) (fun _ => rfl) CCoins (fun _ => True) st trivial).bind fun p1 _ => hrest p1.1 p1.2
    | some c => simp only [pure_bind]; exact hrest c st
  startRecv _ _ _ ep γ σ Tn st _ _ := by
    dsimp only [hooksSlotLocal]; rw [StateT.run_bind, StateT.run_get, pure_bind]
    have hmiss : OffZeroBound (sessOffRange M_sess)
        (fun z => True ∧ ∀ γ' σ' rsv, z.1 = some (some (γ', σ', rsv)) → True)
        ((if mo.auth && ep = mo.tStar then
            if mo.tL.isSome && mo.tStar = mo.tH then return none
            else
              let kk := cka.receive γ Tn
              do let k' ← lookupSlotFL M_sess kk.2; let idx ← regSessSlot kk.2
                 return some (some (kk.1, (prng.up σ kk.2).1, (fs.initReceiver k', some idx)))
          else return some none : SlotHM T Sig K I _).run st) := by
      split
      · split
        · exact OffZeroBound.pure ⟨trivial, fun _ _ _ _ => trivial⟩
        · rw [StateT.run_bind]; refine (off_lookupSlotFL M_sess _ st).bind fun p1 _ => ?_
          rw [StateT.run_bind]; exact (off_regSessSlot M_sess _ p1.2).bind fun _ _ => OffZeroBound.pure ⟨trivial, fun _ _ _ _ => trivial⟩
      · exact OffZeroBound.pure ⟨trivial, fun _ _ _ _ => trivial⟩
    cases st.loc.cache ep with
    | none => exact hmiss
    | some v =>
      rcases v with ⟨Tc, _, _, _⟩
      by_cases hTc : Tc = Tn <;> simp only [hTc, ↓reduceIte, StateT.run_pure]
      · exact OffZeroBound.pure ⟨trivial, fun _ _ _ _ => trivial⟩
      · exact hmiss
  fsSend _ _ _ _ _ _ _ _ _ _ _ := OffZeroBound.pure ⟨trivial, fun _ _ _ => trivial⟩
  fsRecv _ _ _ _ rsv hdr e _ _ _ _ := by
    dsimp only [hooksSlotLocal]
    cases fs.receive rsv.1 hdr e with
    | none => exact OffZeroBound.pure ⟨trivial, fun _ _ _ _ => trivial⟩
    | some _ => simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact OffZeroBound.pure ⟨trivial, fun _ _ _ _ => trivial⟩
  commit _ _ _ _ _ _ _ _ _ := OffZeroBound.pure ⟨trivial, fun _ _ => ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩⟩
  reveal _ _ _ _ _ _ _ _ := OffZeroBound.pure trivial

private theorem hooksSlotLocal_eqDist (mo : Mode) (M_sess : ℕ) :
    HooksEqDist (fun _ => LazySlotSyncPaper) (hooksLocal cka prng fs mo)
      (hooksSlotLocal cka prng fs mo M_sess) where
  mono _ h := h
  startSend _ _ _ ep γ σ r0 h₁ h₂ tbl _ hR := by
    dsimp only [hooksLocal, hooksSlotLocal]
    have hrest : ∀ c s₁ s₂ tbl₁, LazySlotSyncPaper s₁ s₂ tbl₁ →
        EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ LazySlotSyncPaper z₁.2 z₂.1.2 z₂.2)
          (simulateQ lImpl ((do
              let cc := cka.send γ c; let (σ', k, sid) ← rootL prng mo ep cc.2.2 σ; let idx? ← regSessOf sid
              modify fun s => { s with cache := Function.update s.cache ep (some (cc.2.1, σ', k, idx?)) }
              return some (cc.1, cc.2.1, σ', (fs.initSender k, idx?)) : HM nilSpec (LState T Sig K I) _).run s₁))
          ((simulateQ (lazyKeyImpl K) ((do
              let cc := cka.send γ c; let (σ', k, sid) ← rootSlotL prng mo M_sess ep cc.2.2 σ; let idx? ← regSessOfSlot sid
              modify fun s => { s with loc := { s.loc with cache := Function.update s.loc.cache ep (some (cc.2.1, σ', k, idx?)) } }
              return some (cc.1, cc.2.1, σ', (fs.initSender k, idx?)) : SlotHM T Sig K I _).run s₂)).run tbl₁) := fun c s₁ s₂ tbl₁ hs₁ => by
      simp only [StateT.run_bind, simulateQ_bind]
      refine (eqDist_rootSlotL prng mo M_sess ep _ σ hs₁).bind ?_
      rintro ⟨⟨σ₁, k₁, sid₁⟩, s₂'⟩ ⟨⟨⟨σ₂, k₂, sid₂⟩, st₂'⟩, tbl₂⟩ ⟨hp, hs₂⟩
      rcases Prod.mk.inj hp with ⟨rfl, hp2⟩; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
      simp only [StateT.run_bind, simulateQ_bind]
      refine (eqDist_regSessOfSlot sid₁ hs₂).bind ?_
      rintro ⟨i₁, s₃⟩ ⟨⟨i₂, st₃⟩, tbl₃⟩ ⟨hi, hs₃⟩; dsimp only at hi hs₃; subst hi
      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
      exact EqDistRel.pure ⟨rfl, by simp [hs₃.1], hs₃.2⟩
    cases r0 with
    | none =>
      rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
      refine (eqDist_sampleT_lazyKey hR).bind ?_
      rintro ⟨c₁, s₁⟩ ⟨⟨c₂, s₂⟩, tbl₁⟩ ⟨hc, hs₁⟩; dsimp only at hc hs₁; subst hc; exact hrest c₁ s₁ s₂ tbl₁ hs₁
    | some c => simp only [pure_bind]; exact hrest c h₁ h₂ tbl hR
  startRecv _ _ _ ep γ σ Tn h₁ h₂ tbl _ hR := by
    dsimp only [hooksLocal, hooksSlotLocal]
    rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind, hR.1]
    have hmiss : EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ LazySlotSyncPaper z₁.2 z₂.1.2 z₂.2)
        (simulateQ lImpl ((if mo.auth && ep = mo.tStar then
              if mo.tL.isSome && mo.tStar = mo.tH then return none
              else
                let kk := cka.receive γ Tn
                do let k' ← lookupFL kk.2; let idx ← regSess kk.2
                   return some (some (kk.1, (prng.up σ kk.2).1, (fs.initReceiver k', some idx)))
            else return some none : HM nilSpec (LState T Sig K I) _).run h₁))
        ((simulateQ (lazyKeyImpl K) ((if mo.auth && ep = mo.tStar then
              if mo.tL.isSome && mo.tStar = mo.tH then return none
              else
                let kk := cka.receive γ Tn
                do let k' ← lookupSlotFL M_sess kk.2; let idx ← regSessSlot kk.2
                   return some (some (kk.1, (prng.up σ kk.2).1, (fs.initReceiver k', some idx)))
            else return some none : SlotHM T Sig K I _).run h₂)).run tbl) := by
      split
      · split
        · exact EqDistRel.pure ⟨rfl, hR⟩
        · simp only [StateT.run_bind, simulateQ_bind]
          refine (eqDist_lookupSlotFL M_sess _ hR).bind ?_
          rintro ⟨k₁, s₁⟩ ⟨⟨k₂, s₂⟩, tbl₁⟩ ⟨hk, hs₁⟩; dsimp only at hk hs₁; subst hk
          dsimp only [regSess, regSessSlot]; simp only [StateT.run_bind, StateT.run_get, pure_bind, hs₁.1]
          split_ifs <;> simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure] <;>
            exact EqDistRel.pure ⟨rfl, by simp [hs₁.1], hs₁.2⟩
      · exact EqDistRel.pure ⟨rfl, hR⟩
    cases h₁.cache ep with
    | none => exact hmiss
    | some v =>
      rcases v with ⟨Tc, _, _, _⟩
      by_cases hTc : Tc = Tn <;> simp only [hTc, ↓reduceIte, StateT.run_pure, simulateQ_pure]
      · exact EqDistRel.pure ⟨rfl, hR⟩
      · exact hmiss
  fsSend _ _ _ _ _ _ _ _ _ _ _ hR := EqDistRel.pure ⟨rfl, hR⟩
  fsRecv _ _ _ _ rsv hdr e _ h₁ h₂ tbl hR := by
    dsimp only [hooksLocal, hooksSlotLocal]
    cases fs.receive rsv.1 hdr e with
    | none => exact EqDistRel.pure ⟨rfl, hR⟩
    | some _ => simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, by simp [hR.1], hR.2⟩
  commit_pure _ _ _ new := ⟨some new, rfl, rfl⟩
  reveal _ _ _ _ _ _ _ hR := EqDistRel.pure ⟨rfl, hR⟩

variable [DecidableEq M] [DecidableEq E] [Inhabited E] [SampleableType KR] [SampleableType KC]

private theorem localAuthDFPaperSlot_offRange (shift? : Option ℕ)
    (lam : I) (Δcka qep M_sess q : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) (hq : MakesAtMostQueriesDF A q) :
    (localAuthDFPaperSlot shift? cka prng fs lam Δcka qep M_sess tL t A).IsQueryBoundP
      (fun u => sessOffRange M_sess u = true) 0 := by
  have hA : A.IsQueryBoundP (fun x => x.isRight = true) q :=
    hq.of_imp fun x hx => by cases x <;> [cases hx; rfl]
  apply OffZeroBound.to_isQueryBoundP (post := fun _ => True)
  let mo : Mode := ⟨true, tL, t⟩
  have hInit : OffZeroBound (sessOffRange M_sess) (fun _ => True) ((initSlotLocal cka prng fs lam mo M_sess).run {}) := by
    dsimp only [initSlotLocal]; rw [StateT.run_bind]
    refine (off_lift_sampleT (sessOffRange M_sess) (fun _ => rfl) KR (fun _ => True) ({} : LocalSlotState T Sig K I) trivial).bind fun p1 _ => ?_
    rw [StateT.run_bind]
    refine (off_lift_sampleT (sessOffRange M_sess) (fun _ => rfl) KC (fun _ => True) p1.2 trivial).bind fun p2 _ => ?_
    rw [StateT.run_bind]
    refine (off_rootSlotL prng mo M_sess 0 lam _ p2.2).bind fun ⟨⟨_, _, sid⟩, st3⟩ _ => ?_
    rw [StateT.run_bind]; exact (off_regSessOfSlot M_sess sid st3).bind fun _ _ => OffZeroBound.pure trivial
  dsimp only [localAuthDFPaperSlot]
  refine hInit.bind fun r _ => ?_
  rcases r with ⟨_ | ⟨vA, vB⟩, h⟩
  · exact OffZeroBound.pure trivial
  · exact (hooksInRange_implEDFOpt_ok (hooksSlotLocal_inRange cka prng fs mo M_sess) shift?
      (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy q A hA _
      ⟨fun _ => ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩, trivial⟩).bind fun _ _ => OffZeroBound.pure trivial

private def localAuthDFOpt (shift? : Option ℕ) (lam : I) (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) : ProbComp Bool := do
  let mo : Mode := ⟨true, tL, t⟩
  let (vs, h) ← simulateQ lImpl ((initLocal cka prng fs lam mo).run {})
  match vs with
  | none => return false
  | some (vA, vB) =>
    let g : Ctx Γ T Sig (SS × Option ℕ) (RS × Option ℕ) M E :=
      { st := fun P => match P with | .A => vA | .B => vB, b := false }
    let r ← simulateQ lImpl
      ((simulateQ (implEDFOpt shift? (hooksLocal cka prng fs mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) A).run { g, h })
    pure (authOut (2 + Δcka) mo.policy r.2)

private theorem localAuthDFOpt_eq_eager_ks (shift? : Option ℕ) (lam : I) (k0 : K)
    (Δcka qep M_sess q : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) (hq : MakesAtMostQueriesDF A q) :
    𝒟[localAuthDFOpt cka prng fs shift? lam Δcka qep tL t A] =
      𝒟[Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow.sampleVec
          ($ᵗ K : ProbComp K) k0 M_sess >>= fun ks =>
          simulateQ (keySlotFixedImpl ks) (localAuthDFPaperSlot shift? cka prng fs lam Δcka qep M_sess tL t A)] := by
  let mo : Mode := ⟨true, tL, t⟩
  have hInit : EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ LazySlotSyncPaper z₁.2 z₂.1.2 z₂.2)
      (simulateQ lImpl ((initLocal cka prng fs lam mo).run {}))
      ((simulateQ (lazyKeyImpl K) ((initSlotLocal cka prng fs lam mo M_sess).run {})).run (fun _ => none)) := by
    dsimp only [initLocal, initSlotLocal]
    rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
    refine (eqDist_sampleT_lazyKey (K := K) (α := KR) (R := LazySlotSyncPaper)
      (⟨rfl, fun _ _ => rfl⟩ : LazySlotSyncPaper ({} : LState T Sig K I) ({} : LocalSlotState T Sig K I) (fun _ => none))).bind ?_
    rintro ⟨kr₁, s₁⟩ ⟨⟨kr₂, st₁⟩, tbl₁⟩ ⟨hkr, hs₁⟩; dsimp only at hkr hs₁; subst hkr
    rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
    refine (eqDist_sampleT_lazyKey (K := K) (α := KC) hs₁).bind ?_
    rintro ⟨kc₁, s₂⟩ ⟨⟨kc₂, st₂⟩, tbl₂⟩ ⟨hkc, hs₂⟩; dsimp only at hkc hs₂; subst hkc
    rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
    refine (eqDist_rootSlotL prng mo M_sess 0 lam _ hs₂).bind ?_
    rintro ⟨⟨σ₁, k₁, sid₁⟩, s₃⟩ ⟨⟨⟨σ₂, k₂, sid₂⟩, st₃⟩, tbl₃⟩ ⟨hp, hs₃⟩
    rcases Prod.mk.inj hp with ⟨rfl, hp2⟩; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
    rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
    refine (eqDist_regSessOfSlot sid₁ hs₃).bind ?_
    rintro ⟨i₁, s₄⟩ ⟨⟨i₂, st₄⟩, tbl₄⟩ ⟨hi, hs₄⟩; dsimp only at hi hs₄; subst hi; exact EqDistRel.pure ⟨rfl, hs₄⟩
  have hLazy : 𝒟[localAuthDFOpt cka prng fs shift? lam Δcka qep tL t A] =
      𝒟[Prod.fst <$> (simulateQ (lazyKeyImpl K)
        (localAuthDFPaperSlot shift? cka prng fs lam Δcka qep M_sess tL t A)).run (fun _ => none)] := by
    dsimp only [localAuthDFOpt, localAuthDFPaperSlot]; rw [map_eq_bind_pure_comp]
    simp only [Function.comp_def, simulateQ_bind, StateT.run_bind, bind_assoc]
    refine hInit _ _ ?_
    rintro ⟨vsL, hL⟩ ⟨⟨vsR, st0⟩, tbl0⟩ ⟨hvs, hs0⟩; dsimp only at hvs hs0; subst hvs
    rcases vsL with _ | ⟨vA, vB⟩
    · simp
    · simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
      exact implEDFOpt_eqDist (hooksSlotLocal_eqDist cka prng fs mo M_sess) shift?
        (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy A
        { st := fun P => match P with | .A => vA | .B => vB, b := false } false hL st0 tbl0 hs0
        _ _ fun ⟨_, esL⟩ ⟨⟨_, esR⟩, _⟩ h => by dsimp only at h; simp [authOut, h.2.1, h.2.2.1]
  rw [hLazy,
    Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow.keySlot_lazy_eq_eager k0 M_sess
      (localAuthDFPaperSlot shift? cka prng fs lam Δcka qep M_sess tL t A)
      (localAuthDFPaperSlot_offRange cka prng fs shift? lam Δcka qep M_sess q tL t A hq)]
  exact evalDist_bind_congr _ _ _ fun ks => by rw [simulateQ_sessLift_keySlotImpl_fst]

private theorem redFSAuthDFOptMulti_none_eq (lam : I) (Δcka qep : ℕ) (la : Bool)
    (tL : Option ℕ) (t : ℕ) (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    redFSAuthDFOptMulti none cka prng fs lam Δcka qep la tL t A =
      redFSAuthDFPaperMulti cka prng fs lam Δcka qep la tL t A := by
  unfold redFSAuthDFOptMulti redFSAuthDFPaperMulti _root_.CryptoGames.SM.Construction.runFSMultiDFPaper
  simp only [bind_assoc]; rfl

private theorem redFSAuthDFOptMulti_some_eq (lam : I) (Δcka qep l t : ℕ) (la : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    redFSAuthDFOptMulti (some l) cka prng fs lam Δcka qep la (some (l - 1)) t A =
      redFSAuthDFShiftedPaperMulti cka prng fs lam Δcka qep l t la A := by
  unfold redFSAuthDFOptMulti redFSAuthDFShiftedPaperMulti
    Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2.redFSAuthDFShiftedPaperMultiGen
    Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2.runFSMultiDFShiftedPaper
  simp only [Bool.not_true, bind_assoc]; rfl

private theorem localAuthDFOpt_none_eq (lam : I) (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    localAuthDFOpt cka prng fs none lam Δcka qep tL t A =
      _root_.CryptoGames.SM.Construction.AuthL11.localAuthDFPaper cka prng fs lam Δcka qep tL t A := by
  unfold localAuthDFOpt _root_.CryptoGames.SM.Construction.AuthL11.localAuthDFPaper
    _root_.CryptoGames.SM.Construction.AuthL11.runLocDFPaper implEDFOpt
  dsimp only; congr 1; funext ⟨vs, h⟩; rcases vs with _ | ⟨vA, vB⟩ <;> rfl

private theorem localAuthDFOpt_some_eq (lam : I) (Δcka qep l : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    localAuthDFOpt cka prng fs (some l) lam Δcka qep tL t A =
      _root_.CryptoGames.SM.Construction.DeliverForge.localAuthDFShiftedPaper cka prng fs lam Δcka qep l tL t A := by
  unfold localAuthDFOpt _root_.CryptoGames.SM.Construction.DeliverForge.localAuthDFShiftedPaper
    _root_.CryptoGames.SM.Construction.DeliverForge.runLocDFShiftedPaper implEDFOpt
  dsimp only; congr 1; funext ⟨vs, h⟩; rcases vs with _ | ⟨vA, vB⟩ <;> rfl

end SlotLocalScheme

end SlotLocalEquiv

private theorem outer_slot_and_multiSessReal_bridge
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (shift? : Option ℕ)
    (ℓ : ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (hℓ : ℓ < 10 ^ 6)
    (q Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) tL t = true)
    (hshift : ∀ l, shift? = some l → l < t)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q)
    (hsh : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A)
    (hRedOff : ∀ la, (redFSAuthDFOptMulti shift? (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep la tL t A).IsQueryBoundP
      (fun u => sessOffRange (2 * q + 2) u = true) 0) :
    let Adv := fun la =>
      multiSessPubToAD protoSignalCodec
        (redFSAuthDFOptMulti shift? (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep la tL t A)
    𝒟[localAuthDFOpt (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) shift? lam Δcka qep tL t A] {true} ≤
      multiSessRealWinProb C ℓ encT idOf Adv false +
        multiSessRealWinProb C ℓ encT idOf Adv true := by
  intro Adv
  let M_sess := 2 * q + 2
  let cka := dhScheme Dh; let prng := rootPRNG C.F encPt
  let fs := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
  refine le_multiSessRealWinProb_of_perKey C ℓ encT idOf Adv _
    (fun ks => simulateQ (keySlotFixedImpl ks) (localAuthDFPaperSlot shift? cka prng fs lam Δcka qep M_sess tL t A))
    M_sess 0
    (by rw [localAuthDFOpt_eq_eager_ks cka prng fs shift? lam 0 Δcka qep M_sess q tL t A hq])
    (fun la => Computational.Proofs.E2E.SessionAuthPubToAD.multiSessPubToAD_offRange protoSignalCodec _ M_sess (hRedOff la))
    fun ks bs => by
      dsimp only [Adv]
      rw [Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow.simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl,
        Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow.simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl]
      exact localAuthDFPaper_perKey_coupling shift? ℓ C Dh hD encPt encT idOf lam hℓ
        q M_sess Δcka qep (by omega) tL t hvg hshift A hq hsh ks bs

end

end Computational.Proofs.E2E.SessionAuthMultiRealPaper

namespace Computational.Proofs.E2E.SessionAuthMultiReal

public section

open scoped ENNReal MeasureTheory
open OracleSpec OracleComp
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme AEADScheme)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.Ratchet (RootKey rootPRNG)
open _root_.CryptoGames.SM (authLosingConditionsAvoided lastLeakGuessAdmissible)
open _root_.CryptoGames.SM.Construction (Header
  redFSAuthDFPaperMulti redFSAuthDFPaperMultiBucket)
open _root_.CryptoGames.SM.Construction.DeliverForge (AdversaryDF SchemeAdversaryDF
  MakesAtMostQueriesDF bucketAuthCfg engRunDFPaperBucket
  hooksLocalBucket initLocalBucket localAuthDFShiftedPaper)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart dummyKey lFS)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 (SendMsgsOkDF)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (lazyInit sessLift multiSessSpec)
open _root_.CryptoVerification.E2E.Signed.SessionFS (fsInit fsImpl)
open Computational.Proofs.E2E.SessionAuthBridge (multiSessPubToAD)
open Computational.Proofs.SessionCostedFig8.TopAssembly (multiSessRealWinProb)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (redFSAuthDFShiftedPaperMulti)

section LibsignalBridges

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt)

/-- Unshifted single-epoch (`AuthL11.localAuthDFPaper`) post-PRNG local game bounded by the two-mode
(`la = false` + `la = true`) `multiSessRealWinProb` of `redFSAuthDFPaperMulti`. -/
theorem localAuthDFPaper_le_multiSessRealWinProb (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (_hinj : Function.Injective encT) (_hdum : ∀ T, encT T ≠ dummyKey)
    (idOf : Party → IdentityKey) (lam : Pt) (hℓ : ℓ < 10 ^ 6)
    (q Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q)
    (hsh : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) :
    let Adv := fun la =>
      multiSessPubToAD protoSignalCodec
        (redFSAuthDFPaperMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep la tL t A)
    𝒟[_root_.CryptoGames.SM.Construction.AuthL11.localAuthDFPaper (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep tL t A] {true} ≤
      multiSessRealWinProb C ℓ encT idOf Adv false +
        multiSessRealWinProb C ℓ encT idOf Adv true := by
  intro Adv
  cases hvg : lastLeakGuessAdmissible (2 + Δcka) tL t with
  | false =>
    rw [Computational.Proofs.E2E.SessionAuthMultiRealPaperAux.localAuthDFPaper_eq_zero_of_not_validGuess
      (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep tL t hvg A]
    exact zero_le
  | true =>
    have hEq := fun la => Computational.Proofs.E2E.SessionAuthMultiRealPaper.redFSAuthDFOptMulti_none_eq
      (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep la tL t A
    have hL := Computational.Proofs.E2E.SessionAuthMultiRealPaper.localAuthDFOpt_none_eq
      (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep tL t A
    have hOff : ∀ la, (Computational.Proofs.E2E.SessionAuthMultiRealPaper.redFSAuthDFOptMulti none
        (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep la tL t A).IsQueryBoundP
        (fun u => _root_.CryptoVerification.E2E.Signed.SessionRouter.sessOffRange (2 * q + 2) u = true) 0 := fun la => by
      rw [hEq la]
      exact Computational.Proofs.E2E.SessionAuthMultiRealPaperAux.redFSAuthDFPaperMulti_offRange_gen
        (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam q (2 * q + 2) (by omega) Δcka qep la tL t A hq
    have hB := Computational.Proofs.E2E.SessionAuthMultiRealPaper.outer_slot_and_multiSessReal_bridge
      none ℓ C Dh hD encPt encT idOf lam hℓ q Δcka qep tL t hvg (fun _ h => by cases h) A hq hsh hOff
    have hAdv : (fun la => multiSessPubToAD protoSignalCodec
        (Computational.Proofs.E2E.SessionAuthMultiRealPaper.redFSAuthDFOptMulti none
          (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep la tL t A)) = Adv := by
      funext la; dsimp only [Adv]; rw [hEq la]
    rw [hL, hAdv] at hB
    exact hB

/-- Shifted single-epoch (`localAuthDFShiftedPaper`, `B2`) post-PRNG local game bounded by the two-mode
(`la = false` + `la = true`) `multiSessRealWinProb` of `redFSAuthDFShiftedPaperMulti`. -/
theorem localAuthDFShiftedPaper_le_multiSessRealWinProb_impl (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (_hinj : Function.Injective encT) (_hdum : ∀ T, encT T ≠ dummyKey)
    (idOf : Party → IdentityKey) (lam : Pt) (hℓ : ℓ < 10 ^ 6)
    (q Δcka qep l t : ℕ) (ht3 : 2 + Δcka ≤ t) (hl : l = t - (1 + Δcka))
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q)
    (hsh : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) :
    let Adv := fun la =>
      multiSessPubToAD protoSignalCodec
        (redFSAuthDFShiftedPaperMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep l t la A)
    𝒟[localAuthDFShiftedPaper (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep l (some (l - 1)) t A] {true} ≤
      multiSessRealWinProb C ℓ encT idOf Adv false +
        multiSessRealWinProb C ℓ encT idOf Adv true := by
  intro Adv
  have hvg : lastLeakGuessAdmissible (2 + Δcka) (some (l - 1)) t = true := by
    simp [lastLeakGuessAdmissible, _root_.CryptoGames.SM.healedBy]; omega
  have hshift : ∀ l', some l = some l' → l' < t := fun l' h => by cases h; omega
  have hEq := fun la => Computational.Proofs.E2E.SessionAuthMultiRealPaper.redFSAuthDFOptMulti_some_eq
    (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
    (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep l t la A
  have hL := Computational.Proofs.E2E.SessionAuthMultiRealPaper.localAuthDFOpt_some_eq
    (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
    (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep l (some (l - 1)) t A
  have hOff : ∀ la, (Computational.Proofs.E2E.SessionAuthMultiRealPaper.redFSAuthDFOptMulti (some l)
      (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep la (some (l - 1)) t A).IsQueryBoundP
      (fun u => _root_.CryptoVerification.E2E.Signed.SessionRouter.sessOffRange (2 * q + 2) u = true) 0 := fun la => by
    rw [hEq la]
    exact Computational.Proofs.E2E.SessionAuthMultiRealPaperAux.redFSAuthDFShiftedPaperMulti_offRange_gen
      (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam q (2 * q + 2) Δcka qep l t
      (by omega) (by omega) la A hq
  have hB := Computational.Proofs.E2E.SessionAuthMultiRealPaper.outer_slot_and_multiSessReal_bridge
    (some l) ℓ C Dh hD encPt encT idOf lam hℓ q Δcka qep (some (l - 1)) t hvg hshift A hq hsh hOff
  have hAdv : (fun la => multiSessPubToAD protoSignalCodec
      (Computational.Proofs.E2E.SessionAuthMultiRealPaper.redFSAuthDFOptMulti (some l)
        (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep la (some (l - 1)) t A)) = Adv := by
    funext la; dsimp only [Adv]; rw [hEq la]
  rw [hL, hAdv] at hB
  exact hB

end LibsignalBridges

end

end Computational.Proofs.E2E.SessionAuthMultiReal
