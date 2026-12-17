/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeBase -- proof-setup: allow-public-import
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeShallow
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeEndFalse
import Computational.Proofs.E2E.SessionAuthMultiEndBase
import Computational.Proofs.E2E.SessionAuthPubToAD
import Computational.Proofs.E2E.SessionAuthWireEnd
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.IndexRestrictions
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11Aux

/-!
# End-Game Zero-Win-Probability Theorem for `redFSAuthMultiBucketShallow`

Combines the `la = true` lookahead invariant (`FSLaSemantics`) and the `la = false`
ideal-cutoff Hoare semantics (`PubFalseHoare`, instantiating `FSFalseSemantics`) over the
shared ideal pub runner in `SessionAuthMultiEndBase` to prove
`multiSessEndWinProbMix_redFSAuthMultiBucket_eq_zero`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeEndMix

public section

open scoped ENNReal
open OracleSpec OracleComp
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.FSAEAD (MakesAtMostQueries RatchetSenderState RatchetReceiverState
  ReceiveResult withPub)
open _root_.CryptoGames.FSAEAD.Thm5 (HState HSt DG getH_run modifyH_run hInit
  transmitHWith corruptSenderH deliverH injectH hp)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.SM (Record)
open _root_.CryptoGames.SM.Construction (PartyState SchemeAdversary Header healEpoch
  FSMultiSpec fsaeadMultiHeaderAdIface fsClamp sampleT)
open _root_.CryptoGames.SM.Construction.AuthL11 (evalDist_bind_eq_zero)
open _root_.CryptoGames.SM.Engine (VP Ctx EState liftH abortE commitE vSend vRecv deliverE injectE)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32
  lChainPRG lAeadR lIdeal lPubOf)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.LibsignalSM.Proofs.IndexRestrictions (stateT_lift_run query_eq_liftM)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (sessLift sessLift_inl lazyInit)
open _root_.CryptoVerification.E2E.Signed.SessionFS (fsSpec fsInit fsImpl)
open _root_.CryptoVerification.E2E.Signed.SessionWire (hpIdeal sessQueryAt
  allSessions_hp_eq_hpIdeal_main allSessions_hp_eq_hpIdeal_la)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth (postLeak bucketAuthCfg)
open Computational.Proofs.E2E.SessionAuthBridge (authHopCutoff MultiSessPubFsAdv multiSessPubToAD)
open Computational.Proofs.E2E.SessionAuthPubToAD (multiSessPubToAD_isQueryBoundP_sessQueryAt)
open Computational.Proofs.E2E.SessionAuthMultiEnd (
  SS256 RS256 CT32 MsgPub IdealHSt FSPubSpec FSAdSpec PubMultiSpec
  pubMultiImpl idealSessImpl idealLazyImpl runPubIdeal lift_inr_query_eq
  LaRouterInv PubLaSafe pubQuery_inject_not_accepted_la
  runPubIdeal_query_inr_eq pubTag_tr_eq pubTag_cs_eq pubTag_dl_eq pubTag_ij_eq
  idealLazyImpl_support_cases receiveH_hpIdeal_props injectH_hpIdeal_false_step_spec
  transmitHWith_hpIdeal_false_step_spec corruptSenderH_hpIdeal_false_step_spec
  evalDist_fst_eq_zero_of_support_false multiSessPubToAD_support_of_runPubIdeal)
open Computational.Proofs.ReductionDsl.Fig8Atomic (dhSchemeFb fsAtomicB)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthShallowBase (
  FSMultiBucketAuthState FSMultiBucketAuthEState liftFSMultiBucket lookupMultiBucketF
  regSessMultiBucket regSessOptMultiBucket rootFSMultiBucketAuth
  hooksFSMultiBucketAuth initFSMultiBucketAuth implFSMultiBucketAuth redFSAuthMultiBucket)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeBase (
  redFSAuthMultiBucketShallow redFSAuthMultiBucketProg_sess_isQueryBoundP)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeShallow (
  redFSAuthMultiBucketShallow_eval_eq)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeEndFalse (
  FSFalseSemantics redFSAuthMultiBucket_false_hoare)

/-! ## 1. `la = true` Ideal-Cutoff Proof (`FSLaSemantics` & `redFSAuthMultiBucket_true_hoare`) -/

private structure FSLaSemantics (SS RS T M C : Type) where
  Safe : ∀ {α : Type}, (α → Prop) → OracleComp (unifSpec + FSMultiSpec SS RS T M (ℕ × C)) α → Prop
  pure : ∀ {α : Type} {P : α → Prop} {a : α}, P a → Safe P (Pure.pure a)
  bind : ∀ {α β : Type} {P : α → Prop} {Q : β → Prop}
    {x : OracleComp (unifSpec + FSMultiSpec SS RS T M (ℕ × C)) α}
    {f : α → OracleComp (unifSpec + FSMultiSpec SS RS T M (ℕ × C)) β},
    Safe P x → (∀ a, P a → Safe Q (f a)) → Safe Q (x >>= f)
  any : ∀ {α : Type} (x : OracleComp (unifSpec + FSMultiSpec SS RS T M (ℕ × C)) α),
    Safe (fun _ => True) x
  ij_not_accepted : ∀ {RSt K I : Type} (sIdx : ℕ) (hdr : Header T) (e : ℕ × C)
    (hs : FSMultiBucketAuthState T RSt K I (ℕ × C)),
    Safe (fun p : Option (ReceiveResult M) × FSMultiBucketAuthState T RSt K I (ℕ × C) =>
      p.2 = hs ∧ ∀ i mo', p.1 ≠ some (.accepted i mo'))
      ((liftFSMultiBucket sIdx (_root_.CryptoGames.FSAEAD.injectQuery
          (SenderState := SS) (ReceiverState := RS) hdr e)).run hs)

section LaTrue

variable {KC Γ CCoins T I KR RSt K SS RS M C : Type}
  [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq C] [Inhabited C]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
  [SampleableType I] [SampleableType K]

private abbrev LaSt (T RSt K I C : Type) := FSMultiBucketAuthState T RSt K I (ℕ × C)
private abbrev LaVP (Γ T RSt SS RS : Type) := VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)
private abbrev LaCtx (Γ T RSt SS RS M C : Type) := Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M (ℕ × C)
private abbrev LaES (Γ T RSt K I SS RS M C : Type) :=
  EState (LaVP Γ T RSt SS RS) M (Header T × (ℕ × C)) (LaSt T RSt K I C)

private theorem stateT_lift_laSafe (S : FSLaSemantics SS RS T M C) {St α : Type}
    (P : St → Prop) (s : St) (hs : P s)
    (x : OracleComp (unifSpec + FSMultiSpec SS RS T M (ℕ × C)) α) :
    S.Safe (fun p : α × St => P p.2) ((StateT.lift x).run s) := by
  rw [StateT.run_lift]; exact S.bind (S.any x) fun _ _ => S.pure hs

private theorem liftH_laSafe (S : FSLaSemantics SS RS T M C)
    {SS' RS' M' E' HS α : Type} (Q : HS → Prop)
    (es : EState (VP Γ T RSt SS' RS') M' (Header T × E') HS)
    (x : StateT HS (OracleComp (unifSpec + FSMultiSpec SS RS T M (ℕ × C))) α)
    (hx : S.Safe (fun p : α × HS => Q p.2) (x.run es.h)) :
    S.Safe (fun p : α × EState (VP Γ T RSt SS' RS') M' (Header T × E') HS => Q p.2.h)
      ((liftH x).run es) :=
  S.bind hx fun ⟨_, _⟩ ha => S.pure ha

private theorem regSessMultiBucket_lfWin (L : ℕ) (gMain : Bool) (tL : Option ℕ) (t0 : ℕ)
    (ik : I) (h : LaSt T RSt K I C) :
    (regSessMultiBucket L gMain tL t0 ik h).2.lfWin = h.lfWin := by
  unfold regSessMultiBucket; dsimp only; split_ifs <;> rfl

private theorem regSessOptMultiBucket_lfWin (L : ℕ) (gMain : Bool) (tL : Option ℕ) (t0 : ℕ)
    (sid : Option I) (h : LaSt T RSt K I C) :
    (regSessOptMultiBucket L gMain tL t0 sid h).2.lfWin = h.lfWin := by
  cases sid with | none => rfl | some ik => exact regSessMultiBucket_lfWin L gMain tL t0 ik h

private theorem lookupMultiBucketF_la_safe (S : FSLaSemantics SS RS T M C)
    (t0 : ℕ) (ik : I) (h : LaSt T RSt K I C) (hh : h.lfWin = false) :
    S.Safe (fun p => p.2.lfWin = false)
      ((lookupMultiBucketF (SS := SS) (RS := RS) (T := T) (M := M) (E := ℕ × C) t0 ik).run h) := by
  unfold lookupMultiBucketF; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (h.fTable t0).lookup ik with
  | some _ => simp only [StateT.run_pure]; exact S.pure hh
  | none =>
    simp only [StateT.run_bind]
    refine S.bind (stateT_lift_laSafe S (fun st => st.lfWin = false) h hh _) fun ⟨_, _⟩ hh1 => ?_
    simp only [StateT.run_modify, pure_bind, StateT.run_pure]; exact S.pure hh1

private theorem rootFSMultiBucketAuth_la_safe (S : FSLaSemantics SS RS T M C)
    (prng : PRFPRNG KR RSt I K) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool)
    (t0 : ℕ) (pl0 : Bool) (ik0 : I) (σ0 : RSt) (h : LaSt T RSt K I C) (hh : h.lfWin = false) :
    S.Safe (fun p => p.2.lfWin = false)
      ((rootFSMultiBucketAuth (SS := SS) (RS := RS) (T := T) (M := M) (E := ℕ × C)
        prng Δcka qep tL par t0 pl0 ik0 σ0).run h) := by
  unfold rootFSMultiBucketAuth; dsimp only
  split_ifs <;> first
    | (simp only [StateT.run_pure]; exact S.pure hh)
    | (simp only [StateT.run_bind]
       refine S.bind (stateT_lift_laSafe S (fun st => st.lfWin = false) h hh _) fun ⟨_, h1⟩ hh1 => ?_
       refine S.bind (stateT_lift_laSafe S (fun st => st.lfWin = false) h1 hh1 _) fun ⟨_, _⟩ hh2 => ?_
       simp only [StateT.run_pure]; exact S.pure hh2)
    | (simp only [StateT.run_bind]
       refine S.bind (lookupMultiBucketF_la_safe S t0 ik0 h hh) fun ⟨_, _⟩ hh1 => ?_
       simp only [StateT.run_pure]; exact S.pure hh1)

private theorem hooks_startSend_la_safe (S : FSLaSemantics SS RS T M C) (L : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M (ℕ × C)) (Δcka qep : ℕ) (gMain : Bool)
    (tL : Option ℕ) (par la : Bool) (ctx : LaCtx Γ T RSt SS RS M C) (P : Party)
    (t0 : ℕ) (γ0 : Γ) (σ0 : RSt) (r0 : Option CCoins) (h : LaSt T RSt K I C) (hh : h.lfWin = false) :
    S.Safe (fun p => p.2.lfWin = false)
      (((hooksFSMultiBucketAuth L cka prng fs Δcka qep gMain tL par la).startSend
        ctx P t0 γ0 σ0 r0).run h) := by
  unfold hooksFSMultiBucketAuth; dsimp only; simp only [StateT.run_bind]
  refine S.bind (P := fun p : CCoins × _ => p.2.lfWin = false)
    (by cases r0 with | some _ => exact S.pure hh | none => exact stateT_lift_laSafe S (fun st => st.lfWin = false) h hh _)
    fun ⟨coins, h1⟩ hh1 => ?_
  refine S.bind (rootFSMultiBucketAuth_la_safe S prng Δcka qep tL par t0 (postLeak tL ctx)
    (cka.send γ0 coins).2.2 σ0 h1 hh1) fun ⟨⟨_, _, _⟩, _⟩ hh2 => ?_
  simp only [StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind]
  exact S.pure (by simpa [regSessOptMultiBucket_lfWin] using hh2)

private theorem hooks_startRecv_la_safe (S : FSLaSemantics SS RS T M C) (L : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M (ℕ × C)) (Δcka qep : ℕ) (gMain : Bool)
    (tL : Option ℕ) (par la : Bool) (ctx : LaCtx Γ T RSt SS RS M C) (P : Party)
    (t0 : ℕ) (γ0 : Γ) (σ0 : RSt) (tn0 : T) (h : LaSt T RSt K I C) (hh : h.lfWin = false) :
    S.Safe (fun p => p.2.lfWin = false)
      (((hooksFSMultiBucketAuth L cka prng fs Δcka qep gMain tL par la).startRecv
        ctx P t0 γ0 σ0 tn0).run h) := by
  unfold hooksFSMultiBucketAuth; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  have hmiss : S.Safe (fun p => p.2.lfWin = false)
      ((if gMain then
          if !decide (qep + 1 < t0) &&
              _root_.CryptoGames.SM.lastLeakGuessAdmissible (2 + Δcka) tL t0 &&
              (tL.isSome && t0 == healEpoch tL) then
            Pure.pure none
          else Pure.pure (some none)
        else if !decide (qep + 1 < t0) &&
            _root_.CryptoGames.SM.lastLeakGuessAdmissible (2 + Δcka) tL t0 then
          if tL.isSome && t0 == healEpoch tL then Pure.pure none
          else if postLeak tL ctx then
            let kk := cka.receive γ0 tn0
            let p := prng.up σ0 kk.2
            Pure.pure (some (some (kk.1, p.1, Sum.inl (fs.initReceiver p.2))))
          else if Computational.Proofs.SessionCostedFig8.BucketFSAuthShallowBase.validGuessBucketParAuth
              Δcka tL par t0 then
            let kk := cka.receive γ0 tn0
            let p := prng.up σ0 kk.2
            do let _ ← lookupMultiBucketF t0 kk.2
               let s1 ← get
               let reg := regSessMultiBucket L false tL t0 kk.2 s1
               set reg.2
               Pure.pure (some (some (kk.1, p.1, Sum.inr reg.1)))
          else if !decide (t0 < healEpoch tL) then
            let kk := cka.receive γ0 tn0
            let p := prng.up σ0 kk.2
            do let k' ← lookupMultiBucketF t0 kk.2
               Pure.pure (some (some (kk.1, p.1, Sum.inl (fs.initReceiver k'))))
          else Pure.pure (some none)
        else Pure.pure (some none)).run h) := by
    split_ifs <;> first
      | exact S.pure hh
      | (simp only [StateT.run_bind]
         refine S.bind (lookupMultiBucketF_la_safe S t0 (cka.receive γ0 tn0).2 h hh) fun ⟨_, _⟩ hh1 => ?_
         simp only [StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind]
         exact S.pure (by simpa [regSessMultiBucket_lfWin] using hh1))
  cases hc : h.cache t0 with
  | none => dsimp only; exact hmiss
  | some val =>
    rcases val with ⟨tCached, _, _, _⟩
    by_cases ht : tCached = tn0
    · simp only [ht, ↓reduceIte]; exact S.pure hh
    · simp only [ht, ↓reduceIte]; exact hmiss

private theorem hooks_fsSend_la_safe (S : FSLaSemantics SS RS T M C) (L : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M (ℕ × C)) (Δcka qep : ℕ) (gMain : Bool)
    (tL : Option ℕ) (par la : Bool) (ctx : LaCtx Γ T RSt SS RS M C) (P : Party)
    (t0 : ℕ) (ssv : SS ⊕ ℕ) (hdr : Header T) (m : M) (pair : Option (M × M))
    (h : LaSt T RSt K I C) (hh : h.lfWin = false) :
    S.Safe (fun p => p.2.lfWin = false)
      (((hooksFSMultiBucketAuth L cka prng fs Δcka qep gMain tL par la).fsSend
        ctx P t0 ssv hdr m pair).run h) := by
  unfold hooksFSMultiBucketAuth; dsimp only
  cases ssv with
  | inl _ => simp only [StateT.run_pure]; exact S.pure hh
  | inr sIdx =>
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    refine S.bind (P := fun p : Bool × LaSt T RSt K I C => p.2.lfWin = false)
      (by split_ifs
          · rw [StateT.run_bind]
            exact S.bind (stateT_lift_laSafe S (fun st => st.lfWin = false) h hh _)
              fun ⟨csRes, _⟩ hh1 => by cases csRes <;> exact S.pure hh1
          · exact S.pure hh) fun ⟨ok, h1⟩ hh1 => ?_
    cases ok with
    | false => exact S.pure hh1
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
      refine S.bind (P := fun p => p.2.lfWin = false)
        (by cases pair <;> exact stateT_lift_laSafe S (fun st => st.lfWin = false) h1 hh1 _)
        fun ⟨e?, _⟩ hh2 => by cases e? <;> exact S.pure hh2

private theorem hooks_fsRecv_la_safe (S : FSLaSemantics SS RS T M C) (L : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M (ℕ × C)) (Δcka qep : ℕ) (gMain : Bool)
    (tL : Option ℕ) (par la : Bool) (ctx : LaCtx Γ T RSt SS RS M C) (P : Party)
    (t0 : ℕ) (rsv : RS ⊕ ℕ) (hdr : Header T) (e : ℕ × C)
    (rec : Option (Record M (Header T × (ℕ × C)))) (h : LaSt T RSt K I C) (hh : h.lfWin = false) :
    S.Safe (fun p => p.2.lfWin = false)
      (((hooksFSMultiBucketAuth L cka prng fs Δcka qep gMain tL par la).fsRecv
        ctx P t0 rsv hdr e rec).run h) := by
  unfold hooksFSMultiBucketAuth; dsimp only
  cases rsv with
  | inl _ => simp only [StateT.run_pure]; exact S.pure hh
  | inr sIdx =>
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    refine S.bind (P := fun p : Bool × LaSt T RSt K I C => p.2.lfWin = false)
      (by split_ifs
          · rw [StateT.run_bind]
            exact S.bind (stateT_lift_laSafe S (fun st => st.lfWin = false) h hh _)
              fun ⟨csRes, _⟩ hh1 => by cases csRes <;> exact S.pure hh1
          · exact S.pure hh) fun ⟨ok, h1⟩ hh1 => ?_
    cases ok with
    | false => exact S.pure hh1
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
      split
      · rename_i his
        rcases Option.isSome_iff_exists.mp his with ⟨_, hm⟩
        refine S.bind (stateT_lift_laSafe S (fun st => st.lfWin = false) h1 hh1 _) fun ⟨res, _⟩ hh2 => ?_
        rcases res with _ | (_ | ⟨_, mo'⟩)
        · exact S.pure hh2
        · exact S.pure hh2
        · dsimp only
          simp only [hm, Option.isNone_some, Bool.and_false, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
          exact S.bind (P := fun p => p.2.lfWin = false) (S.pure hh2) fun ⟨_, _⟩ hh3 => by
            cases mo' <;> cases rec <;> exact S.pure hh3
      · refine S.bind (S.ij_not_accepted sIdx hdr e h1) fun ⟨res, _⟩ ⟨hh2_eq, hnotacc⟩ => ?_
        subst hh2_eq
        rcases res with _ | (_ | ⟨i, mo'⟩)
        · exact S.pure hh1
        · exact S.pure hh1
        · exact False.elim (hnotacc i mo' rfl)

private theorem vRecv_la_safe (S : FSLaSemantics SS RS T M C) (L : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M (ℕ × C)) (Δcka qep : ℕ) (gMain : Bool)
    (tL : Option ℕ) (par la : Bool) (ctx : LaCtx Γ T RSt SS RS M C) (P : Party)
    (vp : LaVP Γ T RSt SS RS) (c : Header T × (ℕ × C))
    (rec : Option (Record M (Header T × (ℕ × C)))) (h : LaSt T RSt K I C) (hh : h.lfWin = false) :
    S.Safe (fun p => p.2.lfWin = false)
      ((vRecv (hooksFSMultiBucketAuth L cka prng fs Δcka qep gMain tL par la) ctx P vp c rec).run h) := by
  unfold vRecv; dsimp only
  split_ifs
  · exact S.pure hh
  · cases c.1.2 with
    | none => exact S.pure hh
    | some Tn =>
      simp only [StateT.run_bind]
      refine S.bind (hooks_startRecv_la_safe S L cka prng fs Δcka qep gMain tL par la
        ctx P c.1.1 vp.γ vp.root Tn h hh) fun ⟨res, h1⟩ hh1 => ?_
      rcases res with _ | (_ | ⟨_, _, rs⟩)
      · exact S.pure hh1
      · exact S.pure hh1
      · simp only [pure_bind, Function.update_self]; rw [StateT.run_bind]
        exact S.bind (hooks_fsRecv_la_safe S L cka prng fs Δcka qep gMain tL par la
          ctx P c.1.1 rs c.1 c.2 rec h1 hh1) fun ⟨res2, _⟩ hh2 => by
            rcases res2 with _ | (_ | ⟨_, _, _⟩) <;> exact S.pure hh2
  · simp only [pure_bind]
    cases vp.vR c.1.1 with
    | none => exact S.pure hh
    | some v =>
      dsimp only; rw [StateT.run_bind]
      exact S.bind (hooks_fsRecv_la_safe S L cka prng fs Δcka qep gMain tL par la
        ctx P c.1.1 v c.1 c.2 rec h hh) fun ⟨res2, _⟩ hh2 => by
          rcases res2 with _ | (_ | ⟨_, _, _⟩) <;> exact S.pure hh2

private theorem commitE_la_safe (S : FSLaSemantics SS RS T M C) (L : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M (ℕ × C)) (Δcka qep : ℕ) (gMain : Bool)
    (tL : Option ℕ) (par la : Bool) (s : LaCtx Γ T RSt SS RS M C) (P : Party)
    (old new : LaVP Γ T RSt SS RS) (pos : _root_.CryptoGames.SM.Pos)
    (es : LaES Γ T RSt K I SS RS M C) (hes : es.h.lfWin = false) :
    S.Safe (fun p => p.2.h.lfWin = false)
      ((commitE (hooksFSMultiBucketAuth L cka prng fs Δcka qep gMain tL par la) s P old new pos).run es) := by
  unfold commitE; rw [StateT.run_bind]
  exact S.bind (liftH_laSafe S (fun h => h.lfWin = false) es _ (by
    dsimp only [hooksFSMultiBucketAuth]; exact S.pure hes)) fun ⟨o, _⟩ hes1 => by cases o <;> exact S.pure hes1

private theorem implFSMultiBucketAuth_step_la_safe (S : FSLaSemantics SS RS T M C) (L : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M (ℕ × C)) (Δcka qep maxSkip : ℕ)
    (gMain : Bool) (tL : Option ℕ) (par la : Bool)
    (t : (unifSpec + _root_.CryptoGames.SM.spec (PartyState Γ T RSt SS RS) M CCoins
      (Header T × (ℕ × C))).Domain)
    (st : FSMultiBucketAuthEState Γ T RSt SS RS M (ℕ × C) K I) (hst : st.1.h.lfWin = false) :
    S.Safe (fun p => p.2.1.h.lfWin = false)
      ((implFSMultiBucketAuth (hooksFSMultiBucketAuth L cka prng fs Δcka qep gMain tL par la)
        Δcka qep maxSkip gMain tL t).run st) := by
  rcases st with ⟨es0, winEp0⟩; dsimp only at hst; unfold implFSMultiBucketAuth
  rcases t with u | ((((⟨P, m, r⟩ | _) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · exact stateT_lift_laSafe S (fun s => s.1.h.lfWin = false) (es0, winEp0) hst _
  · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · exact S.pure hst
    · cases es0.g.epMgmt (2 + Δcka) qep P r.isSome with
      | none => exact S.pure hst
      | some s₁ =>
        dsimp only; simp only [StateT.run_bind, StateT.run_lift, bind_assoc]
        have hvSend : S.Safe (fun p => p.2.lfWin = false)
            ((vSend (hooksFSMultiBucketAuth L cka prng fs Δcka qep gMain tL par la)
              s₁ P (s₁.st P) m none r).run es0.h) := by
          unfold vSend; dsimp only; split_ifs
          · simp only [StateT.run_bind]
            refine S.bind (hooks_startSend_la_safe S L cka prng fs Δcka qep gMain tL par la
              s₁ P ((s₁.st P).tcur + 1) (s₁.st P).γ (s₁.st P).root r es0.h hst) fun ⟨res, h1⟩ hh1 => ?_
            rcases res with _ | ⟨_, T', _, ss⟩
            · exact S.pure hh1
            · simp only [pure_bind]; rw [StateT.run_bind]
              exact S.bind (hooks_fsSend_la_safe S L cka prng fs Δcka qep gMain tL par la
                s₁ P ((s₁.st P).tcur + 1) ss ((s₁.st P).tcur + 1, some T') m none h1 hh1)
                fun ⟨res2, _⟩ hh2 => by cases res2 <;> exact S.pure hh2
          · simp only [pure_bind]
            cases (s₁.st P).vS with
            | none => exact S.pure hst
            | some v =>
              dsimp only; rw [StateT.run_bind]
              exact S.bind (hooks_fsSend_la_safe S L cka prng fs Δcka qep gMain tL par la
                s₁ P (s₁.st P).tcur v ((s₁.st P).tcur, (s₁.st P).curCkaMsg) m none es0.h hst)
                fun ⟨res2, _⟩ hh2 => by cases res2 <;> exact S.pure hh2
        exact S.bind hvSend fun ⟨res, _⟩ hh' => by cases res <;> exact S.pure hh'
  · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]; exact S.pure hst
  · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
      pure_bind, StateT.run_lift, bind_assoc]
    unfold deliverE; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split
    · exact S.pure hst
    · cases es0.g.inTransit P.other c with
      | none => exact S.pure hst
      | some r =>
        dsimp only; rw [StateT.run_bind, bind_assoc]
        refine S.bind (liftH_laSafe S (fun h => h.lfWin = false) es0 _
          (vRecv_la_safe S L cka prng fs Δcka qep gMain tL par la es0.g P (es0.g.st P) c (some r) es0.h hst))
          fun ⟨vr, es1⟩ hes1 => ?_
        rcases vr with _ | (_ | ⟨st', _, _, _⟩)
        · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind]; exact S.pure hes1
        · dsimp only; split <;> exact S.pure hes1
        · dsimp only; rw [StateT.run_bind, bind_assoc]
          exact S.bind (commitE_la_safe S L cka prng fs Δcka qep gMain tL par la
            es0.g P (es0.g.st P) st' r.pos es1 hes1) fun ⟨s1?, _⟩ hes2 => by cases s1? <;> exact S.pure hes2
  · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get,
      pure_bind, StateT.run_lift, bind_assoc]
    unfold injectE; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split
    · exact S.pure hst
    · rw [StateT.run_bind, bind_assoc]
      refine S.bind (liftH_laSafe S (fun h => h.lfWin = false) es0 _
        (vRecv_la_safe S L cka prng fs Δcka qep gMain tL par la es0.g P (es0.g.st P) c none es0.h hst))
        fun ⟨vr, es1⟩ hes1 => ?_
      rcases vr with _ | (_ | ⟨st', t', i', _⟩)
      · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind]; exact S.pure hes1
      · exact S.pure hes1
      · dsimp only; split
        · exact S.pure hes1
        · split
          · rw [StateT.run_bind, bind_assoc]
            exact S.bind (commitE_la_safe S L cka prng fs Δcka qep gMain tL par la
              es0.g P (es0.g.st P) st' ⟨P.other, t', i'⟩ es1 hes1)
              fun ⟨s1?, _⟩ hes2 => by cases s1? <;> exact S.pure hes2
          · split <;> exact S.pure hes1
  · simp only [QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · exact S.pure hst
    · simp only [StateT.run_bind, StateT.run_lift, bind_assoc]
      have hrev : S.Safe (fun p => p.2.lfWin = false)
          (((hooksFSMultiBucketAuth L cka prng fs Δcka qep gMain tL par la).reveal
            es0.g P (es0.g.st P)).run es0.h) := by
        unfold hooksFSMultiBucketAuth; dsimp only
        split
        · exact S.pure hst
        · rw [StateT.run_bind]
          rcases (es0.g.st P).vS with _ | (_ | sIdx)
          · dsimp only; split_ifs <;> exact S.pure hst
          · dsimp only; split_ifs <;> exact S.pure hst
          · simp only [StateT.run_bind, bind_assoc]
            refine S.bind (stateT_lift_laSafe S (fun st => st.lfWin = false) es0.h hst _) fun ⟨csRes, _⟩ hh1 => ?_
            cases csRes with | none => exact S.pure hh1 | some _ => dsimp only; split_ifs <;> exact S.pure hh1
      exact S.bind hrev fun ⟨res, _⟩ hh' => by cases res <;> exact S.pure hh'

private theorem redFSAuthMultiBucket_true_hoare (S : FSLaSemantics SS RS T M C) (L : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M (ℕ × C))
    (lam : I) (Δcka qep : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversary Γ T RSt SS RS M CCoins (ℕ × C)) :
    S.Safe (fun b => b = false)
      (redFSAuthMultiBucket L cka prng fs lam Δcka qep gMain true tL par A) := by
  unfold redFSAuthMultiBucket
  have hinit : S.Safe (fun p => p.2.lfWin = false)
      ((initFSMultiBucketAuth L cka prng fs lam Δcka qep gMain tL par).run ({} : LaSt T RSt K I C)) := by
    unfold initFSMultiBucketAuth; simp only [StateT.run_bind]
    refine S.bind (stateT_lift_laSafe S (fun st => st.lfWin = false) ({} : LaSt T RSt K I C) rfl _)
      fun ⟨kr, h1⟩ hh1 => ?_
    refine S.bind (stateT_lift_laSafe S (fun st => st.lfWin = false) h1 hh1 _) fun ⟨_, h2⟩ hh2 => ?_
    refine S.bind (rootFSMultiBucketAuth_la_safe S prng Δcka qep tL par 0 false lam (prng.init kr) h2 hh2)
      fun ⟨⟨_, _, _⟩, _⟩ hh3 => ?_
    simp only [StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind]
    apply S.pure; split_ifs
    · rw [regSessOptMultiBucket_lfWin]; exact hh3
    · exact hh3
  have hsim : ∀ {α : Type}
      (oa : OracleComp (unifSpec + _root_.CryptoGames.SM.spec (PartyState Γ T RSt SS RS) M CCoins
        (Header T × (ℕ × C))) α)
      (st : FSMultiBucketAuthEState Γ T RSt SS RS M (ℕ × C) K I),
      st.1.h.lfWin = false →
      S.Safe (fun p => p.2.1.h.lfWin = false)
        ((simulateQ (implFSMultiBucketAuth (hooksFSMultiBucketAuth L cka prng fs Δcka qep gMain tL par true)
          Δcka qep fs.maxSkip gMain tL) oa).run st) := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro st hst; simp only [simulateQ_pure, StateT.run_pure]; exact S.pure hst
    | query_bind t _ ih =>
      intro st hst; simp only [simulateQ_query_bind, StateT.run_bind]
      exact S.bind (implFSMultiBucketAuth_step_la_safe S L cka prng fs Δcka qep fs.maxSkip
        gMain tL par true t st hst) fun ⟨a, st'⟩ hst' => ih a st' hst'
  refine S.bind hinit fun ⟨⟨vA, vB⟩, h0⟩ hh0 => ?_
  dsimp only
  let g0 : LaCtx Γ T RSt SS RS M C :=
    { st := fun P =>
        match P with
        | .A => vA
        | .B => vB,
      b := false }
  refine S.bind (hsim A ({ g := g0, h := h0, abort := false }, none) hh0) fun ⟨_, _, _⟩ hes => ?_
  simp only [↓reduceIte]; exact S.pure hes

end LaTrue

/-! ## 2. `la = false` Ideal-Cutoff Hoare Combinators (`PubFalseHoare`) -/

section PubFalse

variable {Pt : Type} [DecidableEq Pt]
variable (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)

private def slotSent {Pt : Type} {ℓ : ℕ} (σ : ℕ → Option (IdealHSt Pt ℓ)) (s : ℕ) : ℕ :=
  match σ s with | none => 0 | some st => st.1.lastSentIdx

private def slotCorr {Pt : Type} {ℓ : ℕ} (σ : ℕ → Option (IdealHSt Pt ℓ)) (s : ℕ) : Option ℕ :=
  match σ s with | none => none | some st => st.1.senderCorruptedAt

private theorem slotSent_update_some {Pt : Type} {ℓ : ℕ}
    (σ : ℕ → Option (IdealHSt Pt ℓ)) (s₀ : ℕ) (st : IdealHSt Pt ℓ) :
    slotSent (Function.update σ s₀ (some st)) = Function.update (slotSent σ) s₀ st.1.lastSentIdx := by
  funext s; by_cases hs : s = s₀ <;> [subst hs; skip] <;> simp [slotSent, Function.update_of_ne, *]

private theorem slotCorr_update_some {Pt : Type} {ℓ : ℕ}
    (σ : ℕ → Option (IdealHSt Pt ℓ)) (s₀ : ℕ) (st : IdealHSt Pt ℓ) :
    slotCorr (Function.update σ s₀ (some st)) = Function.update (slotCorr σ) s₀ st.1.senderCorruptedAt := by
  funext s; by_cases hs : s = s₀ <;> [subst hs; skip] <;> simp [slotCorr, Function.update_of_ne, *]

private def PubFalseHoare {α : Type}
    (Pre : (ℕ → ℕ) → (ℕ → Option ℕ) → Prop) (Post : α → (ℕ → ℕ) → (ℕ → Option ℕ) → Prop)
    (x : OracleComp (PubMultiSpec Pt ℓ) α) : Prop :=
  ∀ rc σ, Pre (slotSent σ) (slotCorr σ) →
    ∀ z ∈ support (runPubIdeal C ℓ encT idOf N false x rc σ), Post z.1.1 (slotSent z.2) (slotCorr z.2)

private theorem PubFalseHoare.pure {α : Type}
    {Pre : (ℕ → ℕ) → (ℕ → Option ℕ) → Prop} {Post : α → (ℕ → ℕ) → (ℕ → Option ℕ) → Prop} {a : α}
    (ha : ∀ ns sc, Pre ns sc → Post a ns sc) :
    PubFalseHoare C ℓ encT idOf N Pre Post (Pure.pure a) := by
  intro rc σ hpre z hz
  simp only [runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz; exact ha _ _ hpre

private theorem PubFalseHoare.bind {α β : Type}
    {Pre : (ℕ → ℕ) → (ℕ → Option ℕ) → Prop} {Mid : α → (ℕ → ℕ) → (ℕ → Option ℕ) → Prop}
    {Post : β → (ℕ → ℕ) → (ℕ → Option ℕ) → Prop}
    {x : OracleComp (PubMultiSpec Pt ℓ) α} {f : α → OracleComp (PubMultiSpec Pt ℓ) β}
    (hx : PubFalseHoare C ℓ encT idOf N Pre Mid x)
    (hf : ∀ a, PubFalseHoare C ℓ encT idOf N (Mid a) Post (f a)) :
    PubFalseHoare C ℓ encT idOf N Pre Post (x >>= f) := by
  intro rc σ hpre z hz
  simp only [runPubIdeal, simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hz
  rcases hz with ⟨w, hw, hzw⟩; exact hf w.1.1 w.1.2 w.2 (hx rc σ hpre w hw) z hzw

private theorem PubFalseHoare.query_inl (n : ℕ) {Pre : (ℕ → ℕ) → (ℕ → Option ℕ) → Prop} :
    PubFalseHoare C ℓ encT idOf N Pre (fun _ ns sc => Pre ns sc)
      (liftM (OracleSpec.query (spec := PubMultiSpec Pt ℓ) (Sum.inl n))) := by
  intro rc σ hpre z hz
  rw [← bind_pure (liftM (OracleSpec.query (spec := PubMultiSpec Pt ℓ) (Sum.inl n)))] at hz
  simp only [runPubIdeal, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, pubMultiImpl, StateT.run_bind, stateT_lift_run,
    query_eq_liftM, idealSessImpl, sessLift_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
    StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure,
    MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
  rcases hz with ⟨_, _, rfl⟩; exact hpre

private theorem lazyInit_unpack (s₀ : ℕ) (q : (FSAdSpec Pt ℓ).Domain)
    (σ : ℕ → Option (IdealHSt Pt ℓ)) {w : (FSAdSpec Pt ℓ).Range q × Option (IdealHSt Pt ℓ)}
    (hw : w ∈ support ((idealLazyImpl C ℓ encT idOf N false q).run (σ s₀))) :
    ∃ st₀ st', st₀.1.lastSentIdx = slotSent σ s₀ ∧ st₀.1.senderCorruptedAt = slotCorr σ s₀ ∧
      w.2 = some st' ∧
      (w.1, st') ∈ support ((fsImpl (lIdeal C protoSignalCodec ℓ encT)
        (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
        (hpIdeal N false) q).run st₀) := by
  rcases idealLazyImpl_support_cases C ℓ encT idOf N false q (σ s₀) hw with ⟨st₀, st', hw2, hst₀, hu⟩
  refine ⟨st₀, st', ?_, ?_, hw2, hu⟩ <;>
    rcases hst₀ with ⟨hnone, _, rfl⟩ | hsome <;> simp [slotSent, slotCorr, hInit, *]

private theorem pubQuery_tr_false {HS : Type} (sIdx : ℕ) (hdr : Header Pt) (pm : MsgPub ℓ)
    (hs : HS) {Pre : (ℕ → ℕ) → (ℕ → Option ℕ) → Prop} :
    PubFalseHoare C ℓ encT idOf N Pre
      (fun out ns' sc' => out.2 = hs ∧ ∃ ns sc, Pre ns sc ∧ sc' = sc ∧
        ((out.1 = none ∧ ns' = ns) ∨
         (∃ ct, out.1 = some (ns sIdx + 1, ct) ∧ ns' = Function.update ns sIdx (ns sIdx + 1))))
      (query (spec := PubMultiSpec Pt ℓ)
        (Sum.inr ⟨sIdx, .inl (.inl (.inl (.inl (.inl (hdr, pm)))))⟩) >>= fun a => Pure.pure (a, hs)) := by
  intro rc σ hpre z hz
  erw [runPubIdeal_query_inr_eq, pubTag_tr_eq, bind_assoc, MonadAttach.mem_support_bind] at hz
  rcases hz with ⟨w, hw, hzw⟩
  erw [pure_bind, support_pure, Set.mem_singleton_iff] at hzw; subst hzw
  rcases lazyInit_unpack C ℓ encT idOf N sIdx _ σ hw with ⟨st₀, st', hns₀, hsc₀, hw2, hmem⟩
  rw [hw2, slotSent_update_some, slotCorr_update_some]
  change (w.1, st') ∈ support ((transmitHWith (lIdeal C protoSignalCodec ℓ encT)
    (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) (hpIdeal N false)
    (DG (lChainPRG C.F)) none ((hdr, pm.1), pm.2)).run st₀) at hmem
  cases hend : st₀.1.ended with
  | true =>
    unfold transmitHWith at hmem
    simp only [StateT.run_bind, getH_run, pure_bind, hend, ↓reduceIte, StateT.run_pure,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨hw1, rfl⟩
    exact ⟨rfl, slotSent σ, slotCorr σ, hpre, by rw [hsc₀, Function.update_eq_self],
      Or.inl ⟨hw1, by rw [hns₀, Function.update_eq_self]⟩⟩
  | false =>
    rcases transmitHWith_hpIdeal_false_step_spec _ _ _ N _ st₀ st' w.1 hend hmem with
      ⟨rawCt, hw1, _, hsc', hns', _⟩
    exact ⟨rfl, slotSent σ, slotCorr σ, hpre, by rw [hsc', hsc₀, Function.update_eq_self],
      Or.inr ⟨rawCt, by simpa [hns₀] using hw1, by rw [hns', hns₀]⟩⟩

private theorem pubQuery_cs_false {HS : Type} (sIdx : ℕ) (hs : HS)
    {Pre : (ℕ → ℕ) → (ℕ → Option ℕ) → Prop} :
    PubFalseHoare C ℓ encT idOf N Pre
      (fun out ns' sc' => out.2 = hs ∧ ∃ ns sc, Pre ns sc ∧ ns' = ns ∧
        ((out.1 = none ∧ sc' = sc) ∨
         (∃ w, out.1 = some w ∧ sc' = Function.update sc sIdx (some ((sc sIdx).getD (ns sIdx))))))
      (query (spec := PubMultiSpec Pt ℓ)
        (Sum.inr ⟨sIdx, .inl (.inl (.inl (.inr ())))⟩) >>= fun a => Pure.pure (a, hs)) := by
  intro rc σ hpre z hz
  erw [runPubIdeal_query_inr_eq, pubTag_cs_eq, bind_assoc, MonadAttach.mem_support_bind] at hz
  rcases hz with ⟨w, hw, hzw⟩
  erw [pure_bind, support_pure, Set.mem_singleton_iff] at hzw; subst hzw
  rcases lazyInit_unpack C ℓ encT idOf N sIdx _ σ hw with ⟨st₀, st', hns₀, hsc₀, hw2, hmem⟩
  rw [hw2, slotSent_update_some, slotCorr_update_some]
  change (w.1, st') ∈ support ((corruptSenderH (lChainPRG C.F) (hpIdeal N false) ()).run st₀) at hmem
  cases hend : st₀.1.ended with
  | true =>
    unfold corruptSenderH at hmem
    simp only [StateT.run_bind, getH_run, pure_bind, hend, ↓reduceIte, StateT.run_pure,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨hw1, rfl⟩
    exact ⟨rfl, slotSent σ, slotCorr σ, hpre, by rw [hns₀, Function.update_eq_self],
      Or.inl ⟨hw1, by rw [hsc₀, Function.update_eq_self]⟩⟩
  | false =>
    rcases corruptSenderH_hpIdeal_false_step_spec _ N st₀ st' w.1 hend hmem with
      ⟨hsome, _, hsc', hns', _⟩
    rcases Option.isSome_iff_exists.mp hsome with ⟨ss, hss⟩
    exact ⟨rfl, slotSent σ, slotCorr σ, hpre, by rw [hns', hns₀, Function.update_eq_self],
      Or.inr ⟨ss, hss, by rw [hsc', hsc₀, hns₀]⟩⟩

private theorem pubQuery_dl_false {HS : Type} (sIdx : ℕ) (hdr : Header Pt) (e : CT32) (hs : HS)
    {Pre : (ℕ → ℕ) → (ℕ → Option ℕ) → Prop} :
    PubFalseHoare C ℓ encT idOf N Pre
      (fun out ns' sc' => out.2 = hs ∧ Pre ns' sc' ∧
        (∀ i mo', out.1 = some (.accepted i mo') → i = e.1))
      (query (spec := PubMultiSpec Pt ℓ)
        (Sum.inr ⟨sIdx, .inl (.inr (hdr, e))⟩) >>= fun a => Pure.pure (a, hs)) := by
  intro rc σ hpre z hz
  erw [runPubIdeal_query_inr_eq, pubTag_dl_eq] at hz
  cases hpub : lPubOf protoSignalCodec e.2 with
  | none =>
    erw [hpub, pure_bind, support_pure, Set.mem_singleton_iff] at hz; subst hz
    exact ⟨rfl, hpre, fun _ _ h => nomatch h⟩
  | some p =>
    erw [hpub, bind_assoc, MonadAttach.mem_support_bind] at hz
    rcases hz with ⟨w, hw, hzw⟩
    erw [pure_bind, support_pure, Set.mem_singleton_iff] at hzw; subst hzw
    rcases lazyInit_unpack C ℓ encT idOf N sIdx _ σ hw with ⟨st₀, st', hns₀, hsc₀, hw2, hmem⟩
    rw [hw2, slotSent_update_some, slotCorr_update_some]
    change (w.1, st') ∈ support ((deliverH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F)
      maxForwardJumps (hpIdeal N false) (DG (lChainPRG C.F)) none ((hdr, p), e)).run st₀) at hmem
    unfold deliverH at hmem; simp only [StateT.run_bind, getH_run, pure_bind] at hmem
    have hpres : st'.1.lastSentIdx = slotSent σ sIdx ∧ st'.1.senderCorruptedAt = slotCorr σ sIdx ∧
        (∀ idx mo0, w.1 = some (.accepted idx mo0) → idx = e.1) := by
      split at hmem
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
        rw [hmem.2.1]; exact ⟨hns₀, hsc₀, fun _ _ h => by rw [hmem.1] at h; exact nomatch h⟩
      · split at hmem
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
          rw [hmem.2.1]; exact ⟨hns₀, hsc₀, fun _ _ h => by rw [hmem.1] at h; exact nomatch h⟩
        · rw [StateT.run_bind, MonadAttach.mem_support_bind] at hmem
          rcases hmem with ⟨⟨ro, s₁⟩, hr₁, hr₂⟩
          rcases receiveH_hpIdeal_props _ _ maxForwardJumps N false (some _) (hdr, p) e st₀ s₁ hr₁
            with ⟨hcorr₁, hns₁, _, _, hacc⟩
          rcases ro with _ | ⟨i', m'⟩
          · simp only [StateT.run_bind, modifyH_run, pure_bind, StateT.run_pure, support_pure,
              Set.mem_singleton_iff, Prod.ext_iff] at hr₂
            rw [hr₂.2.1]; exact ⟨hns₁.trans hns₀, hcorr₁.trans hsc₀, fun _ _ h => by rw [hr₂.1] at h; exact nomatch h⟩
          · simp only [StateT.run_bind, modifyH_run, pure_bind, StateT.run_pure, support_pure,
              Set.mem_singleton_iff, Prod.ext_iff, HState.removeFromTransit] at hr₂
            rw [hr₂.2.1]
            exact ⟨hns₁.trans hns₀, hcorr₁.trans hsc₀, fun _ _ hw1 => by
              rw [hr₂.1] at hw1; cases hw1; exact (hacc i' m' rfl).1⟩
    rw [hpres.1, hpres.2.1, Function.update_eq_self sIdx (slotSent σ),
      Function.update_eq_self sIdx (slotCorr σ)]
    refine ⟨rfl, hpre, fun i mo' hacc => ?_⟩
    cases hw1 : w.1 with
    | none => simp [hw1] at hacc
    | some rr =>
      cases rr with
      | rejected => simp [hw1, withPub] at hacc
      | accepted idx mo0 => simp [hw1, withPub] at hacc; exact hacc.1 ▸ hpres.2.2 idx mo0 hw1

private theorem pubQuery_ij_false {HS : Type} (sIdx : ℕ) (hdr : Header Pt) (e : CT32) (hs : HS)
    {Pre : (ℕ → ℕ) → (ℕ → Option ℕ) → Prop} :
    PubFalseHoare C ℓ encT idOf N Pre
      (fun out ns' sc' => out.2 = hs ∧ Pre ns' sc' ∧
        (∀ i mo', out.1 = some (.accepted i mo') → i = e.1) ∧
        ((∀ c, sc' sIdx = some c → e.1 ≤ c) → ∀ i mo', out.1 ≠ some (.accepted i mo')))
      (query (spec := PubMultiSpec Pt ℓ) (Sum.inr ⟨sIdx, .inr (hdr, e)⟩) >>= fun a => Pure.pure (a, hs)) := by
  intro rc σ hpre z hz
  erw [runPubIdeal_query_inr_eq, pubTag_ij_eq] at hz
  cases hpub : lPubOf protoSignalCodec e.2 with
  | none =>
    erw [hpub, pure_bind, support_pure, Set.mem_singleton_iff] at hz; subst hz
    exact ⟨rfl, hpre, fun _ _ h => by cases rc sIdx <;> simp at h, fun _ _ _ h => by cases rc sIdx <;> simp at h⟩
  | some p =>
    erw [hpub, bind_assoc, MonadAttach.mem_support_bind] at hz
    rcases hz with ⟨w, hw, hzw⟩
    erw [pure_bind, support_pure, Set.mem_singleton_iff] at hzw; subst hzw
    rcases lazyInit_unpack C ℓ encT idOf N sIdx _ σ hw with ⟨st₀, st', hns₀, hsc₀, hw2, hmem⟩
    rw [hw2, slotSent_update_some, slotCorr_update_some]
    rcases injectH_hpIdeal_false_step_spec _ _ maxForwardJumps N ((hdr, p), e) st₀ st' w.1 hmem
      with ⟨hcorr', hns', _, _, hacc', _⟩
    rw [hns', hns₀, hcorr', hsc₀, Function.update_eq_self sIdx (slotSent σ),
      Function.update_eq_self sIdx (slotCorr σ)]
    refine ⟨rfl, hpre, fun i mo' hacc => ?_, fun hle i mo' hacc => ?_⟩
    · cases hw1 : w.1 with
      | none => simp [hw1] at hacc
      | some rr =>
        cases rr with
        | rejected => simp [hw1, withPub] at hacc
        | accepted idx mo0 => simp [hw1, withPub] at hacc; exact hacc.1 ▸ (hacc' idx mo0 hw1).1
    · cases hw1 : w.1 with
      | none => simp [hw1] at hacc
      | some rr =>
        cases rr with
        | rejected => simp [hw1, withPub] at hacc
        | accepted idx mo0 =>
          rcases hacc' idx mo0 hw1 with ⟨rfl, hcomp⟩
          cases hsc : st₀.1.senderCorruptedAt with
          | none => simp [HState.isCompromised, hsc] at hcomp
          | some c =>
            have := hle c (hsc₀.symm.trans hsc)
            simp only [HState.isCompromised, hsc, decide_eq_true_eq] at hcomp; omega

end PubFalse

/-! ## 3. Semantics Instantiation & Zero-Win-Probability Theorem -/

private theorem liftFSMultiBucket_run_query_eq {Pt RSt K I : Type} {ℓ : ℕ} (sIdx : ℕ)
    (q₀ : (FSPubSpec Pt ℓ).Domain) (h : FSMultiBucketAuthState Pt RSt K I CT32) :
    ((liftFSMultiBucket (SS := SS256) (RS := RS256) (T := Pt) (M := MsgPub ℓ) (E := CT32)
      sIdx (liftM (OracleSpec.query q₀))).run h) =
    (query (spec := PubMultiSpec Pt ℓ) (Sum.inr ⟨sIdx, q₀⟩) >>= fun a => Pure.pure (a, h)) := by
  rw [lift_inr_query_eq]; simp [liftFSMultiBucket, StateT.run_lift]

private def fsLaSemanticsInst {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ) :
    FSLaSemantics SS256 RS256 Pt (MsgPub ℓ) LibsignalCiphertextWithSalt32 where
  Safe P x := PubLaSafe C ℓ encT idOf N P x
  pure ha := PubLaSafe.pure ha
  bind hx hf := PubLaSafe.bind hx hf
  any x := PubLaSafe.any C ℓ encT idOf N x
  ij_not_accepted sIdx hdr e hs := by
    let q₀ : (FSPubSpec Pt ℓ).Domain := Sum.inr (hdr, e)
    have hq₀ : (_root_.CryptoGames.FSAEAD.injectQuery (SenderState := SS256) (ReceiverState := RS256) hdr e) =
        liftM (OracleSpec.query q₀) := by rw [lift_inr_query_eq]; simp [_root_.CryptoGames.FSAEAD.injectQuery, q₀]
    rw [hq₀, liftFSMultiBucket_run_query_eq sIdx q₀ hs]
    exact pubQuery_inject_not_accepted_la C ℓ encT idOf N sIdx hdr e hs

private def fsFalseSemanticsInst {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ) :
    FSFalseSemantics SS256 RS256 Pt (MsgPub ℓ) LibsignalCiphertextWithSalt32 where
  H Pre Post x := PubFalseHoare C ℓ encT idOf N Pre Post x
  pure _ ha := PubFalseHoare.pure C ℓ encT idOf N ha
  conseq hx hPre hPost := fun rc σ hpre z hz => hPost _ _ _ (hx rc σ (hPre _ _ hpre) z hz)
  bind hx hf := PubFalseHoare.bind C ℓ encT idOf N hx hf
  coin n := PubFalseHoare.query_inl C ℓ encT idOf N n
  tr sIdx hdr m hs := by
    intro Pre
    let q₀ : (FSPubSpec Pt ℓ).Domain := Sum.inl (.inl (.inl (.inl (.inl (hdr, m)))))
    have hq₀ : (_root_.CryptoGames.FSAEAD.transmitQuery (SenderState := SS256) (ReceiverState := RS256)
        (Ciphertext := CT32) hdr m) = liftM (OracleSpec.query q₀) := by
      rw [lift_inr_query_eq]; simp [_root_.CryptoGames.FSAEAD.transmitQuery, q₀]
    rw [hq₀, liftFSMultiBucket_run_query_eq sIdx q₀ hs]
    exact pubQuery_tr_false C ℓ encT idOf N sIdx hdr m hs
  cs sIdx hs := by
    intro Pre
    let q₀ : (FSPubSpec Pt ℓ).Domain := Sum.inl (.inl (.inl (.inr ())))
    have hq₀ : (_root_.CryptoGames.FSAEAD.corruptSenderQuery (SenderState := SS256) (ReceiverState := RS256)
        (AssocData := Header Pt) (Message := MsgPub ℓ) (Ciphertext := CT32)) = liftM (OracleSpec.query q₀) := by
      rw [lift_inr_query_eq]; simp [_root_.CryptoGames.FSAEAD.corruptSenderQuery, q₀]
    rw [hq₀, liftFSMultiBucket_run_query_eq sIdx q₀ hs]
    exact pubQuery_cs_false C ℓ encT idOf N sIdx hs
  dl sIdx hdr e hs := by
    intro Pre
    let q₀ : (FSPubSpec Pt ℓ).Domain := Sum.inl (.inr (hdr, e))
    have hq₀ : (_root_.CryptoGames.FSAEAD.deliverQuery (SenderState := SS256) (ReceiverState := RS256)
        (Message := MsgPub ℓ) hdr e) = liftM (OracleSpec.query q₀) := by
      rw [lift_inr_query_eq]; simp [_root_.CryptoGames.FSAEAD.deliverQuery, q₀]
    rw [hq₀, liftFSMultiBucket_run_query_eq sIdx q₀ hs]
    exact pubQuery_dl_false C ℓ encT idOf N sIdx hdr e hs
  ij sIdx hdr e hs := by
    intro Pre
    let q₀ : (FSPubSpec Pt ℓ).Domain := Sum.inr (hdr, e)
    have hq₀ : (_root_.CryptoGames.FSAEAD.injectQuery (SenderState := SS256) (ReceiverState := RS256)
        (Message := MsgPub ℓ) hdr e) = liftM (OracleSpec.query q₀) := by
      rw [lift_inr_query_eq]; simp [_root_.CryptoGames.FSAEAD.injectQuery, q₀]
    rw [hq₀, liftFSMultiBucket_run_query_eq sIdx q₀ hs]
    exact pubQuery_ij_false C ℓ encT idOf N sIdx hdr e hs
  and_prop _ := fun hx rc σ h z hz => hx h.1 rc σ h.2 z hz

attribute [local irreducible]
  Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth.redFSAuthMultiBucketProg in
theorem multiSessEndWinProbMix_redFSAuthMultiBucket_eq_zero
    {α : Type} (oa : ProbComp α)
    (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : α → Party → IdentityKey) (lam : α → Pt)
    (q qR B0 qep : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool)
    (A : α → OracleComp (unifSpec + CryptoGames.SM.spec (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) Bool)
    (hq : ∀ o ∈ support oa, CryptoGames.SM.MakesAtMostQueries (A o) q)
    (hqR : min (2 * q) (q + 2) ≤ qR) :
    let cut := authHopCutoff maxForwardJumps qR la
    𝒟[oa >>= fun o => Prod.fst <$> (simulateQ (sessLift
        (lazyInit fsInit (fsImpl (lIdeal C protoSignalCodec ℓ encT)
          (lAeadR C protoSignalCodec ℓ encT (idOf o)) (lChainPRG C.F) maxForwardJumps
          (hp cut cut la))))
        (multiSessPubToAD protoSignalCodec
          ((redFSAuthMultiBucketShallow ℓ Pt C Dh encPt encT (idOf o) (lam o) (q + 1) B0 qep
              gMain la tL par).eval (fun _ => A o) ()))).run (fun _ => none)] {true} = 0 := by
  refine evalDist_bind_eq_zero oa
    (fun o => Prod.fst <$> (simulateQ (sessLift
        (lazyInit fsInit (fsImpl (lIdeal C protoSignalCodec ℓ encT)
          (lAeadR C protoSignalCodec ℓ encT (idOf o)) (lChainPRG C.F) maxForwardJumps
          (hp (authHopCutoff maxForwardJumps qR la) (authHopCutoff maxForwardJumps qR la) la))))
        (multiSessPubToAD protoSignalCodec
          ((redFSAuthMultiBucketShallow ℓ Pt C Dh encPt encT (idOf o) (lam o) (q + 1) B0 qep
              gMain la tL par).eval (fun _ => A o) ()))).run (fun _ => none))
    fun o ho => ?_
  have hqb0 := redFSAuthMultiBucketProg_sess_isQueryBoundP ℓ Pt C Dh encPt encT (idOf o) (lam o)
    q B0 qep gMain la tL par (A o) (hq o ho)
  set AdvPub : MultiSessPubFsAdv Pt ℓ :=
    (redFSAuthMultiBucketShallow ℓ Pt C Dh encPt encT (idOf o) (lam o) (q + 1) B0 qep
      gMain la tL par).eval (fun _ => A o) ()
  have hqbAd : ∀ s, (multiSessPubToAD protoSignalCodec AdvPub).IsQueryBoundP
      (fun t => sessQueryAt s t = true) (min (2 * q) (q + 2)) := fun s =>
    multiSessPubToAD_isQueryBoundP_sessQueryAt protoSignalCodec AdvPub s (min (2 * q) (q + 2))
      ((hqb0 s).of_imp fun x hx => by rcases x with _ | ⟨_, _⟩ <;> exact hx)
  have heval_eq : AdvPub = _ :=
    redFSAuthMultiBucketShallow_eval_eq ℓ Pt C Dh encPt encT (idOf o) (lam o)
      q B0 qep gMain la tL par (A o) (hq o ho)
  cases la with
  | false =>
    rw [(allSessions_hp_eq_hpIdeal_main (lIdeal C protoSignalCodec ℓ encT)
      (lAeadR C protoSignalCodec ℓ encT (idOf o)) (lChainPRG C.F) maxForwardJumps
      (multiSessPubToAD protoSignalCodec AdvPub) (fun _ => min (2 * q) (q + 2))
      (N := authHopCutoff maxForwardJumps qR false) hqbAd
      (fun _ => by simpa [authHopCutoff] using hqR)).1]
    refine evalDist_fst_eq_zero_of_support_false
      (multiSessPubToAD_support_of_runPubIdeal C ℓ encT (idOf o)
        (authHopCutoff maxForwardJumps qR false) false AdvPub fun w hw => ?_)
    rw [heval_eq] at hw
    exact redFSAuthMultiBucket_false_hoare
      (fsFalseSemanticsInst C ℓ encT (idOf o) (authHopCutoff maxForwardJumps qR false))
      q qep (dhSchemeFb Dh) (rootPRNG C.F encPt)
      (fsClamp B0 (fsAtomicB C ℓ encT (idOf o) B0)) (lam o) gMain tL par (A o) (hq o ho)
      (fun _ => false) (fun _ => none) ⟨fun _ => rfl, fun _ => rfl⟩ w hw
  | true =>
    rw [(allSessions_hp_eq_hpIdeal_la (lIdeal C protoSignalCodec ℓ encT)
      (lAeadR C protoSignalCodec ℓ encT (idOf o)) (lChainPRG C.F) maxForwardJumps
      (multiSessPubToAD protoSignalCodec AdvPub) (fun _ => min (2 * q) (q + 2))
      (N := authHopCutoff maxForwardJumps qR true) hqbAd
      (fun _ => by simp only [authHopCutoff, ↓reduceIte]; exact Nat.add_le_add_right hqR _)).1]
    refine evalDist_fst_eq_zero_of_support_false
      (multiSessPubToAD_support_of_runPubIdeal C ℓ encT (idOf o)
        (authHopCutoff maxForwardJumps qR true) true AdvPub fun w hw => ?_)
    rw [heval_eq] at hw
    exact (redFSAuthMultiBucket_true_hoare
      (fsLaSemanticsInst C ℓ encT (idOf o) (authHopCutoff maxForwardJumps qR true))
      (q + 1) (dhSchemeFb Dh) (rootPRNG C.F encPt)
      (fsClamp B0 (fsAtomicB C ℓ encT (idOf o) B0)) (lam o) 1 qep gMain tL par (A o)
      (fun _ => false) (fun _ => none) (fun _ _ h => nomatch h) w hw).1

end

end Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeEndMix
