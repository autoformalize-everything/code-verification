/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Defs
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Coupling
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementWeak.Eager
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11Aux

/-!
# Eager mirror of the C side and the initial invariant

Relates the H1 game with `libsignalToModularSchemeSim`, `simCNoneWinEvent`, `hiddenSaltGame`, and
ambiguous stopping runs to `runSimCEager` from the initial joint state, and establishes the initial
invariant `simInvCX_init`. Also exports shared `probeRel` combinators reused by the tracker-halted
eager and spurious bridges.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.LibsignalSM.Proofs.Refinement

open CryptoGames.Ratchet CryptoGames.CKA CryptoGames.SM CryptoGames.SM.Construction
open CryptoGames.LibsignalSession CryptoGames.Ratchet.LibsignalInst CryptoGames.Ratchet.LibsignalSim
open CryptoGames.Ratchet.LibsignalSimC
open HMAC HKDF CBC LibsignalAead WireAEAD FSAEAD

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

local macro "BV256" : term => `(BitVec 256)
local macro "Bytes" : term => `(List (BitVec 8))
local macro "Fig8GS" pt:term:max l:term:max : term =>
  `(SM.GameState (Fig8St $pt) (LibsignalMsgPublicPart × Plain $l) (Fig8C $pt))
local macro "Fig8Sch" pt:term:max l:term:max : term =>
  `(SMScheme (BV256 × BV256) (Fig8St $pt) (LibsignalMsgPublicPart × Plain $l) BV256 (Fig8C $pt))
local macro "FSSch" pt:term:max l:term:max : term =>
  `(FSAEADScheme BV256 (FSAEAD.RatchetSenderState BV256)
      (FSAEAD.RatchetReceiverState BV256 BV256) (Header $pt)
      (LibsignalMsgPublicPart × Plain $l) (ℕ × LibsignalCiphertextWithSalt32))
local macro "SimCSt" pq:term:max pt:term:max l:term:max : term =>
  `(LibsignalToModularSchemeSimState $pq $pt $l)
local macro "SMSpec" pq:term:max l:term:max pqc:term:max : term =>
  `(SM.spec (GhostState $pq) (Plain $l) $pqc Bytes)
local macro "SMAdv" pq:term:max l:term:max pqc:term:max a:term:max : term =>
  `(SM.AdversaryComp (GhostState $pq) (Plain $l) $pqc Bytes $a)
set_option hygiene false in
local macro "p9" f:ident : term => `($f P ℓ Dh encPt encT decT idOf lam qep)

variable {Pt PQ PQC : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt] [Inhabited PQ]
  [SampleableType PQC] {ℓ : ℕ}

/-! ## Shared hook & `probeRel` combinators (`idHook` vs `probeHook`) -/

theorem idHook_lift {α : Type} (x : Fig8Comp Pt ℓ α) : (idHook (ℓ := ℓ)).lift x = x := rfl

theorem idHook_probe_run {S : Type} (Q : Party) (c : Fig8C Pt) (st : S) :
    (StateT.lift ((idHook (ℓ := ℓ)).probe Q c) : StateT S (Fig8Comp Pt ℓ) Unit).run st =
      pure ((), st) := rfl

section HookExp

variable (fig : Fig8Sch Pt ℓ) (qepF : ℕ)

theorem probeHook_lift_run {α : Type} (x : Fig8Comp Pt ℓ α) (gh : Fig8GS Pt ℓ × Bool) :
    ((probeHook fig qepF).lift x).run gh =
      ((simulateQ (fig8ImplH1 fig qepF) x).run gh.1 >>= fun p => pure (p.1, (p.2, gh.2))) := rfl

theorem probeHook_probe_run (Q : Party) (c' : Fig8C Pt) (gh : Fig8GS Pt ℓ × Bool) :
    ((probeHook fig qepF).probe Q c').run gh =
      pure ((), (gh.1, gh.2 || (fig.receive (gh.1.st Q) c').isSome)) := rfl

theorem run_h1_eq (b : Bool)
    (A : SM.Adversary (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) BV256 (Fig8C Pt)) :
    SM.run fig (2 + 1) qepF SM.Config.h1 b A = (do
      let k ← $ᵗ (BV256 × BV256)
      (simulateQ (fig8ImplH1 fig qepF) A).run (SM.initState fig k b)) := rfl

theorem zoomB_probeHook_run {α : Type} (x : StateT (SimState PQ Pt ℓ) (Fig8Comp Pt ℓ) α)
    (sC : SimCSt PQ Pt ℓ) (gh : Fig8GS Pt ℓ × Bool) :
    ((runOnBaseState (probeHook fig qepF) x).run sC).run gh =
      ((simulateQ (fig8ImplH1 fig qepF) (x.run sC.base)).run gh.1 >>= fun r =>
        pure ((r.1.1, { sC with base := r.1.2 }), (r.2, gh.2))) := by
  change (((probeHook fig qepF).lift (x.run sC.base) >>= fun p =>
    pure (p.1, { sC with base := p.2 })) : ProbeM Pt ℓ _).run gh = _
  rw [StateT.run_bind, probeHook_lift_run]
  simp only [bind_assoc, pure_bind, StateT.run_pure]

@[expose] def probeRel {S α : Type}
    (mId : StateT S (Fig8Comp Pt ℓ) α) (mPr : StateT S (ProbeM Pt ℓ) α) : Prop :=
  ∀ (st : S) (gh : Fig8GS Pt ℓ × Bool),
    (simulateQ (fig8ImplH1 fig qepF) (mId.run st)).run gh.1 =
      ((mPr.run st).run gh >>= fun r => pure (r.1, r.2.1))

theorem probeRel_pure {S α : Type} (a : α) :
    probeRel (S := S) fig qepF (pure a) (pure a) := fun _ _ => by simp

theorem probeRel_get {S : Type} : probeRel (S := S) fig qepF get get := fun _ _ => by simp

theorem probeRel_set {S : Type} (st' : S) :
    probeRel (S := S) fig qepF (set st') (set st') := fun _ _ => by simp

theorem probeRel_modify {S : Type} (f : S → S) :
    probeRel (S := S) fig qepF (modify f) (modify f) := fun _ _ => by simp

theorem probeRel_lift_hook {S α : Type} (x : Fig8Comp Pt ℓ α) :
    probeRel (S := S) fig qepF
      (StateT.lift (idHook.lift x)) (StateT.lift ((probeHook fig qepF).lift x)) := by
  intro st gh
  simp only [StateT.run_lift, idHook_lift, map_eq_bind_pure_comp, Function.comp_apply,
    simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, probeHook_lift_run,
    bind_assoc, pure_bind]

end HookExp

section ProbeRelImp

variable {fig : Fig8Sch Pt ℓ} {qepF : ℕ}

theorem probeRel_bind {S α β : Type}
    {mId : StateT S (Fig8Comp Pt ℓ) α} {mPr : StateT S (ProbeM Pt ℓ) α}
    {kId : α → StateT S (Fig8Comp Pt ℓ) β} {kPr : α → StateT S (ProbeM Pt ℓ) β}
    (hm : probeRel fig qepF mId mPr) (hk : ∀ a, probeRel fig qepF (kId a) (kPr a)) :
    probeRel fig qepF (mId >>= kId) (mPr >>= kPr) := by
  intro st gh
  simp only [StateT.run_bind, simulateQ_bind, bind_assoc]
  rw [hm st gh]; simp only [bind_assoc, pure_bind]
  congr 1; funext r; exact hk r.1.1 r.1.2 r.2

theorem probeRel_ite {S α : Type} {P_cond : Prop} [Decidable P_cond]
    {tId eId : StateT S (Fig8Comp Pt ℓ) α} {tPr ePr : StateT S (ProbeM Pt ℓ) α}
    (ht : probeRel fig qepF tId tPr) (he : probeRel fig qepF eId ePr) :
    probeRel fig qepF (if P_cond then tId else eId) (if P_cond then tPr else ePr) := by
  by_cases h : P_cond <;> simp only [h, ↓reduceIte]
  · exact ht
  · exact he

private theorem probeRel_probe {S : Type} (Q : Party) (c' : Fig8C Pt) :
    probeRel (S := S) fig qepF
      (StateT.lift (idHook.probe Q c')) (StateT.lift ((probeHook fig qepF).probe Q c')) := by
  intro st gh
  rw [idHook_probe_run]
  simp only [simulateQ_pure, StateT.run_pure, StateT.run_lift, map_eq_bind_pure_comp,
    Function.comp_apply, StateT.run_bind, probeHook_probe_run, pure_bind]

private theorem probeRel_zoomB {α : Type} (x : StateT (SimState PQ Pt ℓ) (Fig8Comp Pt ℓ) α) :
    probeRel (S := SimCSt PQ Pt ℓ) fig qepF
      (runOnBaseState idHook x) (runOnBaseState (probeHook fig qepF) x) := by
  intro sC gh
  change (simulateQ (fig8ImplH1 fig qepF)
      (idHook.lift (x.run sC.base) >>= fun p => pure (p.1, { sC with base := p.2 }))).run gh.1 =
    (((runOnBaseState (probeHook fig qepF) x).run sC).run gh >>= fun r => pure (r.1, r.2.1))
  rw [zoomB_probeHook_run]
  simp only [idHook_lift, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    bind_assoc, pure_bind]

theorem probeRel_liftS {S T α : Type}
    {mId : StateT S (Fig8Comp Pt ℓ) α} {mPr : StateT S (ProbeM Pt ℓ) α}
    (hm : probeRel fig qepF mId mPr) :
    probeRel (S := S × T) fig qepF
      (do let (s, tr) ← get; let (a, s') ← StateT.lift (mId.run s); set (s', tr); return a)
      (do let (s, tr) ← get; let (a, s') ← StateT.lift (mPr.run s); set (s', tr); return a) := by
  intro ⟨s, tr⟩ gh
  simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure,
    map_eq_bind_pure_comp, Function.comp_apply, simulateQ_bind, simulateQ_pure, bind_assoc,
    pure_bind]
  rw [hm s gh]; simp only [bind_assoc, pure_bind]

theorem probeRel_guardC {α : Type}
    {mId : StateT (SimCSt PQ Pt ℓ) (Fig8Comp Pt ℓ) (Option α)}
    {mPr : StateT (SimCSt PQ Pt ℓ) (ProbeM Pt ℓ) (Option α)}
    (hm : probeRel fig qepF mId mPr) :
    probeRel fig qepF (guardC mId) (guardC mPr) :=
  probeRel_bind (probeRel_get fig qepF) fun _ => probeRel_ite (probeRel_pure fig qepF none) hm

end ProbeRelImp

theorem probeRel_simRecvC (P : Params PQ PQC) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep : ℕ) (fig : Fig8Sch Pt ℓ) (fs : FSSch Pt ℓ)
    (qepF : ℕ) (Q : Party) (w : Bytes) (isDel : Bool) :
    probeRel fig qepF
      (simRecvC P encT decT qep fig fs idHook Q w isDel)
      (simRecvC P encT decT qep fig fs (probeHook fig qepF) Q w isDel) := by
  have hfwdAns : ∀ ci? T (pq' : PQ) c', probeRel fig qepF
      (fwdAnswerC qep fig fs idHook Q w isDel ci? T pq' c')
      (fwdAnswerC qep fig fs (probeHook fig qepF) Q w isDel ci? T pq' c') := fun ci? T pq' c' => by
    unfold fwdAnswerC
    refine probeRel_bind (probeRel_zoomB (PQ := PQ) _) fun res => ?_
    cases res with
    | none => exact probeRel_zoomB (PQ := PQ) _
    | some r => cases r <;> first
      | exact probeRel_zoomB (PQ := PQ) _
      | exact probeRel_bind (probeRel_modify fig qepF _) fun _ => probeRel_zoomB (PQ := PQ) _
  have hfwd : ∀ ci? T (pq' : PQ) honestC c', probeRel fig qepF
      (fwdC P qep fig fs idHook Q w isDel ci? T pq' honestC c')
      (fwdC P qep fig fs (probeHook fig qepF) Q w isDel ci? T pq' honestC c') :=
    fun ci? T pq' honestC c' => by
      unfold fwdC
      refine probeRel_bind (probeRel_get fig qepF) fun sC => ?_
      cases honestC with
      | none => exact hfwdAns ci? T pq' c'
      | some c =>
        refine probeRel_ite ?_ (hfwdAns ci? T pq' c')
        cases predictReceiveWithSnapshots fig fs P sC Q w c c' with
        | none => exact probeRel_bind (probeRel_probe Q c') fun _ => probeRel_pure fig qepF _
        | some r =>
          unfold resyncC
          cases r with
          | none => exact probeRel_pure fig qepF _
          | some p =>
            rcases p with ⟨t, i, pm⟩
            refine probeRel_bind (probeRel_lift_hook fig qepF _) fun res => ?_
            cases res with
            | none => exact probeRel_pure fig qepF _
            | some r' =>
              cases r' with
              | accepted _ _ _ =>
                exact probeRel_bind (probeRel_modify fig qepF _) fun _ => probeRel_zoomB (PQ := PQ) _
              | _ => exact probeRel_pure fig qepF _
  unfold simRecvC
  generalize (2 ^ 32 : ℕ) = maxI; generalize (25000 : ℕ) = maxSkip
  refine probeRel_bind (probeRel_get fig qepF) fun sC => ?_
  dsimp only
  refine probeRel_ite (probeRel_pure fig qepF _)
    (probeRel_ite (probeRel_pure fig qepF _)
      (probeRel_ite (probeRel_pure fig qepF _)
        (probeRel_ite (probeRel_pure fig qepF _) ?_)))
  cases (signalWireCodec P.codec).parse (w.take (w.length - 8)) with
  | none => exact probeRel_pure fig qepF _
  | some hb =>
    rcases hb with ⟨h, _⟩; dsimp only
    refine probeRel_ite (probeRel_pure fig qepF _)
      (probeRel_ite (probeRel_pure fig qepF _) ?_)
    cases P.spqr.recv (sC.base.pq Q) h.pqRatchet with
    | error _ => exact probeRel_pure fig qepF _
    | ok ps =>
      rcases ps with ⟨pq', salt⟩; dsimp only
      cases List.findIdx? (fun g => g.key == some h.senderRatchetKey) (sC.base.chains Q) with
      | some ci =>
        dsimp only
        exact probeRel_ite (probeRel_pure fig qepF _) (hfwd (some ci) h.senderRatchetKey pq' _ _)
      | none =>
        dsimp only
        refine probeRel_ite (probeRel_pure fig qepF _)
          (probeRel_ite (probeRel_pure fig qepF _) ?_)
        refine probeRel_ite
          (probeRel_bind (probeRel_modify fig qepF _) fun _ => ?_) ?_ <;>
        · refine probeRel_ite (probeRel_pure fig qepF _) ?_
          cases decT h.senderRatchetKey with
          | none => exact probeRel_pure fig qepF _
          | some T =>
            refine probeRel_ite ?_ (hfwd none h.senderRatchetKey pq' _ _)
            unfold fwdEvictC
            exact probeRel_bind (probeRel_get fig qepF) fun _ =>
              probeRel_ite (probeRel_bind (probeRel_probe Q _) fun _ => probeRel_pure fig qepF _)
                (hfwdAns none h.senderRatchetKey pq' _)

theorem probeRel_simCorrC (P : Params PQ PQC) (encT : Pt → PublicKey)
    (fig : Fig8Sch Pt ℓ) (qepF : ℕ) (Dh : DHFun BV256 Pt) (Q : Party) :
    probeRel fig qepF
      (simCorrC P encT idHook Dh Q) (simCorrC P encT (probeHook fig qepF) Dh Q) := by
  unfold simCorrC
  refine probeRel_bind (probeRel_get fig qepF) fun _ =>
    probeRel_ite (probeRel_pure fig qepF _)
      (probeRel_bind (probeRel_lift_hook fig qepF _) fun res => ?_)
  cases res with
  | none => exact probeRel_pure fig qepF _
  | some st => exact probeRel_bind (probeRel_set fig qepF _) fun _ => probeRel_pure fig qepF _

/-! ## Shared `stepSimCNone` / `stopped` / `InvB` lemmas -/

theorem cxSend_base (P : Params PQ PQC) (Dh : DHFun BV256 Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (Q : Party) (sC : SimCSt PQ Pt ℓ) (s' : SimState PQ Pt ℓ) (res : Option Bytes) :
    (cxSend P Dh encPt encT idOf lam Q sC s' res).base = s' := by
  cases res <;> rfl

theorem simRecvUsesCoin_none (P : Params PQ PQC) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (Q : Party) (w : Bytes) (isDel : Bool)
    (st : SimState PQ Pt ℓ × Fig8GS Pt ℓ) :
    simRecvUsesCoin P encT decT none Q w isDel st = false := by
  unfold simRecvUsesCoin
  have hnone : ((none : Option ℕ) == some st.1.amb) = false := rfl
  dsimp only; simp only [hnone, Bool.and_false, Bool.false_eq_true, ite_false]
  repeat' (first | rfl | split)

private theorem onAcceptPure_stopped {qep : ℕ} {Q : Party} {w : Bytes} {isDel : Bool}
    {t i : ℕ} {m : Plain ℓ} {ci? : Option ℕ} {T : PublicKey} {pq' : PQ} {s : SimState PQ Pt ℓ} :
    (onAcceptPure qep Q w isDel t i m ci? T pq' s).2.stopped = s.stopped := by
  unfold onAcceptPure; dsimp only; repeat' (first | rfl | split)

theorem simRecvStops_none (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun BV256 Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (Q : Party) (w : Bytes) (isDel : Bool) (st : SimState PQ Pt ℓ × Fig8GS Pt ℓ) :
    (p9 simRecvStops) none Q w isDel st = false := by
  have hst : ((p9 simRecvStep) none Q w isDel 0 st).2.1.stopped = st.1.stopped := by
    unfold simRecvStep; dsimp only
    have hnone : ((none : Option ℕ) == some st.1.amb) = false := rfl
    have stepIte : ∀ {P_c : Prop} [Decidable P_c]
        {a b : Option (RecvResult (Plain ℓ)) × (SimState PQ Pt ℓ × Fig8GS Pt ℓ)},
        a.2.1.stopped = st.1.stopped → b.2.1.stopped = st.1.stopped →
        (if P_c then a else b).2.1.stopped = st.1.stopped := fun ha hb => by split <;> assumption
    refine stepIte rfl (stepIte rfl (stepIte rfl (stepIte rfl (stepIte rfl ?_))))
    cases (signalWireCodec P.codec).parse (List.take (w.length - 8) w) with
    | none => rfl
    | some hb =>
      rcases hb with ⟨h, _⟩; dsimp only; refine stepIte rfl ?_
      cases P.spqr.recv (st.1.pq Q) h.pqRatchet with
      | error _ => rfl
      | ok ps =>
        rcases ps with ⟨pq', salt⟩; dsimp only
        cases List.findIdx? (fun g => g.key == some h.senderRatchetKey) (st.1.chains Q) with
        | some ci => dsimp only; exact stepIte rfl (by simp [onAnswerPure_stopped])
        | none =>
          dsimp only; refine stepIte rfl (stepIte rfl ?_)
          simp only [hnone, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          refine stepIte (by dsimp only; split <;> rfl) ?_
          cases decT h.senderRatchetKey with
          | none => dsimp only; split <;> rfl
          | some T => simp only [onAnswerPure_stopped]; split <;> rfl
  unfold simRecvStops; rw [hst]; cases st.1.stopped <;> simp

theorem stepSimC_none_eq (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun BV256 Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (q : (SMSpec PQ ℓ PQC).Domain) (x : JointC PQ Pt ℓ) :
    (p9 stepSimC) none q x = (p9 stepSimCNone) q x := by
  rcases q with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q) <;>
    simp [stepSimC, simRecvStops_none]

theorem pq_update_inv {PQ : Type} {Inv : PQ → Prop} {pq : Party → PQ} {Q : Party} {pq' : PQ}
    (hpq : ∀ R, Inv (pq R)) (hpq' : Inv pq') :
    ∀ R, Inv (Function.update pq Q pq' R) := fun R => by
  by_cases hR : R = Q
  · subst hR; simpa using hpq'
  · simpa [Function.update_of_ne hR] using hpq R

theorem mkPub_invB (P : Params PQ PQC) {q r : ℕ} {Inv : ℕ → PQ → Prop}
    (hS : SpqrCLocal P.spqr q Inv) (hr0 : 0 < r)
    (s : SimState PQ Pt ℓ) (Q : Party) (rq : PQC) (pn : BitVec 32)
    (pq' : PQ) (pub : LibsignalMsgPublicPart)
    (hpq : ∀ R, InvB Inv q r (s.pq R))
    (hmk : LibsignalSim.mkPub (P := P) s Q rq pn = some (pq', pub)) :
    InvB Inv q (r - 1) pq' := by
  unfold LibsignalSim.mkPub at hmk; rw [Option.map_eq_some_iff] at hmk
  rcases hmk with ⟨⟨st', _, _⟩, hsend, hpair⟩
  have hpq' : st' = pq' := congrArg Prod.fst hpair; subst hpq'
  exact InvB.send hS hr0 (hpq Q) hsend

theorem initSimC_pqInvB (P : Params PQ PQC) (Inv : ℕ → PQ → Prop) (q : ℕ)
    (hS : SpqrCLocal P.spqr q Inv) (pqrKey : BV256) :
    ∀ Q, InvB Inv q q
      ((initSimC (Pt := Pt) (ℓ := ℓ) (P.spqr.init .a2b pqrKey)
        (P.spqr.init .b2a pqrKey)).base.pq Q) := fun Q => by
  cases Q <;> simpa [initSimC, initSim] using InvB.init hS _ pqrKey

theorem stepSimCNone_recv_preserve (P : Params PQ PQC) (Inv : ℕ → PQ → Prop) (ℓ : ℕ)
    (Dh : DHFun BV256 Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep q r : ℕ)
    (hS : SpqrCLocal P.spqr q Inv) (Q : Party) (w : Bytes) (isDel : Bool)
    (x : JointC PQ Pt ℓ) (hpq : ∀ R, InvB Inv q r (x.1.base.pq R)) :
    let q_sm : (SMSpec PQ ℓ PQC).Domain :=
      if isDel then .inl (.inl (.inr (Q, w))) else .inl (.inr (Q, w))
    ∀ z ∈ support ((p9 stepSimCNone) q_sm x),
      z.2.1.base.stopped = x.1.base.stopped ∧ ∀ R, InvB Inv q (r - 1) (z.2.1.base.pq R) := by
  intro q_sm
  let Inv' := InvB Inv q r
  let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
  let fs := lFS P.C P.codec ℓ encT idOf 25000
  let inv : SimCSt PQ Pt ℓ → Fig8GS Pt ℓ × Bool → Prop :=
    fun sC _ => sC.base.stopped = x.1.base.stopped ∧ ∀ R, Inv' (sC.base.pq R)
  have honAcc : ∀ t i m ci? T pq', Inv' pq' →
      SimProbePres inv (runOnBaseState (probeHook fig (qep + 1))
        (LibsignalSim.onAccept (qep := qep) Q w true t i m ci? T pq')) :=
    fun t i m ci? T pq' hpq' sC gh ⟨hstop0, hpq0⟩ r0 hr0 => by
      rw [zoomB_probeHook_run, onAccept_run_eq] at hr0
      simp only [simulateQ_pure, StateT.run_pure, pure_bind, support_pure,
        Set.mem_singleton_iff] at hr0; subst hr0
      refine ⟨onAcceptPure_stopped.trans hstop0, ?_⟩
      have hupd := pq_update_inv (Q := Q) hpq0 hpq'
      unfold onAcceptPure; dsimp only
      cases sC.base.mir.inTransit Q.other w <;> assumption
  have hguard : ∀ isDel', SimProbePres inv
      (guardC (simRecvC P encT decT qep fig fs (probeHook fig (qep + 1)) Q w isDel')) :=
    fun isDel' => by
      have hrecv : SimProbePres inv
          (simRecvC P encT decT qep fig fs (probeHook fig (qep + 1)) Q w isDel') :=
        simRecvC_support_preserve inv Inv'
          (fun _ _ _ hs hp ⟨h1, h2⟩ => ⟨hs.trans h1, by rw [hp]; exact h2⟩)
          (fun _ _ _ h _ _ => h) (fun _ _ _ h => h)
          (fun _ _ _ _ _ ⟨_, hpq0⟩ hs => spqrCLocal_closedRecv hS _ _ _ _ (hpq0 Q) hs)
          honAcc
          (fun ci? T pq' res' hpq' sC gh ⟨hstop0, hpq0⟩ r0 hr0 => by
            rw [zoomB_probeHook_run, onAnswer_run_eq] at hr0
            simp only [simulateQ_pure, StateT.run_pure, pure_bind, support_pure,
              Set.mem_singleton_iff] at hr0; subst hr0
            refine ⟨(onAnswerPure_stopped qep Q w isDel' ci? T pq' res' sC.base).trans hstop0, ?_⟩
            unfold onAnswerPure
            cases res' with
            | none => exact hpq0
            | some rr =>
              cases rr with
              | rejected => exact hpq0
              | accepted t i pm =>
                have hupd := pq_update_inv (Q := Q) hpq0 hpq'
                unfold onAcceptPure; dsimp only
                split
                · cases sC.base.mir.inTransit Q.other w <;> assumption
                · split
                  · exact hpq0
                  · split <;> assumption)
      intro sC gh h r0 hr0
      unfold guardC at hr0
      simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind] at hr0
      split at hr0
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr0; subst hr0; exact h
      · exact hrecv sC gh h r0 hr0
  dsimp only [q_sm]
  cases isDel <;> (
    intro z hz; unfold stepSimCNone at hz; rw [MonadAttach.mem_support_bind] at hz
    rcases hz with ⟨res, hres, hz⟩; simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
    obtain ⟨hstop', hpq'⟩ := hguard _ x.1 x.2 ⟨rfl, hpq⟩ res hres
    exact ⟨hstop', fun R => InvB.mono (by omega) (hpq' R)⟩)

theorem stepSimCNone_corr_preserve (P : Params PQ PQC) (Inv : ℕ → PQ → Prop) (ℓ : ℕ)
    (Dh : DHFun BV256 Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep q r : ℕ)
    (Q : Party) (x : JointC PQ Pt ℓ) (hpq : ∀ R, InvB Inv q r (x.1.base.pq R)) :
    ∀ z ∈ support ((p9 stepSimCNone) (.inr Q) x),
      z.2.1.base.stopped = x.1.base.stopped ∧ ∀ R, InvB Inv q (r - 1) (z.2.1.base.pq R) := by
  intro z hz
  unfold stepSimCNone at hz; rw [MonadAttach.mem_support_bind] at hz
  rcases hz with ⟨res, hres, hz⟩; simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
  unfold simImplC guardC simCorrC at hres
  simp only [HAdd.hAdd, Add.add, QueryImpl.add, Sum.elim, StateT.run_bind, StateT.run_get,
    StateT.run_pure, pure_bind] at hres
  have hdone : res.1.2.base.stopped = x.1.base.stopped ∧ ∀ R, InvB Inv q r (res.1.2.base.pq R) := by
    split at hres
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hres
      subst hres; exact ⟨rfl, hpq⟩
    · simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind] at hres
      split at hres
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hres
        subst hres; exact ⟨rfl, hpq⟩
      · simp only [LibsignalSimC.liftC, StateT.run_bind, StateT.run_lift, map_eq_bind_pure_comp,
          Function.comp_apply, bind_assoc, pure_bind, MonadAttach.mem_support_bind] at hres
        rcases hres with ⟨⟨r_opt, _⟩, _, hres⟩
        cases r_opt <;>
          (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at hres; subst hres; exact ⟨rfl, hpq⟩)
  exact ⟨hdone.1, fun R => InvB.mono (by omega) (hdone.2 R)⟩

/-! ## Eager coin bridge (`runSimCNone` ↔ `runSimCEager`) & stopping slots -/

section ClusterEager

variable {P : Params PQ PQC} {Inv : ℕ → PQ → Prop} {ℓ : ℕ} {Dh : DHFun BV256 Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {idOf : Party → IdentityKey} {lam : Pt} {qep q : ℕ}

private def c1a_runSimCNone {α : Type} (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun BV256 Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (oa : SMAdv PQ ℓ PQC α) (x : JointC PQ Pt ℓ) : ProbComp (α × JointC PQ Pt ℓ) :=
  let impl : QueryImpl (unifSpec + SMSpec PQ ℓ PQC) (StateT (JointC PQ Pt ℓ) ProbComp) :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (JointC PQ Pt ℓ) ProbComp) +
    fun q => StateT.mk fun x => (p9 stepSimCNone) q x
  (simulateQ impl oa).run x

private theorem c1a_runSimCNone_inl_bind {α : Type} (u : unifSpec.Domain)
    (cont : unifSpec.Range u → SMAdv PQ ℓ PQC α) (x : JointC PQ Pt ℓ) :
    (p9 c1a_runSimCNone)
        (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ PQC) (.inl u)) >>= cont) x =
      (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun y =>
        (p9 c1a_runSimCNone) (cont y) x := by
  simp only [c1a_runSimCNone, simulateQ_query_bind, OracleQuery.input_query,
    OracleQuery.cont_query, id_eq, StateT.run_bind]
  change ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun y =>
    pure (y, x)) >>= _ = _
  simp only [bind_assoc, pure_bind]

private theorem c1a_runSimCNone_inr_bind {α : Type} (q : (SMSpec PQ ℓ PQC).Domain)
    (cont : (SMSpec PQ ℓ PQC).Range q → SMAdv PQ ℓ PQC α) (x : JointC PQ Pt ℓ) :
    (p9 c1a_runSimCNone)
        (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ PQC) (.inr q)) >>= cont) x =
      (p9 stepSimCNone) q x >>= fun r => (p9 c1a_runSimCNone) (cont r.1) r.2 := by
  simp only [c1a_runSimCNone, simulateQ_query_bind, OracleQuery.input_query,
    OracleQuery.cont_query, id_eq, StateT.run_bind]; rfl

private theorem c1a_simulateQ_probeHook_eq_runSimCNone {α : Type}
    (oa : SMAdv PQ ℓ PQC α) (x : JointC PQ Pt ℓ) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    let fs := lFS P.C P.codec ℓ encT idOf 25000
    (((simulateQ (simImplC (P := P) (encT := encT) (decT := decT) (qep := qep) (fig := fig)
        (fs := fs) (H := probeHook fig (qep + 1)) Dh) oa).run x.1).run x.2 >>=
      fun r => pure (r.1.1, (r.1.2, r.2))) = (p9 c1a_runSimCNone) oa x := by
  intro fig fs
  induction oa using OracleComp.inductionOn generalizing x with
  | pure a => simp [c1a_runSimCNone]
  | query_bind t cont ih =>
    cases t with
    | inl u =>
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq,
        simulateQ_query_bind, StateT.run_bind, bind_assoc, c1a_runSimCNone_inl_bind]
      have h1 : (((simImplC (P := P) (encT := encT) (decT := decT) (qep := qep) (fig := fig)
          (fs := fs) (H := probeHook fig (qep + 1)) Dh (.inl u)).run x.1).run x.2) =
          ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>=
            fun y => pure ((y, x.1), x.2)) := by
        change (((StateT.lift ((probeHook fig (qep + 1)).lift
          (OracleSpec.query (spec := unifSpec +
            SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) BV256 (Fig8C Pt)) (.inl u))) :
          StateT (SimCSt PQ Pt ℓ) (ProbeM Pt ℓ) _).run x.1).run x.2) = _
        simp only [StateT.run_lift, map_eq_bind_pure_comp, Function.comp_apply, StateT.run_bind,
          probeHook_lift_run, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_eq, bind_assoc, pure_bind, StateT.run_pure]
        change ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>=
          fun y => pure (y, x.2.1)) >>= _ = _
        simp only [bind_assoc, pure_bind]
      change (((simImplC (P := P) (encT := encT) (decT := decT) (qep := qep) (fig := fig)
        (fs := fs) (H := probeHook fig (qep + 1)) Dh (.inl u)).run x.1).run x.2 >>= _) = _
      rw [h1]; simp only [bind_assoc, pure_bind]; congr 1; funext y; exact ih y x
    | inr q =>
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq,
        simulateQ_query_bind, StateT.run_bind, bind_assoc, c1a_runSimCNone_inr_bind]
      unfold stepSimCNone; simp only [bind_assoc, pure_bind]; congr 1; funext r
      exact ih r.1.1 (r.1.2, r.2)

private theorem c1a_liftM_unif256_run (fig : Fig8Sch Pt ℓ) (qepF : ℕ) (s : Fig8GS Pt ℓ) :
    (simulateQ (fig8ImplH1 fig qepF)
      (liftM ($ᵗ BV256 : ProbComp BV256) : Fig8Comp Pt ℓ BV256)).run s =
      (($ᵗ BV256 : ProbComp BV256) >>= fun pqrKey => pure (pqrKey, s)) := by
  unfold fig8ImplH1; rw [Construction.AuthL11.simulateQ_liftM_run]

private theorem c1a_hiddenSaltGame_eq_runSimCNone (A : LibAdv PQ PQC ℓ) :
    let sm := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    (p9 hiddenSaltGame) A =
      (($ᵗ Bool : ProbComp Bool) >>= fun b =>
        ($ᵗ (BV256 × BV256) : ProbComp _) >>= fun k =>
          ($ᵗ BV256 : ProbComp _) >>= fun pqrKey =>
            (p9 c1a_runSimCNone) A
              (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
               SM.initState sm k b, false) >>= fun z => pure z.2.2.2) := by
  intro sm; unfold hiddenSaltGame simRunCWith
  congr 1; funext b; congr 1; funext k
  simp only [StateT.run'_eq, map_eq_bind_pure_comp, Function.comp_apply,
    StateT.run_bind, StateT.run_pure, probeHook_lift_run, bind_assoc, pure_bind]
  change (do
      let p ← (simulateQ (fig8ImplH1 sm (qep + 1)) (liftM ($ᵗ BV256))).run (SM.initState sm k b)
      let x ← (((simulateQ (simImplC P encT decT qep sm (lFS P.C P.codec ℓ encT idOf 25000)
        (probeHook sm (qep + 1)) Dh) A).run
        (initSimC (P.spqr.init .a2b p.1) (P.spqr.init .b2a p.1))).run (p.2, false))
      pure x.2.2) = _
  rw [c1a_liftM_unif256_run]; simp only [bind_assoc, pure_bind]
  congr 1; funext pqrKey
  rw [← c1a_simulateQ_probeHook_eq_runSimCNone A
    (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey), SM.initState sm k b, false)]
  simp only [bind_assoc, pure_bind]; rfl

private theorem c1a_simRunC_none_eq_runSimCNone (A : LibAdv PQ PQC ℓ)
    (post : Bool → Bool → Fig8GS Pt ℓ → Bool) :
    let sm := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    (($ᵗ Bool : ProbComp Bool) >>= fun b =>
      SM.run sm (2 + 1) (qep + 1) SM.Config.h1 b
        ((p9 Refine.libsignalToModularSchemeSim) A) >>= fun r => pure (post b r.1 r.2)) =
      (($ᵗ Bool : ProbComp Bool) >>= fun b =>
        ($ᵗ (BV256 × BV256) : ProbComp _) >>= fun k =>
          ($ᵗ BV256 : ProbComp _) >>= fun pqrKey =>
            (p9 c1a_runSimCNone) A
              (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
               SM.initState sm k b, false) >>= fun z => pure (post b z.1 z.2.2.1)) := by
  intro sm
  let fs := lFS P.C P.codec ℓ encT idOf 25000
  have hrel : ∀ {α : Type} (oa : SMAdv PQ ℓ PQC α), probeRel sm (qep + 1)
      (simulateQ (simImplC P encT decT qep sm fs idHook Dh) oa)
      (simulateQ (simImplC P encT decT qep sm fs (probeHook sm (qep + 1)) Dh) oa) := by
    have hsend : ∀ Q m₀ chal r, probeRel sm (qep + 1)
        (simSendC P qep sm idHook Q m₀ chal r)
        (simSendC P qep sm (probeHook sm (qep + 1)) Q m₀ chal r) := fun Q m₀ chal r => by
      unfold simSendC
      refine probeRel_bind (probeRel_zoomB (PQ := PQ) _) fun res => ?_
      cases res with
      | none => exact probeRel_pure sm (qep + 1) none
      | some w => exact probeRel_bind (probeRel_get sm (qep + 1)) fun _ =>
          probeRel_bind (probeRel_set sm (qep + 1) _) fun _ => probeRel_pure sm (qep + 1) (some w)
    intro α oa; induction oa using OracleComp.inductionOn with
    | pure a => simp only [simulateQ_pure]; exact probeRel_pure sm (qep + 1) a
    | query_bind t cont ih =>
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
      refine probeRel_bind ?_ ih
      rcases t with u | ((((⟨Q, m₀, r'⟩ | ⟨Q, m₀, m₁, r'⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
      · exact probeRel_lift_hook sm (qep + 1) _
      · exact probeRel_guardC (hsend Q m₀ none r')
      · exact probeRel_guardC (hsend Q m₀ (some m₁) r')
      · exact probeRel_guardC (probeRel_simRecvC P encT decT qep sm fs (qep + 1) Q w true)
      · exact probeRel_guardC (probeRel_simRecvC P encT decT qep sm fs (qep + 1) Q w false)
      · exact probeRel_guardC (probeRel_simCorrC P encT sm (qep + 1) Dh Q)
  unfold Refine.libsignalToModularSchemeSim runLibsignalToModularSchemeSim simRunCWith
  congr 1; funext b; rw [run_h1_eq]; simp only [bind_assoc]
  congr 1; funext k
  simp only [idHook_lift, StateT.run'_eq, map_eq_bind_pure_comp, Function.comp_apply,
    simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
  change (do
      let x ← (simulateQ (fig8ImplH1 sm (qep + 1)) (liftM ($ᵗ BV256))).run (SM.initState sm k b)
      let x ← (simulateQ (fig8ImplH1 sm (qep + 1))
        ((simulateQ (simImplC P encT decT qep sm fs idHook Dh) A).run
          (initSimC (P.spqr.init .a2b x.1) (P.spqr.init .b2a x.1)))).run x.2
      pure (post b x.1.1 x.2)) = _
  rw [c1a_liftM_unif256_run]; simp only [bind_assoc, pure_bind]
  congr 1; funext pqrKey
  rw [← c1a_simulateQ_probeHook_eq_runSimCNone A
    (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey), SM.initState sm k b, false)]
  change (simulateQ (fig8ImplH1 sm (qep + 1))
      ((simulateQ (simImplC P encT decT qep sm fs idHook Dh) A).run
        (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)))).run
      (SM.initState sm k b, false).1 >>= _ = _
  rw [hrel A]; simp only [bind_assoc, pure_bind]; rfl

private theorem c1a_stepSimCNone_send_eq (Q : Party) (m₀ : Plain ℓ)
    (chal : Option (Plain ℓ)) (rc : Option PQC) (x : JointC PQ Pt ℓ) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    (((guardC (simSendC (P := P) (qep := qep) (fig := fig) (H := probeHook fig (qep + 1))
        Q m₀ chal rc)).run x.1).run x.2) >>= (fun r => pure (r.1.1, (r.1.2, r.2))) =
    ((simulateQ (fig8ImplH1 fig (qep + 1))
        ((LibsignalSim.guard (LibsignalSim.simSend (P := P) (qep := qep) Q m₀ chal rc)).run
          x.1.base)).run x.2.1 >>= fun r => pure (r.1.1, (r.1.2, r.2))) >>= fun res =>
      pure (res.1, (cxSend P Dh encPt encT idOf lam Q x.1 res.2.1 res.1, res.2.2, x.2.2)) := by
  intro fig; unfold guardC LibsignalSim.guard simSendC
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hstop : x.1.base.stopped
  · simp [hstop, cxSend]
  · simp only [hstop, Bool.false_eq_true, ite_false, StateT.run_bind,
      zoomB_probeHook_run, bind_assoc, pure_bind]
    congr 1; funext r
    cases r1 : r.1.1 <;>
      (simp [r1, cxSend, fig, StateT.run_get, StateT.run_set, StateT.run_bind, StateT.run_pure]
       try rfl)

private theorem c1a_evalDist_stepSimCEager_none {Inv' : PQ → Prop}
    (q_sm : (SMSpec PQ ℓ PQC).Domain) (x : JointC PQ Pt ℓ)
    (G : (SMSpec PQ ℓ PQC).Range q_sm → JointC PQ Pt ℓ → (Party → BV256) → ProbComp Bool)
    (hpq : ∀ Q, Inv' (x.1.base.pq Q)) (hW0 : Corr.SpqrSendTotalOn P.spqr Inv') :
    𝒟[withEagerCoins x.1.base.mir (fun ec =>
        (p9 stepSimCEager) none q_sm x ec >>= fun r => G r.1 r.2.1 r.2.2)] =
      𝒟[(p9 stepSimCNone) q_sm x >>= fun r => withEagerCoins r.2.1.base.mir (G r.1 r.2)] := by
  rcases q_sm with ((((⟨Q, m₀, rc⟩ | ⟨Q, m₀, m₁, rc⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · unfold stepSimCEager stepSimCEagerTransmit; simp only [bind_assoc, pure_bind]
    have htr : (p9 stepSimCNone) (.inl (.inl (.inl (.inl (Q, m₀, rc))))) x =
        (p9 stepSim) none (.inl (.inl (.inl (.inl (Q, m₀, rc))))) x.sim >>= fun res =>
          pure (res.1, (cxSend P Dh encPt encT idOf lam Q x.1 res.2.1 res.1, res.2.2, x.2.2)) := by
      simpa [stepSimCNone, simImplC, stepSim, stepSimNone, LibsignalSim.simImpl, fig8ImplH1,
        JointC.sim] using c1a_stepSimCNone_send_eq Q m₀ none rc x
    change 𝒟[withEagerCoins x.sim.1.mir (fun ec =>
        (p9 stepSimEagerTransmit) none Q m₀ rc x.sim ec >>= fun res =>
        G res.1 (cxSend P Dh encPt encT idOf lam Q x.1 res.2.1.1 res.1, res.2.1.2, x.2.2)
          res.2.2)] = _
    rw [evalDist_stepSimEagerTransmitW (st := x.sim)
      (fun ans st' ec' => G ans (cxSend P Dh encPt encT idOf lam Q x.1 st'.1 ans, st'.2, x.2.2) ec')
      hpq hW0, htr]
    simp only [bind_assoc, pure_bind, cxSend_base]
  · unfold stepSimCEager stepSimCEagerChall; simp only [bind_assoc, pure_bind]
    have hch : (p9 stepSimCNone) (.inl (.inl (.inl (.inr (Q, m₀, m₁, rc))))) x =
        (p9 stepSim) none (.inl (.inl (.inl (.inr (Q, m₀, m₁, rc))))) x.sim >>= fun res =>
          pure (res.1, (cxSend P Dh encPt encT idOf lam Q x.1 res.2.1 res.1, res.2.2, x.2.2)) := by
      simpa [stepSimCNone, simImplC, stepSim, stepSimNone, LibsignalSim.simImpl, fig8ImplH1,
        JointC.sim] using c1a_stepSimCNone_send_eq Q m₀ (some m₁) rc x
    change 𝒟[withEagerCoins x.sim.1.mir (fun ec =>
        (p9 stepSimEagerChall) none Q m₀ m₁ rc x.sim ec >>= fun res =>
        G res.1 (cxSend P Dh encPt encT idOf lam Q x.1 res.2.1.1 res.1, res.2.1.2, x.2.2)
          res.2.2)] = _
    rw [evalDist_stepSimEagerChallW (st := x.sim)
      (fun ans st' ec' => G ans (cxSend P Dh encPt encT idOf lam Q x.1 st'.1 ans, st'.2, x.2.2) ec')
      hpq hW0, hch]
    simp only [bind_assoc, pure_bind, cxSend_base]
  all_goals
    simp only [stepSimCEager, stepSimCEagerDeliver, stepSimCEagerInject, stepSimCEagerCorr,
      simRecvUsesCoin_none, Bool.false_and, Bool.false_eq_true, ite_false, evictStopsC_none,
      stepSimC_none_eq, bind_assoc, pure_bind]
    exact evalDist_withEagerCoins_step_unused x.1.base.mir
      ((p9 stepSimCNone) _ x) (fun r => r.2.1.base.mir) (fun r => G r.1 r.2)

private theorem c1a_stepSim_send_pqInvB {r : ℕ} (hS : SpqrCLocal P.spqr q Inv) (hr0 : 0 < r)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (rc : Option PQC)
    (st : SimState PQ Pt ℓ × Fig8GS Pt ℓ) (hpq : ∀ R, InvB Inv q r (st.1.pq R))
    (z : Option Bytes × (SimState PQ Pt ℓ × Fig8GS Pt ℓ))
    (hz : z ∈ support (
      let sm := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
      let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (Fig8GS Pt ℓ) ProbComp) +
        SM.oracleImpl sm 3 (qep + 1) SM.Config.h1
      (simulateQ impl ((LibsignalSim.guard (LibsignalSim.simSend (P := P) (qep := qep)
        Q m₀ chal rc)).run st.1)).run st.2 >>= (fun x => pure (x.1.1, (x.1.2, x.2))))) :
    ∀ R, InvB Inv q (r - 1) (z.2.1.pq R) := by
  have hpqm : ∀ R, InvB Inv q (r - 1) (st.1.pq R) := fun R => InvB.mono (by omega) (hpq R)
  let sm := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (Fig8GS Pt ℓ) ProbComp) +
    SM.oracleImpl sm 3 (qep + 1) SM.Config.h1
  change z ∈ support ((simulateQ impl ((LibsignalSim.guard (LibsignalSim.simSend (P := P)
    (qep := qep) Q m₀ chal rc)).run st.1)).run st.2 >>= (fun x => pure (x.1.1, (x.1.2, x.2)))) at hz
  unfold LibsignalSim.guard LibsignalSim.simSend at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  by_cases hstop : st.1.stopped; · simp [hstop] at hz; subst hz; exact hpqm
  simp only [hstop, Bool.false_eq_true, ite_false, StateT.run_bind, StateT.run_get, pure_bind] at hz
  by_cases hmir : st.1.mir.win || !(SM.noBobSendInEpoch0 st.1.mir Q)
  · simp [hmir] at hz; subst hz; exact hpqm
  simp only [hmir, Bool.false_eq_true, ite_false] at hz
  cases hep : st.1.mir.epMgmt 3 qep Q rc.isSome with
  | none => simp [hep] at hz; subst hz; exact hpqm
  | some s₁ =>
    simp only [hep] at hz
    by_cases hch : chal.isSome && !(s₁.safeCh 3 Q); · simp [hch] at hz; subst hz; exact hpqm
    simp only [hch, Bool.false_eq_true, ite_false] at hz
    cases rc <;> (
      simp only [pure_bind, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc] at hz
      rw [simulateQ_coin_run] at hz; simp only [bind_assoc] at hz
      rw [MonadAttach.mem_support_bind] at hz)
    on_goal 1 => rcases hz with ⟨rq, _, hzb⟩
    on_goal 2 => rename_i rq; rcases hz with ⟨_, _, hzb⟩
    all_goals
      cases hmk : LibsignalSim.mkPub (P := P) st.1 Q rq
          (if s₁.epoch Q ≠ st.1.mir.epoch Q then BitVec.ofNat 32 (st.1.mir.idx Q - 1) else st.1.pn Q) with
      | none => simp only [hmk] at hzb; simp at hzb; subst hzb; exact hpqm
      | some pp =>
        rcases pp with ⟨pq', pub⟩
        have hupd := pq_update_inv (Q := Q) hpqm (mkPub_invB P hS hr0 st.1 Q rq _ pq' pub hpq hmk)
        simp only [hmk] at hzb
        cases chal with
        | none =>
          simp only [LibsignalSim.liftQ, StateT.run_bind, StateT.run_lift, map_eq_bind_pure_comp,
            Function.comp_apply, bind_assoc, pure_bind] at hzb
          rw [simulateQ_transmitQuery_run] at hzb
          by_cases hw : st.2.win; · simp [hw] at hzb; subst hzb; exact hpqm
          simp only [hw, Bool.false_eq_true, ite_false, bind_assoc] at hzb
          rw [MonadAttach.mem_support_bind] at hzb; rcases hzb with ⟨cb, _, hzb⟩
          cases hz1 : (transmitPure sm 3 (qep + 1) Q (pub, m₀) cb.1 cb.2 st.2).1 <;>
            simp [hz1, sm, LibsignalSim.putS, StateT.run_bind, StateT.run_set] at hzb <;>
            subst hzb <;> assumption
        | some m₁ =>
          simp only [LibsignalSim.liftQ, StateT.run_bind, StateT.run_lift, map_eq_bind_pure_comp,
            Function.comp_apply, bind_assoc, pure_bind] at hzb
          rw [simulateQ_challQuery_run] at hzb
          by_cases hw : st.2.win; · simp [hw] at hzb; subst hzb; exact hpqm
          simp only [hw, Bool.false_eq_true, ite_false, bind_assoc] at hzb
          rw [MonadAttach.mem_support_bind] at hzb; rcases hzb with ⟨cb, _, hzb⟩
          cases hz1 : (challPure sm 3 (qep + 1) SM.Config.h1 Q (pub, m₀) (pub, m₁) cb.1 cb.2 st.2).1 <;>
            simp [hz1, sm, LibsignalSim.putS, StateT.run_bind, StateT.run_set] at hzb <;>
            subst hzb <;> assumption

private theorem c1a_stepSimCNone_pqInvB {r : ℕ} (hS : SpqrCLocal P.spqr q Inv) (hr0 : 0 < r)
    (q_sm : (SMSpec PQ ℓ PQC).Domain) (x : JointC PQ Pt ℓ)
    (hpq : ∀ R, InvB Inv q r (x.1.base.pq R)) :
    ∀ z ∈ support ((p9 stepSimCNone) q_sm x), ∀ R, InvB Inv q (r - 1) (z.2.1.base.pq R) := by
  intro z hz
  rcases q_sm with ((((⟨Q, m₀, rc⟩ | ⟨Q, m₀, m₁, rc⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · have htr : (p9 stepSimCNone) (.inl (.inl (.inl (.inl (Q, m₀, rc))))) x =
        (p9 stepSim) none (.inl (.inl (.inl (.inl (Q, m₀, rc))))) x.sim >>= fun res =>
          pure (res.1, (cxSend P Dh encPt encT idOf lam Q x.1 res.2.1 res.1, res.2.2, x.2.2)) := by
      simpa [stepSimCNone, simImplC, stepSim, stepSimNone, LibsignalSim.simImpl, fig8ImplH1,
        JointC.sim] using c1a_stepSimCNone_send_eq Q m₀ none rc x
    rw [htr, MonadAttach.mem_support_bind] at hz; rcases hz with ⟨res, hres, hz⟩
    simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; rw [cxSend_base]
    exact c1a_stepSim_send_pqInvB hS hr0 Q m₀ none rc x.sim hpq res
      (by simpa [stepSim, stepSimNone, LibsignalSim.simImpl] using hres)
  · have hch : (p9 stepSimCNone) (.inl (.inl (.inl (.inr (Q, m₀, m₁, rc))))) x =
        (p9 stepSim) none (.inl (.inl (.inl (.inr (Q, m₀, m₁, rc))))) x.sim >>= fun res =>
          pure (res.1, (cxSend P Dh encPt encT idOf lam Q x.1 res.2.1 res.1, res.2.2, x.2.2)) := by
      simpa [stepSimCNone, simImplC, stepSim, stepSimNone, LibsignalSim.simImpl, fig8ImplH1,
        JointC.sim] using c1a_stepSimCNone_send_eq Q m₀ (some m₁) rc x
    rw [hch, MonadAttach.mem_support_bind] at hz; rcases hz with ⟨res, hres, hz⟩
    simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; rw [cxSend_base]
    exact c1a_stepSim_send_pqInvB hS hr0 Q m₀ (some m₁) rc x.sim hpq res
      (by simpa [stepSim, stepSimNone, LibsignalSim.simImpl] using hres)
  · exact (stepSimCNone_recv_preserve P Inv ℓ Dh encPt encT decT idOf lam qep q r hS Q w true x hpq z hz).2
  · exact (stepSimCNone_recv_preserve P Inv ℓ Dh encPt encT decT idOf lam qep q r hS Q w false x hpq z hz).2
  · exact (stepSimCNone_corr_preserve P Inv ℓ Dh encPt encT decT idOf lam qep q r Q x hpq z hz).2

private theorem c1a_evalDist_runSimCEager_none {α : Type} {r : ℕ}
    {p : (unifSpec + SMSpec PQ ℓ PQC).Domain → Prop} [DecidablePred p]
    (hp_inl : ∀ t, ¬ p (.inl t)) (hp_inr : ∀ t, p (.inr t))
    (oa : SMAdv PQ ℓ PQC α) (hq : oa.IsQueryBoundP p r) (hS : SpqrCLocal P.spqr q Inv)
    (x : JointC PQ Pt ℓ) (F : α → JointC PQ Pt ℓ → (Party → BV256) → ProbComp Bool)
    (hpq : ∀ Q, InvB Inv q r (x.1.base.pq Q)) :
    𝒟[withEagerCoins x.1.base.mir (fun ec =>
        (p9 runSimCEager) none oa x ec >>= fun res => F res.1 res.2.1 res.2.2)] =
      𝒟[(p9 c1a_runSimCNone) oa x >>= fun res => withEagerCoins res.2.1.base.mir (F res.1 res.2)] := by
  induction oa using OracleComp.inductionOn generalizing r x with
  | pure a => simp only [runSimCEager_pure, c1a_runSimCNone, simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind t cont ih =>
    rw [OracleComp.isQueryBoundP_query_bind_iff] at hq
    cases t with
    | inl u =>
      have hq' : ∀ y, (cont y).IsQueryBoundP p r := fun y => by simpa [hp_inl u] using hq.2 y
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq,
        runSimCEager_inl_bind, c1a_runSimCNone_inl_bind, bind_assoc]
      rw [evalDist_withEagerCoins_bind_swap x.1.base.mir
        (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _)]
      exact evalDist_bind_congr _ _ _ fun y => ih y (hq' y) x hpq
    | inr q_sm =>
      have hr0 : 0 < r := hq.1.resolve_left (not_not.mpr (hp_inr q_sm))
      have hq' : ∀ ans, (cont ans).IsQueryBoundP p (r - 1) := fun ans => by
        simpa [hp_inr q_sm] using hq.2 ans
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq,
        runSimCEager_inr_bind, c1a_runSimCNone_inr_bind, bind_assoc]
      rw [c1a_evalDist_stepSimCEager_none q_sm x
        (fun ans x' ec' => (p9 runSimCEager) none (cont ans) x' ec' >>= fun res =>
          F res.1 res.2.1 res.2.2) hpq (spqrCLocal_total hS hr0)]
      exact evalDist_bind_congr_support _ _ _ fun res hres =>
        ih res.1 (hq' res.1) res.2 (c1a_stepSimCNone_pqInvB hS hr0 q_sm x hpq res hres)

private theorem evalDist_init_runSimCNone_eq_eagerC (A : LibAdv PQ PQC ℓ)
    (hq : SM.MakesAtMostQueries A q) (hS : SpqrCLocal P.spqr q Inv)
    (G : Bool → Bool → JointC PQ Pt ℓ → ProbComp Bool) :
    let sm := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b =>
        ($ᵗ (BV256 × BV256) : ProbComp _) >>= fun k =>
        ($ᵗ BV256 : ProbComp _) >>= fun pqrKey =>
          (p9 c1a_runSimCNone) A
            (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
             SM.initState sm k b, false) >>= fun z => G b z.1 z.2] =
      𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b =>
        ($ᵗ BV256 : ProbComp _) >>= fun k_root =>
        ($ᵗ BV256 : ProbComp _) >>= fun x₀ =>
        ($ᵗ BV256 : ProbComp _) >>= fun eA₀ =>
        ($ᵗ BV256 : ProbComp _) >>= fun pqrKey =>
          (p9 runSimCEager) none A
            (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
             SM.initState sm (k_root, x₀) b, false)
            (fun Q => match Q with | .A => eA₀ | .B => 0) >>= fun z => G b z.1 z.2.1] := by
  intro sm
  refine evalDist_bind_congr ($ᵗ Bool) _ _ fun b => ?_
  rw [sample_prod_bind]
  refine evalDist_bind_congr ($ᵗ BV256) _ _ fun k_root =>
    evalDist_bind_congr ($ᵗ BV256) _ _ fun x₀ => ?_
  have h1 : ∀ pqrKey,
      𝒟[(p9 c1a_runSimCNone) A
          (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
           SM.initState sm (k_root, x₀) b, false) >>= fun z => G b z.1 z.2] =
      𝒟[($ᵗ BV256 : ProbComp _) >>= fun eA₀ =>
          (p9 runSimCEager) none A
            (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
             SM.initState sm (k_root, x₀) b, false)
            (fun Q => match Q with | .A => eA₀ | .B => 0) >>= fun z => G b z.1 z.2.1] := by
    intro pqrKey
    have h2 : 𝒟[(p9 c1a_runSimCNone) A
          (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
           SM.initState sm (k_root, x₀) b, false) >>= fun z => G b z.1 z.2] =
        𝒟[withEagerCoins (initSim (Pt := Pt) (ℓ := ℓ) (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)).mir
          (fun ec => (p9 runSimCEager) none A
            (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
             SM.initState sm (k_root, x₀) b, false) ec >>= fun z => G b z.1 z.2.1)] := by
      have heq := c1a_evalDist_runSimCEager_none (P := P) (Inv := Inv) (ℓ := ℓ) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (idOf := idOf) (lam := lam) (qep := qep)
        (q := q) (fun _ => by rintro ⟨⟩) (fun _ => rfl) A hq hS
        (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
         SM.initState sm (k_root, x₀) b, false) (fun a s _ => G b a s)
        (initSimC_pqInvB P Inv q hS pqrKey)
      rw [show (initSim (Pt := Pt) (ℓ := ℓ) (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)).mir =
        (initSimC (Pt := Pt) (ℓ := ℓ) (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)).base.mir from rfl, heq]
      exact evalDist_bind_congr _ _ _ fun r =>
        (evalDist_withEagerCoins_const r.2.1.base.mir (G b r.1 r.2)).symm
    rw [h2, evalDist_withEagerCoins_initSim Pt]; rfl
  rw [evalDist_bind_congr ($ᵗ BV256) _ _ h1]
  exact OracleComp.evalDist_bind_bind_swap ($ᵗ BV256) ($ᵗ BV256) _

/-- Equates the H1 game distribution with `libsignalToModularSchemeSim` to the eager C run. -/
theorem evalDist_game_simRunC_none_eq_eagerC (A : LibAdv PQ PQC ℓ)
    (hq : SM.MakesAtMostQueries A q) (hS : SpqrCLocal P.spqr q Inv) :
    let sm := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    𝒟[SM.game sm (2 + 1) (qep + 1) SM.Config.h1 ((p9 Refine.libsignalToModularSchemeSim) A)] =
      𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b =>
        ($ᵗ BV256 : ProbComp _) >>= fun k_root =>
        ($ᵗ BV256 : ProbComp _) >>= fun x₀ =>
        ($ᵗ BV256 : ProbComp _) >>= fun eA₀ =>
        ($ᵗ BV256 : ProbComp _) >>= fun pqrKey =>
          (p9 runSimCEager) none A
            (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
             SM.initState sm (k_root, x₀) b, false)
            (fun Q => match Q with | .A => eA₀ | .B => 0) >>= fun z =>
            pure (b == z.1 || z.2.1.2.1.win)] := by
  intro sm
  have hgame : SM.game sm (2 + 1) (qep + 1) SM.Config.h1 ((p9 Refine.libsignalToModularSchemeSim) A) =
      (($ᵗ Bool : ProbComp Bool) >>= fun b =>
        SM.run sm (2 + 1) (qep + 1) SM.Config.h1 b ((p9 Refine.libsignalToModularSchemeSim) A) >>=
        fun r => pure (b == r.1 || r.2.win)) := rfl
  rw [hgame, c1a_simRunC_none_eq_runSimCNone A (fun b a s => b == a || s.win)]
  exact evalDist_init_runSimCNone_eq_eagerC A hq hS (fun b a s => pure (b == a || s.2.1.win))

/-- Equates `simCNoneWinEvent` to slot `0` of `runWinAtC` from the initial joint state. -/
theorem evalDist_simCNoneWinEvent_eq_eagerC (A : LibAdv PQ PQC ℓ)
    (hq : SM.MakesAtMostQueries A q) (hS : SpqrCLocal P.spqr q Inv) :
    let sm := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    𝒟[(p9 simCNoneWinEvent) A] =
      𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b =>
        ($ᵗ BV256 : ProbComp _) >>= fun k_root =>
        ($ᵗ BV256 : ProbComp _) >>= fun x₀ =>
        ($ᵗ BV256 : ProbComp _) >>= fun eA₀ =>
        ($ᵗ BV256 : ProbComp _) >>= fun pqrKey =>
          (p9 runWinAtC) A
            (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
             SM.initState sm (k_root, x₀) b, false)
            (fun Q => match Q with | .A => eA₀ | .B => 0) (fun _ => false) 0] := by
  intro sm
  have hwin : (p9 simCNoneWinEvent) A =
      (($ᵗ Bool : ProbComp Bool) >>= fun b =>
        SM.run sm (2 + 1) (qep + 1) SM.Config.h1 b ((p9 Refine.libsignalToModularSchemeSim) A) >>=
        fun r => pure r.2.win) := rfl
  rw [hwin, c1a_simRunC_none_eq_runSimCNone A (fun _ _ s => s.win)]
  exact evalDist_init_runSimCNone_eq_eagerC A hq hS (fun _ _ s => pure s.2.1.win)

/-- Equates `hiddenSaltGame` to `runHidC` from the initial joint state. -/
theorem evalDist_hiddenSaltGame_eq_eagerC (A : LibAdv PQ PQC ℓ)
    (hq : SM.MakesAtMostQueries A q) (hS : SpqrCLocal P.spqr q Inv) :
    let sm := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    𝒟[(p9 hiddenSaltGame) A] =
      𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b =>
        ($ᵗ BV256 : ProbComp _) >>= fun k_root =>
        ($ᵗ BV256 : ProbComp _) >>= fun x₀ =>
        ($ᵗ BV256 : ProbComp _) >>= fun eA₀ =>
        ($ᵗ BV256 : ProbComp _) >>= fun pqrKey =>
          (p9 runHidC) A
            (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
             SM.initState sm (k_root, x₀) b, false)
            (fun Q => match Q with | .A => eA₀ | .B => 0)] := by
  intro sm
  rw [c1a_hiddenSaltGame_eq_runSimCNone]
  exact evalDist_init_runSimCNone_eq_eagerC A hq hS (fun _ _ s => pure s.2.2)

private theorem c1c_evalDist_runSimCEager_stopped {α : Type} {k : Option ℕ}
    (oa : SMAdv PQ ℓ PQC α) (x : JointC PQ Pt ℓ) (ec : Party → BV256)
    (hstop : x.1.base.stopped = true) :
    𝒟[(p9 runSimCEager) k oa x ec >>= fun r => pure (r.2.1.1.base.stopped && r.2.1.2.1.win)] =
      𝒟[(pure x.2.1.win : ProbComp Bool)] := by
  have hstep : ∀ q_sm ec', (p9 stepSimCEager) k q_sm x ec' =
      (updateAllEagerCoins x.1.base.mir x.1.base.mir (fun _ => false) ec' >>= fun ec'' =>
        pure (smRangeNone q_sm, (x, ec''))) := fun q_sm ec' => by
    rcases q_sm with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q) <;>
      simp [stepSimCEager, stepSimCEagerTransmit, stepSimCEagerChall, stepSimCEagerDeliver,
        stepSimCEagerInject, stepSimCEagerCorr, stepSimEagerTransmit, stepSimEagerChall,
        simRecvUsesCoin, JointC.sim, hstop,
        stepSim_of_stopped P ℓ Dh encPt encT decT idOf lam qep k _ (x.1.base, x.2.1) hstop,
        evictStopsC_of_stopped P encT decT k _ _ _ x hstop,
        stepSimC_of_stopped P ℓ Dh encPt encT decT idOf lam qep k _ x hstop,
        smRangeNone, cxSend, bind_assoc]
  induction oa using OracleComp.inductionOn generalizing ec with
  | pure a => simp [runSimCEager_pure, hstop]
  | query_bind t cont ih =>
    cases t with
    | inl u =>
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq,
        runSimCEager_inl_bind, bind_assoc]
      exact (evalDist_bind_congr _ _ (fun _ => (pure x.2.1.win : ProbComp Bool))
        fun v => ih v ec).trans (OracleComp.evalDist_bind_const _ _)
    | inr q_sm =>
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq,
        runSimCEager_inr_bind, hstep q_sm ec, bind_assoc, pure_bind]
      exact (evalDist_bind_congr _ _ (fun _ => (pure x.2.1.win : ProbComp Bool))
        fun ec' => ih (smRangeNone q_sm) ec').trans (OracleComp.evalDist_bind_const _ _)

private theorem c1c_runSimCEager_some_stopped_and_win_prob_le {α : Type} {j r : ℕ}
    (hS : SpqrCLocal P.spqr q Inv)
    {p : (unifSpec + SMSpec PQ ℓ PQC).Domain → Prop} [DecidablePred p]
    (hp_inl : ∀ t, ¬ p (.inl t)) (hp_inr : ∀ t, p (.inr t))
    (oa : SMAdv PQ ℓ PQC α) (hq : oa.IsQueryBoundP p r)
    (x : JointC PQ Pt ℓ) (hpq : ∀ Q, InvB Inv q r (x.1.base.pq Q))
    (hstop : x.1.base.stopped = false) :
    𝒟[withEagerCoins x.1.base.mir (fun ec =>
        (p9 runSimCEager) (some j) oa x ec >>=
          fun z => pure (z.2.1.1.base.stopped && z.2.1.2.1.win))] {true} ≤
      spurUnitPt P.C.F encPt Dh := by
  have hstop_const : ∀ (oa' : SMAdv PQ ℓ PQC α) (x' : JointC PQ Pt ℓ),
      x'.1.base.stopped = true →
      𝒟[withEagerCoins x'.1.base.mir (fun ec' =>
          (p9 runSimCEager) (some j) oa' x' ec' >>=
            fun z => pure (z.2.1.1.base.stopped && z.2.1.2.1.win))] =
        𝒟[(pure x'.2.1.win : ProbComp Bool)] := fun oa' x' hx' => by
    have h1 : 𝒟[withEagerCoins x'.1.base.mir (fun ec' =>
        (p9 runSimCEager) (some j) oa' x' ec' >>=
          fun z => pure (z.2.1.1.base.stopped && z.2.1.2.1.win))] =
        𝒟[withEagerCoins x'.1.base.mir (fun _ => (pure x'.2.1.win : ProbComp Bool))] := by
      unfold withEagerCoins
      exact evalDist_bind_congr _ _ _ fun cA => evalDist_bind_congr _ _ _ fun cB =>
        c1c_evalDist_runSimCEager_stopped oa' x' _ hx'
    rw [h1, evalDist_withEagerCoins_const]
  induction oa using OracleComp.inductionOn generalizing r x with
  | pure a =>
    simp only [runSimCEager_pure, pure_bind, hstop, Bool.false_and]
    rw [evalDist_withEagerCoins_const]; simp
  | query_bind t cont ih =>
    rw [OracleComp.isQueryBoundP_query_bind_iff] at hq
    cases t with
    | inl u =>
      have hq' : ∀ v, (cont v).IsQueryBoundP p r := fun v => by simpa [hp_inl u] using hq.2 v
      have hswap :
          𝒟[withEagerCoins x.1.base.mir (fun ec =>
            (p9 runSimCEager) (some j)
              (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ PQC) (.inl u)) >>= cont)
              x ec >>= fun z => pure (z.2.1.1.base.stopped && z.2.1.2.1.win))] =
          𝒟[(liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun v =>
            withEagerCoins x.1.base.mir (fun ec =>
              (p9 runSimCEager) (some j) (cont v) x ec >>=
              fun z => pure (z.2.1.1.base.stopped && z.2.1.2.1.win))] := by
        simp only [runSimCEager_inl_bind, bind_assoc]
        exact evalDist_withEagerCoins_bind_swap x.1.base.mir
          (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) _
      rw [hswap]
      exact evalDist_bind_true_le_of_support _ _ _ fun v _ => ih v (hq' v) x hpq hstop
    | inr q_sm =>
      have hr0 : 0 < r := hq.1.resolve_left (not_not.mpr (hp_inr q_sm))
      have hq' : ∀ ans, (cont ans).IsQueryBoundP p (r - 1) := fun ans => by
        simpa [hp_inr q_sm] using hq.2 ans
      have hW0 : Corr.SpqrSendTotalOn P.spqr (InvB Inv q r) := spqrCLocal_total hS hr0
      have hused_spur : ∀ (Q : Party) (w : Bytes) (isDelSpur : Bool)
          (hinw : inReceiveOnlyEpoch x.1.base.mir Q = true)
          (stepF : BV256 → Option (SM.RecvResult (Plain ℓ)) × JointC PQ Pt ℓ)
          (cont' : Option (SM.RecvResult (Plain ℓ)) → SMAdv PQ ℓ PQC α),
          (∀ c_cka, (stepF c_cka).2.1.base.stopped = true ∧
            (stepF c_cka).2.2.1.win = spurPtStep P Dh encPt decT Q w isDelSpur c_cka x.sim) →
          𝒟[withEagerCoins x.1.base.mir (fun ec =>
              updateAllEagerCoins x.1.base.mir (stepF (ec Q)).2.1.base.mir (· == Q) ec >>=
                fun ec' => (p9 runSimCEager) (some j) (cont' (stepF (ec Q)).1)
                  (stepF (ec Q)).2 ec' >>=
                fun z => pure (z.2.1.1.base.stopped && z.2.1.2.1.win))] {true} ≤
            spurUnitPt P.C.F encPt Dh := fun Q w isDelSpur hinw stepF cont' hspec => by
        have h0 := evalDist_withEagerCoins_step_used Q x.1.base.mir hinw (pure ())
          (fun _ c_cka => stepF c_cka) (fun r => r.2.1.base.mir)
          (fun r ec' => (p9 runSimCEager) (some j) (cont' r.1) r.2 ec' >>=
            fun z => pure (z.2.1.1.base.stopped && z.2.1.2.1.win))
        simp only [pure_bind] at h0; rw [h0]
        have hcongr : 𝒟[($ᵗ BV256 : ProbComp BV256) >>= fun c_cka =>
            withEagerCoins (stepF c_cka).2.1.base.mir (fun ec' =>
              (p9 runSimCEager) (some j) (cont' (stepF c_cka).1) (stepF c_cka).2 ec' >>=
                fun z => pure (z.2.1.1.base.stopped && z.2.1.2.1.win))] =
          𝒟[($ᵗ BV256 : ProbComp BV256) >>= fun c_cka =>
            pure (spurPtStep P Dh encPt decT Q w isDelSpur c_cka x.sim)] :=
          evalDist_bind_congr _ _ _ fun c_cka => by
            rw [hstop_const _ _ (hspec c_cka).1, (hspec c_cka).2]
        rw [hcongr]; exact spurPtStep_prob_le P Dh encPt decT Q w isDelSpur x.sim
      have hrecv : ∀ (Q : Party) (w : Bytes) (isDel : Bool)
          (stepC : ProbComp (Option (SM.RecvResult (Plain ℓ)) × JointC PQ Pt ℓ))
          (hstepC_stops : simRecvUsesCoin P encT decT (some j) Q w isDel x.sim = false →
            (p9 simRecvStops) (some j) Q w isDel x.sim = true →
            stepC = pure (
              let r₀ := (p9 simRecvStep) (some j) Q w isDel 0 x.sim
              (r₀.1, x.withSim r₀.2)))
          (hstepC_nostops : (p9 simRecvStops) (some j) Q w isDel x.sim = false →
            ∀ z ∈ support stepC,
              z.2.1.base.stopped = x.1.base.stopped ∧ ∀ R, InvB Inv q (r - 1) (z.2.1.base.pq R))
          (cont' : Option (SM.RecvResult (Plain ℓ)) → SMAdv PQ ℓ PQC α)
          (hq_recv : ∀ u, (cont' u).IsQueryBoundP p (r - 1))
          (ih' : ∀ u {r' : ℕ}, (cont' u).IsQueryBoundP p r' → ∀ (x' : JointC PQ Pt ℓ),
            (∀ Q, InvB Inv q r' (x'.1.base.pq Q)) → x'.1.base.stopped = false →
            𝒟[withEagerCoins x'.1.base.mir (fun ec =>
                (p9 runSimCEager) (some j) (cont' u) x' ec >>=
                  fun z => pure (z.2.1.1.base.stopped && z.2.1.2.1.win))] {true} ≤
              spurUnitPt P.C.F encPt Dh),
          𝒟[withEagerCoins x.1.base.mir (fun ec =>
              ((if simRecvUsesCoin P encT decT (some j) Q w isDel x.sim &&
                  !recvPanicsW P Q w x.1.base then
                let res := (p9 simRecvStep) (some j) Q w isDel (ec Q) x.sim
                updateAllEagerCoins x.1.base.mir res.2.1.mir (· == Q) ec >>= fun ec' =>
                pure (res.1, (x.withSim res.2, ec'))
              else if evictStopsC P encT decT (some j) Q w isDel x then
                let res := evictStopStepC P Dh encPt decT Q w (ec Q) x
                updateAllEagerCoins x.1.base.mir res.2.1.base.mir (· == Q) ec >>= fun ec' =>
                pure (res.1, (res.2, ec'))
              else
                stepC >>= fun res =>
                updateAllEagerCoins x.1.base.mir res.2.1.base.mir (fun _ => false) ec >>=
                  fun ec' => pure (res.1, (res.2, ec'))) >>= fun res =>
                (p9 runSimCEager) (some j) (cont' res.1) res.2.1 res.2.2) >>=
                  fun z => pure (z.2.1.1.base.stopped && z.2.1.2.1.win))] {true} ≤
            spurUnitPt P.C.F encPt Dh := by
        intro Q w isDel stepC hstepC_stops hstepC_nostops cont' hq_recv ih'
        by_cases huse' : (simRecvUsesCoin P encT decT (some j) Q w isDel x.sim &&
            !recvPanicsW P Q w x.1.base) = true
        · have huse := ((Bool.and_eq_true _ _).mp huse').1
          simp only [huse', ↓reduceIte, bind_assoc, pure_bind]
          exact hused_spur Q w isDel (inWin_of_simRecvUsesCoin P encT decT (some j) Q w isDel x.sim huse)
            (fun c => let res := (p9 simRecvStep) (some j) Q w isDel c x.sim; (res.1, x.withSim res.2))
            cont' fun c_cka => by
              have hsw := simRecvStep_stopped_iff_and_win P ℓ Dh encPt encT decT idOf lam qep
                (some j) Q w isDel c_cka x.sim hstop
              exact ⟨hsw.1 huse, by simp [JointC.withSim, hsw.2 (hsw.1 huse), huse]⟩
        · have huse_f' := Bool.eq_false_iff.mpr huse'
          by_cases hev : evictStopsC P encT decT (some j) Q w isDel x = true
          · simp only [huse_f', hev, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
            exact hused_spur Q w false (inWin_of_evictStopsC P encT decT (some j) Q w isDel x hev)
              (fun c => evictStopStepC P Dh encPt decT Q w c x) cont'
              fun _ => ⟨rfl, by simp [evictStopStepC]⟩
          have hev_f := Bool.eq_false_iff.mpr hev
          simp only [huse_f', hev_f, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
          rw [evalDist_withEagerCoins_step_unused x.1.base.mir stepC (fun res => res.2.1.base.mir)
            (fun res ec' => (p9 runSimCEager) (some j) (cont' res.1) res.2 ec' >>=
              fun z => pure (z.2.1.1.base.stopped && z.2.1.2.1.win))]
          by_cases hstops : (p9 simRecvStops) (some j) Q w isDel x.sim = true
          · have hnpW := recvPanicsW_eq_false_of_simRecvStops P ℓ Dh encPt encT decT idOf lam qep
              (some j) Q w isDel x.sim hstops
            have huse_f : simRecvUsesCoin P encT decT (some j) Q w isDel x.sim = false := by
              dsimp only [JointC.sim] at hnpW; rw [hnpW] at huse_f'; simpa using huse_f'
            rw [hstepC_stops huse_f hstops, pure_bind]
            set r₀ := (p9 simRecvStep) (some j) Q w isDel 0 x.sim
            have hst' : r₀.2.1.stopped = true := by
              rwa [simRecvStops_eq_of_not_recvPanicsW P ℓ Dh encPt encT decT idOf lam qep
                (some j) Q w isDel x.sim hnpW hstop] at hstops
            have hsw := simRecvStep_stopped_iff_and_win P ℓ Dh encPt encT decT idOf lam qep
              (some j) Q w isDel 0 x.sim hstop
            have hwin0 : r₀.2.2.win = false := by rw [hsw.2 hst', huse_f]; simp
            rw [hstop_const _ _ hst']; simp [JointC.withSim, hwin0]
          · refine evalDist_bind_true_le_of_support _ _ _ fun res hres => ?_
            obtain ⟨hstop', hpq'⟩ := hstepC_nostops (Bool.eq_false_iff.mpr hstops) res hres
            exact ih' res.1 (hq_recv res.1) res.2 hpq' (hstop'.trans hstop)
      have hsend : ∀ (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r_opt : Option PQC)
          (cont' : Option Bytes → SMAdv PQ ℓ PQC α)
          (hq_send : ∀ u, (cont' u).IsQueryBoundP p (r - 1))
          (ih' : ∀ u {r' : ℕ}, (cont' u).IsQueryBoundP p r' → ∀ (x' : JointC PQ Pt ℓ),
            (∀ Q, InvB Inv q r' (x'.1.base.pq Q)) → x'.1.base.stopped = false →
            𝒟[withEagerCoins x'.1.base.mir (fun ec =>
                (p9 runSimCEager) (some j) (cont' u) x' ec >>=
                  fun z => pure (z.2.1.1.base.stopped && z.2.1.2.1.win))] {true} ≤
              spurUnitPt P.C.F encPt Dh)
          (res : Option Bytes × (SimState PQ Pt ℓ × Fig8GS Pt ℓ)),
          res ∈ support (
            let sm := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
            let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (Fig8GS Pt ℓ) ProbComp) +
              SM.oracleImpl sm 3 (qep + 1) SM.Config.h1
            (simulateQ impl ((LibsignalSim.guard (LibsignalSim.simSend (P := P) (qep := qep)
              Q m₀ chal r_opt)).run x.sim.1)).run x.sim.2 >>=
              (fun y => pure (y.1.1, (y.1.2, y.2)))) →
          𝒟[withEagerCoins res.2.1.mir (fun ec' =>
              (p9 runSimCEager) (some j) (cont' res.1)
                (cxSend P Dh encPt encT idOf lam Q x.1 res.2.1 res.1, res.2.2, x.2.2) ec' >>=
                fun z => pure (z.2.1.1.base.stopped && z.2.1.2.1.win))] {true} ≤
            spurUnitPt P.C.F encPt Dh := by
        intro Q m₀ chal r_opt cont' hq_send ih' res hres
        have hstop' : (cxSend P Dh encPt encT idOf lam Q x.1 res.2.1 res.1).base.stopped = false := by
          rw [cxSend_base]
          exact (stepSim_send_stopped P ℓ Dh encPt encT idOf lam qep Q m₀ chal r_opt x.sim res hres).trans hstop
        have hpq' : ∀ R, InvB Inv q (r - 1)
            ((cxSend P Dh encPt encT idOf lam Q x.1 res.2.1 res.1).base.pq R) := by
          rw [cxSend_base]
          exact c1a_stepSim_send_pqInvB hS hr0 Q m₀ chal r_opt x.sim hpq res hres
        have hmir' : res.2.1.mir =
            (cxSend P Dh encPt encT idOf lam Q x.1 res.2.1 res.1).base.mir := by rw [cxSend_base]
        rw [hmir']
        exact ih' res.1 (hq_send res.1)
          (cxSend P Dh encPt encT idOf lam Q x.1 res.2.1 res.1, res.2.2, x.2.2) hpq' hstop'
      rcases q_sm with ((((⟨Q, m₀, r_opt⟩ | ⟨Q, m₀, m₁, r_opt⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
      · simp only [runSimCEager_inr_bind, stepSimCEager, stepSimCEagerTransmit, bind_assoc,
          pure_bind]
        change 𝒟[withEagerCoins x.sim.1.mir (fun ec =>
            (p9 stepSimEagerTransmit) (some j) Q m₀ r_opt x.sim ec >>= fun res =>
            (p9 runSimCEager) (some j) (cont res.1)
              (cxSend P Dh encPt encT idOf lam Q x.1 res.2.1.1 res.1, res.2.1.2, x.2.2) res.2.2 >>=
              fun z => pure (z.2.1.1.base.stopped && z.2.1.2.1.win))] {true} ≤ _
        rw [evalDist_stepSimEagerTransmitW (st := x.sim)
          (fun ans st' ec' => (p9 runSimCEager) (some j) (cont ans)
            (cxSend P Dh encPt encT idOf lam Q x.1 st'.1 ans, st'.2, x.2.2) ec' >>=
            fun z => pure (z.2.1.1.base.stopped && z.2.1.2.1.win)) hpq hW0]
        exact evalDist_bind_true_le_of_support _ _ _ fun res hres =>
          hsend Q m₀ none r_opt cont hq' ih res
            (by simpa [stepSim, stepSimNone, LibsignalSim.simImpl] using hres)
      · simp only [runSimCEager_inr_bind, stepSimCEager, stepSimCEagerChall, bind_assoc, pure_bind]
        change 𝒟[withEagerCoins x.sim.1.mir (fun ec =>
            (p9 stepSimEagerChall) (some j) Q m₀ m₁ r_opt x.sim ec >>= fun res =>
            (p9 runSimCEager) (some j) (cont res.1)
              (cxSend P Dh encPt encT idOf lam Q x.1 res.2.1.1 res.1, res.2.1.2, x.2.2) res.2.2 >>=
              fun z => pure (z.2.1.1.base.stopped && z.2.1.2.1.win))] {true} ≤ _
        rw [evalDist_stepSimEagerChallW (st := x.sim)
          (fun ans st' ec' => (p9 runSimCEager) (some j) (cont ans)
            (cxSend P Dh encPt encT idOf lam Q x.1 st'.1 ans, st'.2, x.2.2) ec' >>=
            fun z => pure (z.2.1.1.base.stopped && z.2.1.2.1.win)) hpq hW0]
        exact evalDist_bind_true_le_of_support _ _ _ fun res hres =>
          hsend Q m₀ (some m₁) r_opt cont hq' ih res
            (by simpa [stepSim, stepSimNone, LibsignalSim.simImpl] using hres)
      · simp only [runSimCEager_inr_bind, stepSimCEager, stepSimCEagerDeliver]
        exact hrecv Q w true ((p9 stepSimC) (some j) (.inl (.inl (.inr (Q, w)))) x)
          (fun huse_f hstops => by simp [stepSimC, hstops, stepSim_deliver_eq, huse_f])
          (fun hstops_f z hz => by
            simp only [stepSimC, hstops_f, Bool.false_eq_true, ↓reduceIte] at hz
            exact stepSimCNone_recv_preserve P Inv ℓ Dh encPt encT decT idOf lam qep q r hS Q w
              true x hpq z hz) cont hq' ih
      · simp only [runSimCEager_inr_bind, stepSimCEager, stepSimCEagerInject]
        exact hrecv Q w false ((p9 stepSimC) (some j) (.inl (.inr (Q, w))) x)
          (fun huse_f hstops => by simp [stepSimC, hstops, stepSim_inject_eq, huse_f])
          (fun hstops_f z hz => by
            simp only [stepSimC, hstops_f, Bool.false_eq_true, ↓reduceIte] at hz
            exact stepSimCNone_recv_preserve P Inv ℓ Dh encPt encT decT idOf lam qep q r hS Q w
              false x hpq z hz) cont hq' ih
      · simp only [runSimCEager_inr_bind, stepSimCEager, stepSimCEagerCorr, bind_assoc, pure_bind]
        rw [evalDist_withEagerCoins_step_unused x.1.base.mir
          ((p9 stepSimC) (some j) (.inr Q) x) (fun res => res.2.1.base.mir)
          (fun res ec' => (p9 runSimCEager) (some j) (cont res.1) res.2 ec' >>=
            fun z => pure (z.2.1.1.base.stopped && z.2.1.2.1.win))]
        refine evalDist_bind_true_le_of_support _ _ _ fun res hres => ?_
        obtain ⟨hstop', hpq'⟩ := stepSimCNone_corr_preserve P Inv ℓ Dh encPt encT decT idOf lam
          qep q r Q x hpq res hres
        exact ih res.1 (hq' res.1) res.2 hpq' (hstop'.trans hstop)

/-- Bounds slot `j + 1` of `runWinAtC` from the initial joint state by `spurUnitPt`. -/
theorem evalDist_runWinAtC_succ_init_leC (j : ℕ) (A : LibAdv PQ PQC ℓ)
    (hq : SM.MakesAtMostQueries A q) (hS : SpqrCLocal P.spqr q Inv) :
    let sm := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b =>
      ($ᵗ BV256 : ProbComp _) >>= fun k_root =>
      ($ᵗ BV256 : ProbComp _) >>= fun x₀ =>
      ($ᵗ BV256 : ProbComp _) >>= fun eA₀ =>
      ($ᵗ BV256 : ProbComp _) >>= fun pqrKey =>
        (p9 runWinAtC) A
          (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
           SM.initState sm (k_root, x₀) b, false)
          (fun Q => match Q with | .A => eA₀ | .B => 0) (fun _ => false) (j + 1)] {true} ≤
      spurUnitPt P.C.F encPt Dh := by
  intro sm
  refine evalDist_bind_true_le_of_support _ _ _ fun b _ =>
    evalDist_bind_true_le_of_support _ _ _ fun k_root _ =>
    evalDist_bind_true_le_of_support _ _ _ fun x₀ _ => ?_
  rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BV256) ($ᵗ BV256)]
  refine evalDist_bind_true_le_of_support _ _ _ fun pqrKey _ => ?_
  let x_init : JointC PQ Pt ℓ :=
    (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
     SM.initState sm (k_root, x₀) b, false)
  change 𝒟[withEagerCoins x_init.1.base.mir (fun ec =>
      (p9 runSimCEager) (some j) A x_init ec >>=
        fun z => pure (z.2.1.1.base.stopped && z.2.1.2.1.win))] {true} ≤ _
  exact c1c_runSimCEager_some_stopped_and_win_prob_le hS (fun _ => by rintro ⟨⟩) (fun _ => rfl)
    A hq x_init (initSimC_pqInvB P Inv q hS pqrKey) rfl

end ClusterEager

/-! ## Initial invariant `simInvCX_init` -/

/-- Establishes `SimInvCX` on the initial joint state. -/
theorem simInvCX_init (P : Params PQ PQC) (Inv : ℕ → PQ → Prop) (ℓ : ℕ) (Dh : DHFun BV256 Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (qep q : ℕ) (hX : X25519RealizesDh P.C Dh encPt encT)
    (b : Bool) (k_root x₀ eA₀ pqrKey : BV256)
    (hcoll0 : Dh.dh eA₀ Dh.base ≠ Dh.dh x₀ Dh.base) (hS : SpqrCLocal P.spqr q Inv) :
    let sm_R := libsignalSessionScheme P ℓ encPt lam
    let sm_fig8 := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    let s_R := SM.initState sm_R.sendPart (k_root, x₀, eA₀, pqrKey) b
    let sC : SimCSt PQ Pt ℓ := initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)
    let s_fig8 := SM.initState sm_fig8 (k_root, x₀) b
    let ec : Party → BV256 := fun Q => match Q with | .A => eA₀ | .B => 0
    let epExp : ℕ → BV256 := fun t => if t = 0 then x₀ else if t = 1 then eA₀ else 0
    SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q q x₀ s_R sC s_fig8 ec (fun _ => false) epExp := by
  intro sm_R sm_fig8 s_R sC s_fig8 ec epExp
  have hT : Corr.SpqrInvClosed P.spqr (fun _ => True) :=
    ⟨fun _ _ => trivial, fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩
  have h := simInvW_init P (fun _ => True) ℓ Dh encPt encT idOf lam qep q hX b k_root x₀ eA₀
    pqrKey hcoll0 hT
  refine ⟨h.toC.mono fun Q => initSimC_pqInvB P Inv q hS pqrKey Q,
    fun _ hwc => absurd hwc (by simp [sC, initSimC, initSim]), ?_,
    fun _ hwc => absurd hwc (by simp [sC, initSimC, initSim]), ?_⟩
  · refine ⟨fun _ _ hst => by simp [sC, initSimC, Kept.unknown] at hst,
      fun _ _ _ _ hrs => by simp [sC, initSimC, Kept.unknown] at hrs, fun Q t => ?_⟩
    cases Q <;> by_cases ht : t = 0 <;>
      simp [s_fig8, sm_fig8, SM.initState, lFig8, scheme, initParty, ht, Party.sendsIn]
  · intro _
    refine ⟨fun _ => (rootKdf P.C.F k_root (encPt lam)).2,
      fun _ => (rootKdf P.C.F k_root (encPt lam)).1, ?_⟩
    refine ⟨fun _ hwc => absurd hwc (by simp [sC, initSimC, initSim]),
      fun _ hwc => absurd hwc (by simp [sC, initSimC, initSim]),
      fun _ he => absurd he (by simp [sC, initSimC]), fun R t v hv => ?_, fun R v hv hR => ?_,
      fun R hR => ?_, fun R hR hsR => ?_, fun R => ?_, fun R hsR => ?_,
      fun _ he => absurd he (by simp [sC, initSimC]),
      fun R => ?_, fun R hsR => ?_, fun _ he => ?_,
      fun _ hsnap => absurd hsnap (by simp [sC, initSimC])⟩
    · cases R <;> by_cases ht : t = 0 <;>
        simp [s_fig8, sm_fig8, SM.initState, lFig8, scheme, initParty, ht, Ratchet.rootPRNG, lFS,
          FSAEAD.fromAEADPRG] at hv
      subst hv; simp [RecvAgrees, lChainAt]
    · cases R <;>
        simp [s_fig8, sm_fig8, SM.initState, lFig8, scheme, initParty, Ratchet.rootPRNG, lFS,
          FSAEAD.fromAEADPRG] at hv
      subst hv; simp [SendAgrees, lChainAt]
    all_goals ((try cases R) <;> simp [s_fig8, sm_fig8, SM.initState, lFig8, scheme, initParty,
      Party.other, Party.sendsIn, Ratchet.rootPRNG, epExp, dhScheme] at *)

end CryptoGames.LibsignalSM.Proofs.Refinement
