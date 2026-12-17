/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Defs
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.RecvCoins
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepDeliver
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepDeliverInject
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Coupling
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Deliver.Base
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Inject.Amb
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Inject.Base
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Inject.HelpersC
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Recv

/-!
# Evicted honest wires, salt mismatches (`DEV-LS36`), and unhalted `StepEnvC` bridge

Provides:
- Monotonicity of `stopped`/`amb` across `stepSimCEager ... none` (`n1_stepSimCEager_none_stopped_and_amb_le`)
  and the unhalted `CloseByStateC` ↔ `CloseByStateCK` bridge (`closeByStateC_of_closeByStateCK`,
  `closeByPostK_unhalted_of_closeByStateC`).
- Unified `deliver`/`inject` handlers for honest wires from evicted epochs: salt-match rejection
  (`evicted_saltMatch_receive_none`) and all evicted salt-mismatch branches (`closeByStateCK_evictedMismatch`).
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

local notation "BV256" => BitVec 256
local notation "Bytes" => List (BitVec 8)
local notation:max "fUpd" => Function.update

section EvictedBase

variable {Pt PQ PQC : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt] [Inhabited PQ]
  [SampleableType PQC] {α : Type}
variable (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)

local notation "GGS" => SM.GameState (GhostState PQ) (Plain ℓ) Bytes
local notation "F8GS" => SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)
local notation "SStC" => LibsignalToModularSchemeSimState PQ Pt ℓ
local notation "lF8" => lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
local notation "sms" => libsignalSessionScheme P ℓ encPt lam
local notation "adm" => ratchetKeyAdmissible P.codec decT encT
local macro "p9" f:ident : term => `($f P ℓ Dh encPt encT decT idOf lam qep)

private theorem n1_simSendStep_stopped_and_amb (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ))
    (bad : Bool) (s₁ : SM.GameState Unit (Plain ℓ) Bytes) (rq : PQC) (c_cka : BV256)
    (st : SimState PQ Pt ℓ × F8GS) :
    (simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal bad s₁ rq c_cka st).2.1.stopped = st.1.stopped ∧
    (simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal bad s₁ rq c_cka st).2.1.amb = st.1.amb := by
  unfold simSendStep; dsimp only
  cases LibsignalSim.mkPub (P := P) st.1 Q rq
      (if s₁.epoch Q ≠ st.1.mir.epoch Q then BitVec.ofNat 32 (st.1.mir.idx Q - 1) else st.1.pn Q) with
  | none => exact ⟨rfl, rfl⟩
  | some pp => rcases pp with ⟨pq', pub⟩; dsimp only; split <;> exact ⟨rfl, rfl⟩

private theorem n1_stepSim_send_stopped_and_amb (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ))
    (r : Option PQC) (st : SimState PQ Pt ℓ × F8GS) (z : Option Bytes × (SimState PQ Pt ℓ × F8GS))
    (hz : z ∈ support (
      let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT F8GS ProbComp) +
        SM.oracleImpl lF8 3 (qep + 1) SM.Config.h1
      (simulateQ impl ((LibsignalSim.guard (LibsignalSim.simSend (P := P) (qep := qep) Q m₀ chal r)).run st.1)).run st.2 >>=
        (fun x => pure (x.1.1, (x.1.2, x.2))))) :
    z.2.1.stopped = st.1.stopped ∧ z.2.1.amb = st.1.amb := by
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT F8GS ProbComp) +
    SM.oracleImpl lF8 3 (qep + 1) SM.Config.h1
  change z ∈ support ((simulateQ impl ((LibsignalSim.guard (LibsignalSim.simSend (P := P) (qep := qep) Q m₀ chal r)).run st.1)).run st.2 >>=
    (fun x => pure (x.1.1, (x.1.2, x.2)))) at hz
  unfold LibsignalSim.guard LibsignalSim.simSend at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  by_cases hstop : st.1.stopped
  · simp [hstop] at hz; subst hz; exact ⟨rfl, rfl⟩
  simp only [hstop, Bool.false_eq_true, ite_false, StateT.run_bind, StateT.run_get, pure_bind] at hz
  by_cases hmir : st.1.mir.win || !(SM.noBobSendInEpoch0 st.1.mir Q)
  · simp [hmir] at hz; subst hz; exact ⟨rfl, rfl⟩
  simp only [hmir, Bool.false_eq_true, ite_false] at hz
  cases hep : st.1.mir.epMgmt 3 qep Q r.isSome with
  | none => simp [hep] at hz; subst hz; exact ⟨rfl, rfl⟩
  | some s₁ =>
    simp only [hep] at hz
    by_cases hch : chal.isSome && !(s₁.safeCh 3 Q)
    · simp [hch] at hz; subst hz; exact ⟨rfl, rfl⟩
    simp only [hch, Bool.false_eq_true, ite_false] at hz
    cases r <;> {
      simp only [pure_bind, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc] at hz
      rw [simulateQ_coin_run] at hz
      simp only [bind_assoc] at hz
      rw [MonadAttach.mem_support_bind] at hz
      rcases hz with ⟨_, _, hzb⟩
      split at hzb
      · simp at hzb; subst hzb; exact ⟨rfl, rfl⟩
      · rename_i pq' pub hmk
        cases chal <;> {
          simp only [LibsignalSim.liftQ, StateT.run_bind, StateT.run_lift, map_eq_bind_pure_comp,
            Function.comp_apply, bind_assoc, pure_bind] at hzb
          first | rw [simulateQ_transmitQuery_run] at hzb | rw [simulateQ_challQuery_run] at hzb
          by_cases hw : st.2.win
          · simp [hw] at hzb; subst hzb; exact ⟨rfl, rfl⟩
          simp only [hw, Bool.false_eq_true, ite_false, bind_assoc] at hzb
          rw [MonadAttach.mem_support_bind] at hzb
          rcases hzb with ⟨cb, _, hzb⟩
          split at hzb <;> simp [LibsignalSim.putS, StateT.run_bind, StateT.run_set] at hzb <;> subst hzb <;> simp [hstop] } }

private theorem n1_onAcceptPure_stopped_and_amb (Q : Party) (w : Bytes) (isDel : Bool) (t i : ℕ)
    (m : Plain ℓ) (ci? : Option ℕ) (T : PublicKey) (pq' : PQ) (s : SimState PQ Pt ℓ) :
    (onAcceptPure qep Q w isDel t i m ci? T pq' s).2.stopped = s.stopped ∧
    (onAcceptPure qep Q w isDel t i m ci? T pq' s).2.amb = s.amb := by
  unfold onAcceptPure; dsimp only; repeat' (first | exact ⟨rfl, rfl⟩ | split)

private theorem n1_onAnswerPure_stopped_and_amb (Q : Party) (w : Bytes) (isDel : Bool)
    (ci? : Option ℕ) (T : PublicKey) (pq' : PQ)
    (res : Option (SM.RecvResult (LibsignalMsgPublicPart × Plain ℓ))) (s : SimState PQ Pt ℓ) :
    (onAnswerPure qep Q w isDel ci? T pq' res s).2.stopped = s.stopped ∧
    (onAnswerPure qep Q w isDel ci? T pq' res s).2.amb = s.amb := by
  unfold onAnswerPure
  cases res with
  | none => exact ⟨rfl, rfl⟩
  | some r => cases r with
    | rejected => exact ⟨rfl, rfl⟩
    | accepted t i pm => exact n1_onAcceptPure_stopped_and_amb ℓ qep Q w isDel t i _ ci? T pq' s

private theorem n1_fwdCPure_stopped_and_amb (c3a : Bool) (Q : Party) (w : Bytes) (isDel : Bool)
    (ci? : Option ℕ) (T : PublicKey) (pq' : PQ) {honestC : Option (Fig8C Pt)} {c' : Fig8C Pt}
    (x : JointC PQ Pt ℓ) :
    (fwdCPure P ℓ Dh encPt encT idOf lam qep c3a Q w isDel ci? T pq' honestC c' x).2.1.base.stopped = x.1.base.stopped ∧
    (fwdCPure P ℓ Dh encPt encT idOf lam qep c3a Q w isDel ci? T pq' honestC c' x).2.1.base.amb = x.1.base.amb := by
  unfold fwdCPure; dsimp only
  have hplain := n1_onAnswerPure_stopped_and_amb ℓ qep Q w isDel ci? T pq'
    (fwdPure lF8 3 (qep + 1) SM.Config.h1 x.1.base Q c' x.2.1).1 x.1.base
  cases honestC with
  | none => exact hplain
  | some c =>
    dsimp only; split
    · cases predictReceiveWithSnapshots (fig := lF8) (fs := lFS P.C P.codec ℓ encT idOf 25000) P x.1 Q w c c' with
      | none => exact ⟨rfl, rfl⟩
      | some o => cases o with
        | none => exact ⟨rfl, rfl⟩
        | some tipm =>
          rcases tipm with ⟨t, i, pm⟩; dsimp only; split
          · exact n1_onAcceptPure_stopped_and_amb ℓ qep Q w true t i pm.2 ci? T pq' x.1.base
          · exact ⟨rfl, rfl⟩
    · exact hplain

private theorem n1_simRecvStepCGen_stopped_and_amb_le (c3a : Bool) (Q : Party) (w : Bytes)
    (isDel : Bool) (x : JointC PQ Pt ℓ) :
    ((p9 simRecvStepCGen) c3a Q w isDel x).2.1.base.stopped = x.1.base.stopped ∧
    x.1.base.amb ≤ ((p9 simRecvStepCGen) c3a Q w isDel x).2.1.base.amb := by
  let Goal (r : Option (RecvResult (Plain ℓ)) × JointC PQ Pt ℓ) : Prop :=
    r.2.1.base.stopped = x.1.base.stopped ∧ x.1.base.amb ≤ r.2.1.base.amb
  have hite : ∀ {c : Prop} [Decidable c] {a b : Option (RecvResult (Plain ℓ)) × JointC PQ Pt ℓ},
      Goal a → Goal b → Goal (if c then a else b) := fun ha hb => by split <;> assumption
  change Goal ((p9 simRecvStepCGen) c3a Q w isDel x)
  unfold simRecvStepCGen; dsimp only
  refine hite ⟨rfl, le_rfl⟩ (hite ⟨rfl, le_rfl⟩ (hite ⟨rfl, le_rfl⟩ (hite ⟨rfl, le_rfl⟩ (hite ⟨rfl, le_rfl⟩ ?_))))
  cases (signalWireCodec P.codec).parse (w.take (w.length - 8)) with
  | none => exact ⟨rfl, le_rfl⟩
  | some hb =>
    rcases hb with ⟨h, _⟩; dsimp only
    refine hite ⟨rfl, le_rfl⟩ (hite ⟨rfl, le_rfl⟩ ?_)
    cases P.spqr.recv (x.1.base.pq Q) h.pqRatchet with
    | error _ => exact ⟨rfl, le_rfl⟩
    | ok ps =>
      rcases ps with ⟨pq', salt⟩; dsimp only
      cases (x.1.base.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) with
      | some ci =>
        dsimp only
        exact hite ⟨rfl, le_rfl⟩
          ⟨(n1_fwdCPure_stopped_and_amb P ℓ Dh encPt encT idOf lam qep c3a Q w isDel (some ci) h.senderRatchetKey pq' x).1,
           (n1_fwdCPure_stopped_and_amb P ℓ Dh encPt encT idOf lam qep c3a Q w isDel (some ci) h.senderRatchetKey pq' x).2.ge⟩
      | none =>
        dsimp only; refine hite ⟨rfl, le_rfl⟩ (hite ⟨rfl, le_rfl⟩ ?_)
        set x₁ : JointC PQ Pt ℓ :=
          if (inReceiveOnlyEpoch x.1.base.mir Q || (Q == Party.A && (x.1.base.chains Q).any (·.key.isNone))) then
            ({ x.1 with base := { x.1.base with amb := x.1.base.amb + 1 } }, x.2) else x
        have hx₁ : x₁.1.base.stopped = x.1.base.stopped ∧ x.1.base.amb ≤ x₁.1.base.amb := by
          dsimp only [x₁]; split
          · exact ⟨rfl, Nat.le_succ _⟩
          · exact ⟨rfl, le_rfl⟩
        refine hite hx₁ ?_
        cases decT h.senderRatchetKey with
        | none => exact hx₁
        | some T =>
          dsimp only; refine hite ?_ ?_
          · unfold fwdEvictCPure; dsimp only; split
            · exact hx₁
            · exact ⟨(n1_fwdCPure_stopped_and_amb P ℓ Dh encPt encT idOf lam qep false Q w isDel none h.senderRatchetKey pq' x₁).1.trans hx₁.1,
                hx₁.2.trans (n1_fwdCPure_stopped_and_amb P ℓ Dh encPt encT idOf lam qep false Q w isDel none h.senderRatchetKey pq' x₁).2.ge⟩
          · exact ⟨(n1_fwdCPure_stopped_and_amb P ℓ Dh encPt encT idOf lam qep c3a Q w isDel none h.senderRatchetKey pq' x₁).1.trans hx₁.1,
              hx₁.2.trans (n1_fwdCPure_stopped_and_amb P ℓ Dh encPt encT idOf lam qep c3a Q w isDel none h.senderRatchetKey pq' x₁).2.ge⟩

private theorem n1_simRecvUsesCoin_none (Q : Party) (w : Bytes) (isDel : Bool)
    (st : SimState PQ Pt ℓ × F8GS) :
    simRecvUsesCoin P encT decT none Q w isDel st = false := by
  unfold simRecvUsesCoin; dsimp only
  simp only [show ((none : Option ℕ) == some st.1.amb) = false from rfl, Bool.and_false, Bool.false_eq_true, ite_false]
  repeat' (first | rfl | split)

private theorem n1_simRecvStops_none (Q : Party) (w : Bytes) (isDel : Bool)
    (st : SimState PQ Pt ℓ × F8GS) :
    (p9 simRecvStops) none Q w isDel st = false := by
  have hst : ((p9 simRecvStep) none Q w isDel 0 st).2.1.stopped = st.1.stopped := by
    let Goal (r : Option (RecvResult (Plain ℓ)) × (SimState PQ Pt ℓ × F8GS)) : Prop := r.2.1.stopped = st.1.stopped
    have hite : ∀ {c : Prop} [Decidable c] {a b : Option (RecvResult (Plain ℓ)) × (SimState PQ Pt ℓ × F8GS)},
        Goal a → Goal b → Goal (if c then a else b) := fun ha hb => by split <;> assumption
    change Goal ((p9 simRecvStep) none Q w isDel 0 st)
    unfold simRecvStep; dsimp only
    simp only [show ((none : Option ℕ) == some st.1.amb) = false from rfl, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine hite rfl (hite rfl (hite rfl (hite rfl (hite rfl ?_))))
    cases (signalWireCodec P.codec).parse (w.take (w.length - 8)) with
    | none => rfl
    | some hb =>
      rcases hb with ⟨h, _⟩; dsimp only; refine hite rfl ?_
      cases P.spqr.recv (st.1.pq Q) h.pqRatchet with
      | error _ => rfl
      | ok ps =>
        rcases ps with ⟨pq', salt⟩; dsimp only
        cases (st.1.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) with
        | some ci => exact hite rfl (onAnswerPure_stopped _ _ _ _ _ _ _ _ _)
        | none =>
          refine hite rfl (hite rfl (hite ?_ ?_))
          · dsimp only [Goal]; split <;> rfl
          · cases decT h.senderRatchetKey with
            | none => dsimp only [Goal]; split <;> rfl
            | some T => dsimp only [Goal]; rw [onAnswerPure_stopped]; split <;> rfl
  unfold simRecvStops; rw [hst]; cases st.1.stopped <;> simp

private theorem n1_stepSimCNone_corr_stopped_and_amb (Q : Party) (x : JointC PQ Pt ℓ)
    (z : Option (GhostState PQ) × JointC PQ Pt ℓ)
    (hz : z ∈ support ((p9 stepSimCNone) (.inr Q) x)) :
    z.2.1.base.stopped = x.1.base.stopped ∧ z.2.1.base.amb = x.1.base.amb := by
  unfold stepSimCNone at hz
  rw [MonadAttach.mem_support_bind] at hz
  rcases hz with ⟨r, hr, hz⟩; simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
  change r ∈ support (((guardC (simCorrC P encT (probeHook lF8 (qep + 1)) Dh Q)).run x.1).run x.2) at hr
  unfold guardC simCorrC at hr; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hr
  split at hr
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨rfl, rfl⟩
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hr
  split at hr
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨rfl, rfl⟩
  simp only [StateT.run_bind, MonadAttach.mem_support_bind] at hr
  rcases hr with ⟨res, hres, hr⟩
  change res ∈ support ((((probeHook lF8 (qep + 1)).lift
    (SM.corrQuery (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BV256) (C := Fig8C Pt) Q) >>=
    fun a => pure (a, x.1)) : ProbeM Pt ℓ _).run x.2) at hres
  rw [StateT.run_bind] at hres
  simp only [MonadAttach.mem_support_bind, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hres
  rcases hres with ⟨⟨res₀, gh₁⟩, _, rfl⟩
  cases res₀ with
  | none => simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨rfl, rfl⟩
  | some st =>
    simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact ⟨rfl, rfl⟩

theorem n1_stepSimCEager_none_stopped_and_amb_le
    (q : (SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Domain)
    (x : JointC PQ Pt ℓ) (ec : Party → BV256)
    (z : (SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Range q × (JointC PQ Pt ℓ × (Party → BV256)))
    (hz : z ∈ support ((p9 stepSimCEager) none q x ec)) :
    z.2.1.1.base.stopped = x.1.base.stopped ∧ x.1.base.amb ≤ z.2.1.1.base.amb := by
  have hcx : ∀ Q (sC : SStC) (s' : SimState PQ Pt ℓ) (res : Option Bytes),
      (cxSend P Dh encPt encT idOf lam Q sC s' res).base = s' := fun Q sC s' res => by cases res <;> rfl
  have hsend_fall : ∀ (q_s : (SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Domain)
      (res : (SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Range q_s × ((SimState PQ Pt ℓ × F8GS) × (Party → BV256))),
      (∀ st z₀, z₀ ∈ support ((p9 stepSim) none q_s st) → z₀.2.1.stopped = st.1.stopped ∧ z₀.2.1.amb = st.1.amb) →
      res ∈ support ((p9 stepSim) none q_s x.sim >>= fun res =>
        updateAllEagerCoins x.sim.1.mir res.2.1.mir (fun _ => false) ec >>= fun ec' => pure (res.1, (res.2, ec'))) →
      res.2.1.1.stopped = x.1.base.stopped ∧ x.1.base.amb ≤ res.2.1.1.amb := by
    intro q_s res hstep h
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at h
    rcases h with ⟨res₀, hres₀, ec', _, rfl⟩
    have hs := hstep x.sim res₀ hres₀; exact ⟨hs.1, hs.2.ge⟩
  rcases q with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · change z ∈ support ((p9 stepSimCEagerTransmit) none Q m₀ r x ec) at hz
    unfold stepSimCEagerTransmit at hz
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨res, hres, rfl⟩; dsimp only; rw [hcx]; unfold stepSimEagerTransmit at hres
    have hfb := hsend_fall (.inl (.inl (.inl (.inl (Q, m₀, r))))) res
      (fun st z₀ hz₀ => n1_stepSim_send_stopped_and_amb P ℓ Dh encPt encT idOf lam qep Q m₀ none r st z₀
        (by simpa [stepSim, stepSimNone, LibsignalSim.simImpl] using hz₀))
    split at hres
    · cases hep : x.sim.1.mir.epMgmt 3 qep Q r.isSome with
      | some s₁ =>
        simp only [hep, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hres
        rcases hres with ⟨rq, _, ec', _, rfl⟩
        have hs := n1_simSendStep_stopped_and_amb P ℓ Dh encPt encT idOf lam qep Q m₀ none r.isSome s₁ rq (ec Q) x.sim
        exact ⟨hs.1, hs.2.ge⟩
      | none => simp only [hep] at hres; exact hfb hres
    · exact hfb hres
  · change z ∈ support ((p9 stepSimCEagerChall) none Q m₀ m₁ r x ec) at hz
    unfold stepSimCEagerChall at hz
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨res, hres, rfl⟩; dsimp only; rw [hcx]; unfold stepSimEagerChall at hres
    have hfb := hsend_fall (.inl (.inl (.inl (.inr (Q, m₀, m₁, r))))) res
      (fun st z₀ hz₀ => n1_stepSim_send_stopped_and_amb P ℓ Dh encPt encT idOf lam qep Q m₀ (some m₁) r st z₀
        (by simpa [stepSim, stepSimNone, LibsignalSim.simImpl] using hz₀))
    split at hres
    · cases hep : x.sim.1.mir.epMgmt 3 qep Q r.isSome with
      | some s₁ =>
        simp only [hep] at hres; split at hres
        · exact hfb hres
        · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hres
          rcases hres with ⟨rq, _, ec', _, rfl⟩
          have hs := n1_simSendStep_stopped_and_amb P ℓ Dh encPt encT idOf lam qep Q m₀ (some m₁) r.isSome s₁ rq (ec Q) x.sim
          exact ⟨hs.1, hs.2.ge⟩
      | none => simp only [hep] at hres; exact hfb hres
    · exact hfb hres
  · rw [stepSimCEager_deliver_of_not_stops P ℓ Dh encPt encT decT idOf lam qep none Q w x ec
      (n1_simRecvUsesCoin_none P ℓ encT decT Q w true x.sim)
      ((p9 n1_simRecvStops_none) Q w true x.sim)] at hz
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨_, _, rfl⟩
    exact (p9 n1_simRecvStepCGen_stopped_and_amb_le) true Q w true x
  · change z ∈ support ((p9 stepSimCEagerInject) none Q w x ec) at hz
    unfold stepSimCEagerInject at hz
    rw [n1_simRecvUsesCoin_none P ℓ encT decT Q w false x.sim] at hz
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, evictStopsC_none, stepSimC,
      (p9 n1_simRecvStops_none) Q w false x.sim, stepSimCNone_inject_eq, pure_bind,
      MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨_, _, rfl⟩
    exact (p9 n1_simRecvStepCGen_stopped_and_amb_le) true Q w false x
  · change z ∈ support ((p9 stepSimCEagerCorr) none Q x ec) at hz
    unfold stepSimCEagerCorr at hz
    simp only [stepSimC, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨res, hres, _, _, rfl⟩
    have hcorr := (p9 n1_stepSimCNone_corr_stopped_and_amb) Q x res hres
    exact ⟨hcorr.1, hcorr.2.ge⟩

theorem evalDist_runSimCEager_stopped_win_of_lt_amb (j : ℕ)
    (oa : SM.AdversaryComp (GhostState PQ) (Plain ℓ) PQC Bytes α)
    (x : JointC PQ Pt ℓ) (ec : Party → BV256)
    (hstop : x.1.base.stopped = false) (hlt : j < x.1.base.amb) :
    𝒟[(p9 runSimCEager) (some j) oa x ec >>= fun r => pure (r.2.1.1.base.stopped && r.2.1.2.1.win)] =
      𝒟[(pure false : ProbComp Bool)] := by
  induction oa using OracleComp.inductionOn generalizing x ec with
  | pure a => simp [runSimCEager_pure, hstop]
  | query_bind t cont ih =>
    cases t with
    | inl u =>
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, runSimCEager_inl_bind, bind_assoc]
      exact evalDist_bind_const_of_support _ _ (pure false) fun y _ => ih y x ec hstop hlt
    | inr q =>
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, runSimCEager_inr_bind, bind_assoc]
      rw [(p9 stepSimCEager_some_eq_none_of_not_div) j q x ec (Nat.ne_of_lt hlt)]
      refine evalDist_bind_const_of_support _ _ (pure false) fun r hr => ?_
      have hs := (p9 n1_stepSimCEager_none_stopped_and_amb_le) q x ec r hr
      exact ih r.1 r.2.1 r.2.2 (hs.1.trans hstop) (Nat.lt_of_lt_of_le hlt hs.2)

/-- Unhalted post-step continuation environment for `CloseByStateC`. -/
def stepEnvC_unhalted (post : α → Bool)
    (q_sm : (SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Domain)
    (cont : (SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Range q_sm →
      SM.AdversaryComp (GhostState PQ) (Plain ℓ) PQC Bytes α) :
    StepEnvC PQ Pt ℓ ((SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Range q_sm) where
  contR ans s_R := runRCont sms 3 qep (configR1OnCurve adm) (cont ans) s_R >>= fun z => pure (post z.1 || z.2.win)
  contSim ans x ec := (p9 runSimCEager) none (cont ans) x ec >>= fun z => pure (post z.1 || z.2.1.2.1.win)
  contWin0 ans x ec := (p9 runSimCEager) none (cont ans) x ec >>= fun z => pure z.2.1.2.1.win
  contWinS j ans x ec := (p9 runSimCEager) (some j) (cont ans) x ec >>= fun z => pure (z.2.1.1.base.stopped && z.2.1.2.1.win)
  contEps ans s_R := runRCont sms 3 qep (configEpoch0Distinguisher adm) (cont ans) s_R >>=
    fun z => pure ((decide (0 < z.2.maxAcc .A 0) || z.2.win) && !(z.2.corrs.contains (.B, 0)))
  contHid ans x ec := (p9 runHidC) (cont ans) x ec
  postOk _ := True
  h_stopped_win j ans x ec hstop hec := (p9 evalDist_runSimCEager_stopped_and_win) (some j) (cont ans) x ec hstop hec
  h_lt_amb j ans x ec hstop hlt := (p9 evalDist_runSimCEager_stopped_win_of_lt_amb) j (cont ans) x ec hstop hlt
  h_win_sim ans x ec hwin := (p9 evalDist_runSimCEager_win_true) (cont ans) x ec hwin _ (fun _ hz => by simp [hz])
  h_win_win0 ans x ec hwin := (p9 evalDist_runSimCEager_win_true) (cont ans) x ec hwin _ (fun _ hz => by simp [hz])
  h_win_R ans s_R hwin := evalDist_runRCont_win_true sms 3 qep (configR1OnCurve adm) (cont ans) s_R hwin _ (fun _ hz => by simp [hz])
  h_eps0 ans s_R heps := evalDist_runRCont_eps0_true sms 3 qep (configEpoch0Distinguisher adm) (cont ans) s_R heps _
    (fun _ hz => by rcases hz with ⟨h1, h2, _⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
  h_fl ans x ec hfl := (p9 evalDist_runHidC_of_fl_true) (cont ans) x ec hfl

/-- Recovers `CloseByStateC` from `CloseByStateCK` instantiated at `stepEnvC_unhalted`. -/
theorem closeByStateC_of_closeByStateCK (q : ℕ) (δ : ℝ≥0∞) (post : α → Bool)
    (q_sm : (SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Domain)
    (cont : (SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Range q_sm →
      SM.AdversaryComp (GhostState PQ) (Plain ℓ) PQC Bytes α)
    (s_R : GGS) (sC : SStC) (s_fig8 : F8GS) (fl : Bool) (ec : Party → BV256) (winBefore : ℕ → Bool)
    (h : (p9 CloseByStateCK) q δ q_sm ((p9 stepEnvC_unhalted) post q_sm cont) s_R sC s_fig8 fl ec winBefore) :
    (p9 CloseByStateC) q δ post
      (liftM (OracleSpec.query (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes)
        (.inr q_sm)) >>= cont)
      s_R sC s_fig8 fl ec winBefore := by
  unfold CloseByStateC
  refine closeByRefinesH_congr_all ?_ ?_ ?_ ?_ ?_ (h fun _ _ => trivial)
  · simp only [runRCont_inr_bind, bind_assoc, stepEnvC_unhalted]
  · simp only [runSimCEager_inr_bind, bind_assoc, stepEnvC_unhalted]
  · intro idx _; unfold runWinAtC
    cases idx with
    | zero => simp only [runSimCEager_inr_bind, bind_assoc, stepEnvC_unhalted]
    | succ j =>
      dsimp only [stepEnvC_unhalted]; split
      · rfl
      · simp only [runSimCEager_inr_bind, bind_assoc]
  · simp only [runRCont_inr_bind, bind_assoc, stepEnvC_unhalted]
  · simp only [runHidC, runSimCEager_inr_bind, bind_assoc, stepEnvC_unhalted]

theorem closeByPostK_unhalted_of_closeByStateC (q : ℕ) (δ : ℝ≥0∞) (post : α → Bool)
    (q_sm : (SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Domain)
    (cont : (SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Range q_sm →
      SM.AdversaryComp (GhostState PQ) (Plain ℓ) PQC Bytes α)
    (ans : (SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Range q_sm)
    (s_R : GGS) (sC : SStC) (s_fig8 : F8GS) (fl : Bool) (ec : Party → BV256) (winBefore : ℕ → Bool)
    (h : (p9 CloseByStateC) q δ post (cont ans) s_R sC s_fig8 fl ec winBefore) :
    CloseByPostK P ℓ Dh encPt qep q δ ((p9 stepEnvC_unhalted) post q_sm cont) ans s_R sC s_fig8 fl ec winBefore :=
  fun _ => closeByRefinesH_congr_all rfl rfl (fun idx _ => by cases idx <;> rfl) rfl rfl h

abbrev recvQuery (PQ PQC : Type) (ℓ : ℕ) (isDel : Bool) (Q : Party) (w : Bytes) :
    (SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Domain :=
  match isDel with | true => .inl (.inl (.inr (Q, w))) | false => .inl (.inr (Q, w))

abbrev recvGuard (isDel : Bool) (Q : Party) (w : Bytes) (s : SimState PQ Pt ℓ) : Prop :=
  match isDel with
  | true => (s.mir.inTransit Q.other w).isSome = true
  | false => ((s.mir.inTransit Q.other w).isSome || !(s.mir.safeInj 3) || !(adm w)) = false

end EvictedBase

section EvictedIntra

variable {Pt PQ PQC : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt] [Inhabited PQ]
  [SampleableType PQC]
variable {P : Params PQ PQC} {ℓ : ℕ} {Dh : DHFun BV256 Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {idOf : Party → IdentityKey} {lam : Pt} {qep : ℕ}

local notation "GGS" => SM.GameState (GhostState PQ) (Plain ℓ) Bytes
local notation "F8GS" => SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)
local notation "SStC" => LibsignalToModularSchemeSimState PQ Pt ℓ
local notation "lF8" => lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
local notation "sms" => libsignalSessionScheme P ℓ encPt lam
local notation "adm" => ratchetKeyAdmissible P.codec decT encT
local macro "p9" f:ident : term => `($f P ℓ Dh encPt encT decT idOf lam qep)

private abbrev stepRRejectEq (P : Params PQ PQC) (ℓ : ℕ) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep : ℕ) (isDel : Bool) (Q : Party) (w : Bytes)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) Bytes) : Prop :=
  match isDel with
  | true => stepR (libsignalSessionScheme P ℓ encPt lam) 3 qep (configR1OnCurve (ratchetKeyAdmissible P.codec decT encT))
      (.inl (.inl (.inr (Q, w)))) s_R =
      (($ᵗ BV256 : ProbComp BV256) >>= fun _ => pure (some (SM.RecvResult.rejected : SM.RecvResult (Plain ℓ)), s_R))
  | false => stepR (libsignalSessionScheme P ℓ encPt lam) 3 qep (configR1OnCurve (ratchetKeyAdmissible P.codec decT encT))
      (.inl (.inr (Q, w))) s_R =
      (($ᵗ BV256 : ProbComp BV256) >>= fun _ => pure (some (SM.RecvResult.rejected : SM.RecvResult (Plain ℓ)), s_R))

private theorem evicted_stepR_reject (encPt : Pt → Bytes) (lam : Pt) (qep : ℕ) {isDel : Bool}
    {Q : Party} {w : Bytes} {s_R : GGS} {s : SimState PQ Pt ℓ} {s_fig8 : F8GS}
    (hmeta : SameMeta s_R s s_fig8) (hguard : recvGuard P ℓ encT decT isDel Q w s)
    (hrcv : ∀ rc, P.receive (s_R.st Q) w rc = none) :
    stepR (libsignalSessionScheme P ℓ encPt lam) 3 qep (configEpoch0Distinguisher adm) (recvQuery PQ PQC ℓ isDel Q w) s_R =
      stepR (libsignalSessionScheme P ℓ encPt lam) 3 qep (configR1OnCurve adm) (recvQuery PQ PQC ℓ isDel Q w) s_R ∧
    stepRRejectEq P ℓ encPt encT decT lam qep isDel Q w s_R := by
  cases isDel with
  | true =>
    rcases Option.isSome_iff_exists.mp hguard with ⟨r_mir, htr_mir⟩
    have hR_map := hmeta.inTransit_R_map Q.other w; rw [htr_mir, Option.map_some] at hR_map
    rcases Option.map_eq_some_iff.mp hR_map with ⟨r_R, hr_R, _⟩
    refine ⟨stepR_deliver_D0_eq_R1Inj P ℓ encPt decT encT lam qep Q w s_R, ?_⟩
    dsimp only [stepRRejectEq]
    rw [stepR_deliver_R1Inj_some P ℓ encPt decT encT lam qep Q w s_R r_R hmeta.hwin_R hr_R]
    congr 1; funext rc; rw [hrcv rc]
  | false =>
    have hguard_R : (s_R.win || (s_R.inTransit Q.other w).isSome || !(s_R.safeInj 3) ||
        !((configR1OnCurve (St := GhostState PQ) (Msg := Plain ℓ) adm).injOK w)) = false := by
      rw [hmeta.hwin_R, hmeta.inTransit_R_isSome, hmeta.safeInj_R]; simpa [configR1OnCurve] using hguard
    refine ⟨stepR_inject_configD0_eq_configR1OnCurve P ℓ encPt lam adm qep Q w s_R
      (Or.inr fun rc _ _ _ _ h => by unfold libsignalSessionScheme at h; dsimp only at h; rw [hrcv rc] at h; cases h), ?_⟩
    dsimp only [stepRRejectEq]; rw [stepR_inject_eq]; simp only [hguard_R, Bool.false_eq_true, ↓reduceIte]
    congr 1; funext rc
    have hrcv_R : (libsignalSessionScheme P ℓ encPt lam).receive (s_R.st Q) w rc = none := by
      unfold libsignalSessionScheme; dsimp only; rw [hrcv rc]; rfl
    unfold injectRPure; simp only [hguard_R, Bool.false_eq_true, ↓reduceIte, hrcv_R]

private theorem evicted_stepSimCEager_of_not_stops {k : Option ℕ} {isDel : Bool} {Q : Party}
    {w : Bytes} {x : JointC PQ Pt ℓ} {ec : Party → BV256} (hec : ValidEagerCoins x.1.base.mir ec)
    (huse : simRecvUsesCoin P encT decT k Q w isDel x.sim = false)
    (hstops : (p9 simRecvStops) k Q w isDel x.sim = false)
    {r : Option (SM.RecvResult (Plain ℓ)) × JointC PQ Pt ℓ}
    (hres : (p9 simRecvStepCGen) isDel Q w isDel x = r)
    (hmir : r.2.1.base.mir.epoch = x.1.base.mir.epoch)
    (hev : evictStopsC P encT decT k Q w isDel x = false := by evict_stops_tac) :
    match isDel with
    | true => (p9 stepSimCEager) k (.inl (.inl (.inr (Q, w)))) x ec = pure (r.1, (r.2, ec))
    | false => (p9 stepSimCEager) k (.inl (.inr (Q, w))) x ec = pure (r.1, (r.2, ec)) := by
  cases isDel
  · exact stepSimCEager_inject_of_not_stops hec huse hstops hres hmir hev
  · exact stepSimCEager_deliver_of_not_stops_same_epoch hec huse hstops hres hmir hev

theorem receive_none_of_spurPtStep_false_inWin {Inv : ℕ → PQ → Prop}
    (hX : X25519RealizesDh P.C Dh encPt encT) {q r : ℕ} {x₀ : BV256}
    {s_R : GGS} {s : SimState PQ Pt ℓ} {s_fig8 : F8GS}
    {ec : Party → BV256} {winBefore : ℕ → Bool} {epExp : ℕ → BV256}
    (hsim : SimInvC P (InvB Inv q r) ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    {Q : Party} {w : Bytes} (hlen : ¬ w.length < 9) (hw32 : w.length < 2 ^ 32)
    {h : SignalHeader} {body : Bytes}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true)
    {pq' : PQ} {salt : Salt} (hspqr : P.spqr.recv (s.pq Q) h.pqRatchet = .ok (pq', salt))
    (hpan : P.spqr.recvPanics (s.pq Q) h.pqRatchet = false)
    (hinw : inReceiveOnlyEpoch s.mir Q = true)
    {T : Pt} (hT_dec : decT h.senderRatchetKey = some T) (hT_ne0 : T ≠ 0) (hencT : encT T = h.senderRatchetKey)
    (hfind_res : ((resolveSim (encT (Dh.dh x₀ Dh.base)) s).chains Q).findIdx?
      (fun g => g.key == some h.senderRatchetKey) = none)
    (hdummy_res : ∀ g ∈ (resolveSim (encT (Dh.dh x₀ Dh.base)) s).chains Q,
      g.key = none → h.senderRatchetKey ≠ dummyKey)
    (hspur : spurPtStep P Dh encPt decT Q w false (ec Q) (s, s_fig8) = false) :
    ∀ rc, P.receive (s_R.st Q) w rc = none := by
  letI : DecidableEq PQ := Classical.decEq PQ
  let spkKey := encT (Dh.dh x₀ Dh.base)
  rcases hsim.hspur Q with ⟨_, T_base, hinw_sp, _, _⟩
  rcases hinw_sp hinw with ⟨_, hγ, hT_base_ne0, _⟩
  have hspur_single : spurBadSinglePt P encPt Dh Q (s_fig8.st Q).root T_base w salt T (ec Q) = false := by
    unfold spurPtStep at hspur
    simpa only [hsim.hmeta.hwin_fig8, hinw, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hγ, hT_base_ne0, hlen, hparse, hspqr, hpan, hT_dec, hT_ne0] using hspur
  have hf_R := expectedGhost_session_fields P Dh encPt spkKey s Q (s_fig8.st Q) (ec Q)
  rw [← hsim.hst_R Q] at hf_R
  rcases hf_R with ⟨hparty_R, hver_R, hloc_R, hrem_R, hpq_R, hrc_R⟩
  have hfind_R : (s_R.st Q).session.receiverChains.findIdx?
      (fun ch => ch.senderRatchetKey == h.senderRatchetKey) = none := by
    rw [hrc_R, findIdx_toRecvChain_gen (s_fig8.st Q) ((resolveSim spkKey s).chains Q)
      h.senderRatchetKey hdummy_res]; exact hfind_res
  have hexp := expectedGhost_of_inWin_true P Dh encPt spkKey s Q (s_fig8.st Q) (ec Q) T_base hinw hγ
  intro rc
  exact receive_newChain_eq_none_of_spurBadSinglePt_false P Dh encPt encT hX Q (s_R.st Q)
    hparty_R hver_R hloc_R hrem_R (s_fig8.st Q).root T_base (ec Q) _ 0
    (by rw [hsim.hst_R Q, hexp]; rfl) (by rw [hsim.hst_R Q, hexp]; rfl)
    w hlen hw32 h body hparse haddrs pq' salt (hpq_R ▸ hspqr) hfind_R T hT_ne0 hencT hspur_single rc

/-- Shared `P.receive = none` proof for an honest wire from an evicted epoch whose salt matches. -/
theorem evicted_saltMatch_receive_none {Inv : ℕ → PQ → Prop}
    (hX : X25519RealizesDh P.C Dh encPt encT) (hinj : Function.Injective encT)
    {q r : ℕ} {x₀ : BV256} {s_R : GGS} {s : SimState PQ Pt ℓ} {s_fig8 : F8GS}
    {ec : Party → BV256} {winBefore : ℕ → Bool} {epExp : ℕ → BV256}
    (hsim : SimInvC P (InvB Inv q r) ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    {Q : Party} {w : Bytes} {c : Fig8C Pt} (hc_mem : (w, c) ∈ s.honest)
    (hc_sender : Party.senderOf c.1.1 = Q.other) (hlen : ¬ w.length < 9)
    {h : SignalHeader} {body : Bytes}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true)
    {pq' : PQ} {salt : Salt} (hspqr : P.spqr.recv (s.pq Q) h.pqRatchet = .ok (pq', salt))
    (hfind : (s.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = none)
    (hepoch : c.1.1 ≠ s.mir.epoch Q + 1) (hsalt : c.2.2.2 = effectiveHkdfSalt32 salt) :
    ∀ rc, P.receive (s_R.st Q) w rc = none := by
  have hM := libX25519Rel_model hX
  rcases hsim.hhon (w, c) hc_mem with ⟨hc_inv, hc_max, _, hc_le_other⟩
  dsimp only at hc_max hc_le_other; rw [hc_sender] at hc_le_other
  have hother_adj : s.mir.epoch Q.other ≤ s.mir.epoch Q + 1 := by
    have h1 := (hsim.hep_adj Q.other).2; have h2 : Q.other.other = Q := by cases Q <;> rfl
    rwa [h2] at h1
  rcases honestEntryInvC_eq_raw P (InvB Inv q r) Dh encT epExp hc_inv hparse with ⟨_, hsrk, _, _⟩
  have hsrk_ne_spk : h.senderRatchetKey ≠ encT (Dh.dh x₀ Dh.base) :=
    hsrk ▸ deliver_srk_ne_spkKey hinj hsim hc_inv.2.2.1 hc_max
  have hc_not_mem : c.1.1 ∉ (s.chains Q).map (·.epoch) := by
    intro hmem_ep; rcases List.mem_map.mp hmem_ep with ⟨g, hg_mem, hg_ep⟩
    rcases hsim.hchains_sync Q g hg_mem with ⟨_, _, hg_key, _⟩
    have hgn : g.key.isNone = false := by
      cases Q with
      | B => exact hsim.hchainsB_none g hg_mem
      | A =>
        rw [Bool.eq_false_iff]; intro hnone
        have := hsim.hchainsA.1 g hg_mem hnone; have := hc_inv.2.2.1; dsimp only at *; omega
    simp only [hgn, Bool.false_eq_true, ↓reduceIte, hg_ep, ← hsrk] at hg_key
    have hnone := List.findIdx?_eq_none_iff.mp hfind g hg_mem; simp [hg_key] at hnone
  have hc_le_Q : c.1.1 ≤ s.mir.epoch Q := by omega
  rcases hsim.hspur Q with ⟨rk_base, T_base, hinw, hninw, hevict_spur⟩
  rcases hevict_spur (w, c) hc_mem hc_sender hc_le_Q hc_not_mem with ⟨hpos_Q, hspur_false⟩
  rcases expectedGhost_root_senderChain_of_posC hsim Q rk_base T_base hinw hninw hpos_Q with
    ⟨ck_prev, idx_prev, hrk_R, hsc_R⟩
  have hf_R := expectedGhost_session_fields P Dh encPt (encT (Dh.dh x₀ Dh.base)) s Q (s_fig8.st Q) (ec Q)
  rw [← hsim.hst_R Q] at hf_R; rcases hf_R with ⟨hparty_R, hver_R, hloc_R, hrem_R, hpq_R, _⟩
  have hfind_R : (s_R.st Q).session.receiverChains.findIdx?
      (fun ch => ch.senderRatchetKey == h.senderRatchetKey) = none := by
    rw [hsim.hst_R Q]
    exact expectedGhost_findIdx_none_of_ne P Dh encPt (encT (Dh.dh x₀ Dh.base))
      s Q (s_fig8.st Q) (ec Q) hsim.hchainsB_none h.senderRatchetKey hsrk_ne_spk hfind
  intro rc
  exact receive_evicted_honest_eq_none P Dh encPt encT hX Q (s_R.st Q)
    hparty_R hver_R hloc_R hrem_R rk_base T_base (epExp (maxActiveEp s.mir Q))
    ck_prev idx_prev hrk_R hsc_R w hlen (honestEntryInvC_len_lt hc_inv) h body hparse haddrs
    pq' salt (hpq_R.symm ▸ hspqr) hfind_R
    (epExp c.1.1) (hM.dh_ne_zero (epExp c.1.1) Dh.base hM.base_ne_zero) hsrk.symm
    (by rw [← spurBadSingle_effSalt, ← hsalt]; exact hspur_false) rc

private theorem closeByStateCK_evicted_reject_spkAmb {Inv : ℕ → PQ → Prop}
    {q r : ℕ} {δ : ℝ≥0∞} (hr : 0 < r) {isDel : Bool} {Q : Party} {w : Bytes}
    {E : StepEnvC PQ Pt ℓ ((SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Range (recvQuery PQ PQC ℓ isDel Q w))}
    {x₀ : BV256} {s_R : GGS} {sC : SStC} {s_fig8 : F8GS}
    {ec : Party → BV256} {winBefore : ℕ → Bool} {epExp : ℕ → BV256}
    (hinv : SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    (hguard : recvGuard P ℓ encT decT isDel Q w sC.base)
    (hinw : inReceiveOnlyEpoch sC.base.mir Q = false)
    (hrcv : ∀ rc, P.receive (s_R.st Q) w rc = none)
    (huse : ∀ k, simRecvUsesCoin P encT decT k Q w isDel (sC.base, s_fig8) = false)
    (hstops : ∀ k, (p9 simRecvStops) k Q w isDel (sC.base, s_fig8) = false)
    (hresC : (p9 simRecvStepCGen) isDel Q w isDel (sC, s_fig8, false) =
      (some .rejected, ({ sC with base := if (Q == Party.A && (sC.base.chains Q).any (·.key.isNone))
        then { sC.base with amb := sC.base.amb + 1 } else sC.base }, s_fig8, false)))
    (ih : ∀ ans s_R' sC' s_fig8' fl' ec' winBefore' epExp',
      SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q (r - 1) x₀ s_R' sC' s_fig8' ec' winBefore' epExp' →
      CloseByPostK P ℓ Dh encPt qep q δ E ans s_R' sC' s_fig8' fl' ec' winBefore') :
    (p9 CloseByStateCK) q δ (recvQuery PQ PQC ℓ isDel Q w) E s_R sC s_fig8 false ec winBefore := by
  have hmeta := hinv.hsim.hmeta
  obtain ⟨hD0, hstepR⟩ := evicted_stepR_reject encPt lam qep hmeta hguard hrcv
  cases isDel <;> {
    cases hspk : (Q == Party.A && (sC.base.chains Q).any (·.key.isNone))
    · rw [hspk] at hresC; dsimp only [Bool.false_eq_true, ↓reduceIte] at hresC
      have hstep := fun k => evicted_stepSimCEager_of_not_stops hinv.hsim.hec (huse k) (hstops k) hresC rfl
      exact (p9 closeByStateCK_inr_const_rc_same_amb) q δ _ E s_R s_R sC sC s_fig8 s_fig8 false false
        ec ec winBefore (some .rejected) hD0 hstepR (hstep none) (fun idx _ => hstep (some idx)) rfl le_rfl
        (ih (some .rejected) s_R sC s_fig8 false ec winBefore epExp (hinv.mono_r (Nat.sub_le r 1)))
    · rw [hspk] at hresC; dsimp only [↓reduceIte] at hresC
      let sC' : SStC := { sC with base := { sC.base with amb := sC.base.amb + 1 } }
      have hstep := fun k => evicted_stepSimCEager_of_not_stops hinv.hsim.hec (huse k) (hstops k) hresC rfl
      exact (p9 closeByStateCK_inr_amb_noStop) q δ _ E s_R sC sC' s_fig8 s_fig8 false false
        ec ec winBefore (some .rejected) ($ᵗ BV256) (fun _ => s_R) hD0 hstepR
        (hstep none) (hstep (some sC.base.amb)) rfl hmeta.hstop le_rfl
        (fun _ => ih (some .rejected) s_R sC' s_fig8 false ec
          (fun j => if j = sC.base.amb then false else winBefore j) epExp
          (simInvCX_inject_amb_reject P Inv ℓ Dh encPt encT idOf lam qep q r hr x₀ s_R sC s_fig8 ec winBefore epExp hinv rfl)) }

/-- Unified `deliver`/`inject` handler for all evicted salt-mismatch (`DEV-LS36`) branches:
inside `inReceiveOnlyEpoch` via `evictStopsC`, outside with out-of-range counter, in-range safe
forward (`safeInj 3 = true`), and in-range deliver probe (`safeInj 3 = false`). -/
theorem closeByStateCK_evictedMismatch {Inv : ℕ → PQ → Prop}
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    {q r : ℕ} {δ : ℝ≥0∞} (hr : 0 < r) {isDel : Bool} {Q : Party} {w : Bytes}
    {E : StepEnvC PQ Pt ℓ ((SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Range (recvQuery PQ PQC ℓ isDel Q w))}
    {x₀ : BV256} {s_R : GGS} {sC : SStC} {s_fig8 : F8GS}
    {ec : Party → BV256} {winBefore : ℕ → Bool} {epExp : ℕ → BV256}
    (hinv : SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    (hguard : recvGuard P ℓ encT decT isDel Q w sC.base)
    {c : Fig8C Pt} (hc_mem : (w, c) ∈ sC.base.honest)
    (hhonC : (sC.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2) = some c)
    (hlen : ¬ w.length < 9) {h : SignalHeader} {body : Bytes}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true)
    {pq' : PQ} {salt : Salt} (hspqr : P.spqr.recv (sC.base.pq Q) h.pqRatchet = .ok (pq', salt))
    (hpan : P.spqr.recvPanics (sC.base.pq Q) h.pqRatchet = false)
    (hfind : (sC.base.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = none)
    (hepoch : c.1.1 ≠ sC.base.mir.epoch Q + 1) (hsalt : c.2.2.2 ≠ effectiveHkdfSalt32 salt)
    (ih : ∀ ans s_R' sC' s_fig8' fl' ec' winBefore' epExp',
      SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q (r - 1) x₀ s_R' sC' s_fig8' ec' winBefore' epExp' →
      CloseByPostK P ℓ Dh encPt qep q δ E ans s_R' sC' s_fig8' fl' ec' winBefore') :
    (p9 CloseByStateCK) q δ (recvQuery PQ PQC ℓ isDel Q w) E s_R sC s_fig8 false ec winBefore := by
  letI : DecidableEq PQ := Classical.decEq PQ
  have hsim := hinv.hsim; have hmeta := hsim.hmeta; have hM := libX25519Rel_model hX
  let T := Dh.dh (epExp c.1.1) Dh.base; let spkKey := encT (Dh.dh x₀ Dh.base); let i := h.counter.toNat + 1
  rcases hsim.hhon (w, c) hc_mem with ⟨hhon_c, hc_le_M, _, _⟩
  rcases honestEntryInvC_eq_raw P (InvB Inv q r) Dh encT epExp hhon_c hparse with ⟨_, hsrk, _, _⟩
  have ht1 : 1 ≤ c.1.1 := hhon_c.2.2.1
  have hT_dec : decT h.senderRatchetKey = some T := by dsimp only [T]; rw [hsrk, hdec]
  have hT_ne0 : T ≠ 0 := hM.dh_ne_zero (epExp c.1.1) Dh.base hM.base_ne_zero
  have hzero_f : (decT h.senderRatchetKey == some 0) = false := by rw [hT_dec]; simp [beq_eq_false_iff_ne, hT_ne0]
  have hzero_T : (some T == some (0 : Pt)) = false := by simp [beq_eq_false_iff_ne, hT_ne0]
  have hsrk_ne_spk : h.senderRatchetKey ≠ spkKey := hsrk ▸ deliver_srk_ne_spkKey hinj hsim ht1 hc_le_M
  have hfind_res : ((resolveSim spkKey sC.base).chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = none := by
    rw [resolveSim_findIdx_eq_of_ne spkKey sC.base Q h.senderRatchetKey hsrk_ne_spk]; exact hfind
  have htr_none : isDel = true → (sC.base.mir.inTransit Q.other w).isNone = false := fun hD => by
    subst hD; dsimp only [recvGuard] at hguard; cases htr : sC.base.mir.inTransit Q.other w <;> simp [htr] at hguard ⊢
  cases hinw : inReceiveOnlyEpoch sC.base.mir Q with
  | true =>
    have hcase : evictCaseC P encT decT Q w isDel sC.base = true := by
      unfold evictCaseC; cases isDel
      · dsimp only [recvGuard] at hguard
        simp [hmeta.hstop, hmeta.hwin_mir, hguard, hlen, hparse, haddrs, hspqr, hpan, hfind, hhonC, hepoch, hsalt, hzero_f, hinw]
      · simp [hmeta.hstop, hmeta.hwin_mir, htr_none rfl, hlen, hparse, haddrs, hspqr, hpan, hfind, hhonC, hepoch, hsalt, hzero_f, hinw]
    have hev : evictStopsC P encT decT (some sC.base.amb) Q w isDel (sC, s_fig8, false) = true := by simp [evictStopsC, hcase]
    have huse_ev := simRecvUsesCoin_eq_false_of_evictCaseC P encT decT none Q w isDel (sC.base, s_fig8) hcase
    have hres_sim := (p9 simRecvStep_of_evictCaseC) none Q w isDel 0 (sC.base, s_fig8) hcase
    have hresC := (p9 simRecvStepCGen_of_evictCaseC) isDel Q w isDel (sC, s_fig8, false) hcase
    have huse_j := simRecvUsesCoin_eq_false_of_evictStopsC P encT decT (some sC.base.amb) Q w isDel (sC, s_fig8, false) hev
    have hw0 : 𝒟[(p9 stepSimCEager) (some sC.base.amb) (recvQuery PQ PQC ℓ isDel Q w) (sC, s_fig8, false) ec >>=
          fun r => E.contWinS sC.base.amb r.1 r.2.1 r.2.2] =
        𝒟[(pure (spurPtStep P Dh encPt decT Q w false (ec Q) (sC.base, s_fig8)) : ProbComp Bool)] := by
      cases isDel <;> {
        dsimp only [recvQuery, stepSimCEager, stepSimCEagerInject, stepSimCEagerDeliver]
        simp only [huse_j, hev, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
        exact evalDist_bind_const_of_support _ _ _ fun ec' hec' =>
          E.h_stopped_win sC.base.amb _ _ ec' rfl
            (validEagerCoins_of_mem_support_updateAllEagerCoins sC.base.mir _ _ ec ec' hec') }
    cases hspur : spurPtStep P Dh encPt decT Q w false (ec Q) (sC.base, s_fig8) with
    | true =>
      rw [hspur] at hw0
      cases isDel <;> exact (p9 closeByStateCK_inr_amb_stopEq_win) q δ _ E s_R sC s_fig8 false ec winBefore
        (by have := hsim.hamb; omega) hw0
    | false =>
      rw [hspur] at hw0
      have hrcv := receive_none_of_spurPtStep_false_inWin hX hsim hlen (honestEntryInvC_len_lt hhon_c)
        hparse haddrs hspqr hpan hinw hT_dec hT_ne0 hsrk.symm hfind_res (fun _ _ _ => hsrk ▸ hdum _) hspur
      obtain ⟨hD0, hstepR⟩ := evicted_stepR_reject encPt lam qep hmeta hguard hrcv
      cases isDel <;> {
        have hnone := evicted_stepSimCEager_of_not_stops hsim.hec huse_ev
          (simRecvStops_eq_false_of (by dsimp only [JointC.sim]; rw [hres_sim]; exact hmeta.hstop)) hresC rfl
        exact (p9 closeByStateCK_inr_amb_stopEq_false) q δ _ E s_R sC
          { sC with base := { sC.base with amb := sC.base.amb + 1 } } s_fig8 s_fig8 false false ec ec
          winBefore (some .rejected) ($ᵗ BV256) (fun _ => s_R) hD0 hstepR hnone hw0 rfl le_rfl
          (fun _ => ih (some .rejected) s_R { sC with base := { sC.base with amb := sC.base.amb + 1 } }
            s_fig8 false ec (fun j => if j = sC.base.amb then false else winBefore j) epExp
            (simInvCX_inject_amb_reject P Inv ℓ Dh encPt encT idOf lam qep q r hr x₀ s_R sC s_fig8 ec winBefore epExp hinv rfl)) }
  | false =>
    let spkAmb := Q == Party.A && (sC.base.chains Q).any (·.key.isNone)
    let s₁ : SimState PQ Pt ℓ := if spkAmb then { sC.base with amb := sC.base.amb + 1 } else sC.base
    let c' : Fig8C Pt := ((sC.base.mir.epoch Q + 1, some T), (i,
      ((w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))), effectiveHkdfSalt32 salt)))
    have hs₁_hon : s₁.honest = sC.base.honest := by dsimp only [s₁]; split <;> rfl
    have hs₁_mir : s₁.mir = sC.base.mir := by dsimp only [s₁]; split <;> rfl
    have hs₁_stop : ({ sC.base with amb := sC.base.amb + 1, stopped := false } : SimState PQ Pt ℓ) =
        { sC.base with amb := sC.base.amb + 1 } :=
      congrArg (SimState.mk _ _ _ _ _ _ _) hmeta.hstop.symm
    have huse : ∀ k, simRecvUsesCoin P encT decT k Q w isDel (sC.base, s_fig8) = false := fun k => by
      unfold simRecvUsesCoin; cases isDel
      · dsimp only [recvGuard] at hguard
        simp [hmeta.hstop, hmeta.hwin_mir, hguard, hlen, hparse, haddrs, hspqr, hpan, hfind, hhonC, hepoch]
      · simp [hmeta.hstop, hmeta.hwin_mir, htr_none rfl, hlen, hparse, haddrs, hspqr, hpan, hfind, hhonC, hepoch]
    have hstops : ∀ k, (p9 simRecvStops) k Q w isDel (sC.base, s_fig8) = false := fun k =>
      simRecvStops_eq_false_of (by
        unfold simRecvStep; cases isDel
        · dsimp only [recvGuard] at hguard
          simp [hmeta.hstop, hmeta.hwin_mir, hguard, hlen, hparse, haddrs, hspqr, hpan, hfind, hhonC, hepoch]
        · simp [hmeta.hstop, hmeta.hwin_mir, htr_none rfl, hlen, hparse, haddrs, hspqr, hpan, hfind, hhonC, hepoch])
    have hdec_t : decide (c.1.1 ≠ sC.base.mir.epoch Q + 1) = true := decide_eq_true hepoch
    have hdec_s : decide (c.2.2.2 = effectiveHkdfSalt32 salt) = false := decide_eq_false hsalt
    have hstepC_base : (p9 simRecvStepCGen) isDel Q w isDel (sC, s_fig8, false) =
        if decide (25000 < i - 1) || decide (2 ^ 32 ≤ i) then (some .rejected, ({ sC with base := s₁ }, (s_fig8, false)))
        else fwdEvictCPure P ℓ Dh encPt encT idOf lam qep isDel Q w isDel h.senderRatchetKey pq' c'
          ({ sC with base := s₁ }, (s_fig8, false)) := by
      have hx₁ : (if spkAmb then ({ sC with base := { sC.base with amb := sC.base.amb + 1, stopped := false } }, (s_fig8, false))
          else (sC, (s_fig8, false)) : JointC PQ Pt ℓ) = ({ sC with base := s₁ }, (s_fig8, false)) := by
        dsimp only [s₁]; split <;> [rw [hs₁_stop]; rfl]
      have htr_simp : (isDel && (sC.base.mir.inTransit Q.other w).isNone) = false ∧
          (!isDel && ((sC.base.mir.inTransit Q.other w).isSome || !sC.base.mir.safeInj 3 || !adm w)) = false := by
        cases isDel
        · dsimp only [recvGuard] at hguard; simp [hguard]
        · simp [htr_none rfl]
      unfold simRecvStepCGen; dsimp only
      simp only [hmeta.hstop, hmeta.hwin_mir, htr_simp.1, htr_simp.2, Bool.false_eq_true, ↓reduceIte,
        Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, hlen, hparse, haddrs, hspqr, hpan,
        hfind, hhonC, Option.map_some, hdec_t, hdec_s, Option.some_beq_some, beq_self_eq_true, beq_false,
        hzero_f, hinw, Bool.false_or, hT_dec, hzero_T]
      change (if decide (25000 < i - 1) || decide (2 ^ 32 ≤ i) then
          (some .rejected, if spkAmb then ({ sC with base := { sC.base with amb := sC.base.amb + 1, stopped := false } }, (s_fig8, false))
            else (sC, (s_fig8, false)))
        else fwdEvictCPure P ℓ Dh encPt encT idOf lam qep isDel Q w isDel h.senderRatchetKey pq' c'
          (if spkAmb then ({ sC with base := { sC.base with amb := sC.base.amb + 1, stopped := false } }, (s_fig8, false))
            else (sC, (s_fig8, false)))) = _
      rw [hx₁]
    have hghost_all := deliver_newChain_toGhost_none_and_pos lam hX hinj hdum hid hsim Q w hlen
      hparse haddrs hspqr hpan hfind hinw (sendsIn_succ_false_of_inWin_false sC.base.mir Q hinw) ht1 hc_le_M hsrk
    by_cases hbound : 25000 < i - 1 ∨ 2 ^ 32 ≤ i
    · have hbound_b : (decide (25000 < i - 1) || decide (2 ^ 32 ≤ i)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hbound
      refine closeByStateCK_evicted_reject_spkAmb hr hinv hguard hinw (hghost_all.1 hbound) huse hstops ?_ ih
      rw [hstepC_base, hbound_b]; rfl
    · have hjump : ¬ 25000 < i - 1 := fun hj => hbound (Or.inl hj)
      have hi32' : i < 2 ^ 32 := by have := fun hi => hbound (Or.inr hi); omega
      have hbound_f : (decide (25000 < i - 1) || decide (2 ^ 32 ≤ i)) = false := by
        rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        exact ⟨hjump, fun hi => hbound (Or.inr hi)⟩
      simp only [hbound_f, Bool.false_eq_true, ↓reduceIte] at hstepC_base
      have hghost := hghost_all.2 hjump hi32'
      cases hsafe : sC.base.mir.safeInj 3 with
      | true =>
        have hc'_not_hon : ∀ wc ∈ sC.base.honest, wc.2 ≠ c' := fun wc hwc heq_c' => by
          rcases hsim.hhon wc hwc with ⟨hhon_wc, hwc_le_M, _, _⟩
          have hdh : Dh.dh (epExp wc.2.1.1) Dh.base = Dh.dh (epExp c.1.1) Dh.base :=
            Option.some.inj (hhon_wc.2.2.2.2.2.2.1.symm.trans (congrArg (fun x : Fig8C Pt => x.1.2) heq_c'))
          exact hepoch ((hsim.hcoll wc.2.1.1 c.1.1 hwc_le_M hc_le_M hdh).symm.trans (congrArg (fun x : Fig8C Pt => x.1.1) heq_c'))
        obtain ⟨hfwd_c', hguard_fig8⟩ := deliver_fwdPure_eq_injectPure_and_guard idOf lam hsim Q c' hsafe hc'_not_hon
        have hstepC_fwd : ∀ s_fig8', injectPure lF8 3 (qep + 1) SM.Config.h1 Q c' s_fig8 = (some .rejected, s_fig8') →
            (p9 simRecvStepCGen) isDel Q w isDel (sC, s_fig8, false) =
              (some .rejected, ({ sC with base := s₁ }, s_fig8', false)) := fun s_fig8' hinj_f => by
          rw [hstepC_base]; unfold fwdEvictCPure fwdCPure
          simp only [hs₁_mir, hsafe, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          change (let z := fwdPure lF8 3 (qep + 1) SM.Config.h1 s₁ Q c' s_fig8
                  let kept' := match z.1 with
                    | some (.accepted _ _ _) => fUpd sC.kept Q (Kept.recv (fig := lF8) (fs := lFS P.C P.codec ℓ encT idOf 25000) c' (sC.kept Q))
                    | _ => sC.kept
                  let a := onAnswerPure qep Q w isDel none h.senderRatchetKey pq' z.1 s₁
                  (a.1, ({ sC with base := a.2, kept := kept' }, z.2, false))) = _
          rw [hfwd_c' s₁ hs₁_hon, hinj_f]; rfl
        cases hfig : (lF8).receive (s_fig8.st Q) c' with
        | none =>
          exact closeByStateCK_evicted_reject_spkAmb hr hinv hguard hinw (hghost.1 hfig) huse hstops
            (hstepC_fwd s_fig8 (by unfold injectPure; simp [hguard_fig8, hfig])) ih
        | some val =>
          rcases val with ⟨st', t', i', pub, m⟩
          obtain ⟨ht', hi'⟩ := hghost.2 st' t' i' pub m hfig; subst ht' hi'
          have hnot_gt : ¬ ((qep + 1) + 1 < sC.base.mir.epoch Q + 1) := by have := hsim.hep_le Q; omega
          have htriv : s_fig8.trivial 3 ⟨Q.other, sC.base.mir.epoch Q + 1, h.counter.toNat + 1⟩ = false := by
            rw [hmeta.trivial_fig8]; exact trivial_false_of_newChain_inject hsafe hsim.hcomp Q _ (Nat.le_succ _)
          let s_fig8' := { s_fig8 with win := true }
          have hinj_fig8 : injectPure lF8 3 (qep + 1) SM.Config.h1 Q c' s_fig8 = (some .rejected, s_fig8') := by
            unfold injectPure; simp only [hguard_fig8, Bool.false_eq_true, ↓reduceIte, hfig, hnot_gt, htriv, SM.Config.h1]; rfl
          cases isDel <;> {
            have hstepSim_none := evicted_stepSimCEager_of_not_stops hsim.hec (huse none) (hstops none)
              (hstepC_fwd s_fig8' hinj_fig8) (by dsimp only; rw [hs₁_mir])
            exact (p9 closeByStateCK_inr_fig8_win) q δ _ E s_R sC { sC with base := s₁ } s_fig8 s_fig8'
              false false ec ec winBefore (some .rejected) hstepSim_none rfl }
      | false =>
        cases isDel with
        | false => dsimp only [recvGuard] at hguard; simp [hsafe] at hguard
        | true =>
          have hstepC_eq : (p9 simRecvStepCGen) true Q w true (sC, s_fig8, false) =
              (some .rejected, ({ sC with base := s₁ }, s_fig8, ((lF8).receive (s_fig8.st Q) c').isSome)) := by
            rw [hstepC_base]; unfold fwdEvictCPure
            simp only [hs₁_mir, hsafe, Bool.not_false, Bool.and_self, ↓reduceIte, Bool.false_or]
          cases hfig : (lF8).receive (s_fig8.st Q) c' with
          | some _ =>
            refine (p9 closeByStateCK_inr_of_fl_step) q δ (.inl (.inl (.inr (Q, w)))) E s_R sC s_fig8 false ec winBefore
              fun z hz => ?_
            have hstep := evicted_stepSimCEager_of_not_stops hsim.hec (huse none) (hstops none)
              hstepC_eq (by dsimp only; rw [hs₁_mir])
            rw [hstep, hfig, Option.isSome_some, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
          | none =>
            rw [hfig, Option.isSome_none] at hstepC_eq
            exact closeByStateCK_evicted_reject_spkAmb hr hinv hguard hinw (hghost.1 hfig) huse hstops hstepC_eq ih

end EvictedIntra

end CryptoGames.LibsignalSM.Proofs.Refinement
