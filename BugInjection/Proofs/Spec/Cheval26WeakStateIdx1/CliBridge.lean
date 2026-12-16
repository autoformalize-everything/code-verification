/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.CliBridgePt
public import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
public import BugInjection.Proofs.Spec.Common443.CliEventBridge
public import BugInjection.Proofs.Spec.Common443.CompRX0NBSC38Hmc
public import BugInjection.Proofs.Spec.Common443.WsIdx1Decomp40
public import BugInjection.Proofs.Spec.Common443.WsIdx1Prefix81Enum
import DyLeanLemmas.DY.Actions.ProtocolEvent

/-!
# CLI Bridge Helpers for `Cheval26WeakStateIdx1`

Shared CLI event definitions, trace-swap lemmas, and `AliceDone` / `Links81Own` prefix-term
bridges used by `Cheval26WeakStateIdx1.RealBsc` and `Binary.WeakState.Nodes`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent CliEvent RunEvent EnvEvent)
open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open Symbolic.Proofs.Swarm.UA.Defs Symbolic.Proofs.Swarm.UA.ClassicalBridge Symbolic.BugInjection
open Symbolic.Swarm.CREF Symbolic.Swarm.COMPOSED.CompInv
open Symbolic.BugInjection.Proofs.Common443 Symbolic.BugInjection.Proofs.Common443.CliEventBridge
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.SpecTop
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.Wire80

def ev0 : RunEvent := { party := "alice", cmd := .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle", input := wireAt 0, coins := cliCoins0, exit := some (0, []) }
def ev1 : RunEvent := { party := "alice", cmd := .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩, input := ptAt 35, coins := rngAt 36, exit := some (0, sendAt 37) }
def ev2 : RunEvent := { party := "alice", cmd := .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩, input := ptAt 38, coins := cliCoins2, exit := some (0, wireAt 40) }
def ev3 : RunEvent := { party := "bob", cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩, input := wireAt 40, coins := rngAt 41, exit := some (0, acceptAt 42) }
def ev4 : RunEvent := { party := "alice", cmd := .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle", input := wireAt 43, coins := cliCoins4, exit := some (0, []) }
def ev5 : RunEvent := { party := "alice", cmd := .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩, input := ptAt 78, coins := rngAt 79, exit := some (0, sendAt 80) }
def ev6 : RunEvent := { party := "bob", cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩, input := wireAt 81, coins := rngAt 82, exit := some (0, acceptAt 83) }

def cliEvents : List CliEvent := [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4, .run ev5, .run ev6]
theorem cliEvents_eq : cliEvents = Witnesses.Cheval26WeakStateIdx1Cli.trace := rfl
theorem cliEvents_breakFree : BreakFree cliEvents := breakFree_map_run [ev0, ev1, ev2, ev3, ev4, ev5, ev6]

theorem memoCollisionOn_mono_prefixTerms {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {known : DY.Bytes → Prop} {tr : ExecTrace}
    {v₁ v₂ : List VisEntry} {newTerms newPts : List DY.Bytes}
    (hsub : ∀ u ∈ prefixTerms r tr v₁, u ∈ prefixTerms r tr v₂) (hpt : plaintextTerms v₂ = plaintextTerms v₁)
    (h : MemoCollisionOn interp r S g known tr v₁ newTerms newPts) :
    MemoCollisionOn interp r S g known tr v₂ newTerms newPts := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hne, hinj, h1, h2, hbytes⟩ := h
  refine ⟨x₁, hx₁, x₂, ?_, hne, hinj, by rwa [hpt], by rwa [hpt], hbytes⟩
  rcases List.mem_append.mp hx₂ with hpre | hnew
  · obtain ⟨u, hu, hxm⟩ := List.mem_flatMap.mp hpre
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨u, hsub u hu, hxm⟩)
  · exact List.mem_append_right _ hnew

theorem prefixTerms_sub_of_sendTerms_sub {r : ProtocolSetup} {tr : ExecTrace} {v₁ v₂ : List VisEntry}
    (hsend : ∀ u ∈ (v₁.filter (·.kind == .send)).flatMap (·.terms), u ∈ prefixTerms r tr v₂)
    (hpt : plaintextTerms v₂ = plaintextTerms v₁) :
    ∀ u ∈ prefixTerms r tr v₁, u ∈ prefixTerms r tr v₂ := by
  intro u hu; unfold prefixTerms principalTerms at hu
  rcases List.mem_append.mp hu with hpr | hpt_u
  · rcases List.mem_append.mp hpr with h1 | hst
    · rcases List.mem_append.mp h1 with hsnd | hsec
      · exact hsend u hsnd
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hsec))
    · exact List.mem_append_left _ (List.mem_append_right _ hst)
  · rw [← hpt] at hpt_u; exact List.mem_append_right _ hpt_u

theorem bobStartCollision_of_bobStartCollisionOn_sub {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms' : List Move}
    {tr : ExecTrace} {vis : List VisEntry} {salts : List DY.Bytes} {p : PreKeyFields} {x : PreKeyRep}
    (htr : runTraceMoves r ms' = tr) (hsalts : honestSalts r ms' = salts)
    (hsend : ∀ u ∈ (vis.filter (·.kind == .send)).flatMap (·.terms),
      u ∈ prefixTerms r (runTraceMoves r ms') (runVis r ms'))
    (hpt : plaintextTerms (runVis r ms') = plaintextTerms vis)
    (h : BobSessionStartCollidesOrImplicitRejectsOn interp r S g tr vis salts p x) :
    BobStartCollision interp r S g ms' p x := by
  subst htr; subst hsalts; have hsub := prefixTerms_sub_of_sendTerms_sub hsend hpt
  unfold BobStartCollision BobSessionStartCollidesOrImplicitRejects
  unfold BobSessionStartCollidesOrImplicitRejectsOn at h; dsimp only at h ⊢
  rcases h with hkm | h
  · exact Or.inl hkm
  · right
    cases hP : DY.Libsignal.TripleRatchet.parseTrSignalMsg x.msg with
    | none => rw [hP] at h; exact memoCollisionOn_mono_prefixTerms hsub hpt h
    | some msg => rw [hP] at h; exact h.imp (memoCollisionOn_mono_prefixTerms hsub hpt) id

theorem received_two_length_le (tr : ExecTrace) (e c : Nat) : (received tr [e, c]).length ≤ 2 := by
  unfold received; exact List.length_filterMap_le _ [e, c]

attribute [local irreducible] Symbolic.BugInjection.hexBytes

theorem wireAt_40_head_ne_whisper : (wireAt 40).head? ≠ some DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag :=
  recvAt_head_ne_whisper (Or.inl rfl)

theorem wireAt_81_head_ne_whisper : (wireAt 81).head? ≠ some DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag :=
  recvAt_head_ne_whisper (Or.inr rfl)

theorem runTraceMoves_encrypt_swap {r : Records} {P Q : List Move} {me : Participant}
    {s cl pq : Nat} {w₁ w₂ : Option (Nat × Nat)} :
    runTraceMoves r (P ++ .encrypt me s cl pq w₂ :: Q) = runTraceMoves r (P ++ .encrypt me s cl pq w₁ :: Q) := by
  have hk : (P ++ Move.encrypt me s cl pq w₁ :: Q)[P.length]? = some (.encrypt me s cl pq w₁) := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have hset : (P ++ Move.encrypt me s cl pq w₁ :: Q).set P.length (.encrypt me s cl pq w₂) =
      P ++ Move.encrypt me s cl pq w₂ :: Q := by
    rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]; rfl
  rw [← hset]; exact WsIdx1DecompSwap.runTrace_set_wrap hk

theorem honestKeysFrom_encrypt_swap :
    ∀ (P : List Move) (tr : ExecTrace) (Q : List Move) (me : Participant) (s cl pq : Nat) (w₁ w₂ : Option (Nat × Nat)),
      honestKeysFrom tr (P ++ .encrypt me s cl pq w₂ :: Q) = honestKeysFrom tr (P ++ .encrypt me s cl pq w₁ :: Q)
  | [], _, _, _, _, _, _, _, _ => rfl
  | m :: P, tr, Q, me, s, cl, pq, w₁, w₂ => by
    simp only [List.cons_append, honestKeysFrom]
    rw [honestKeysFrom_encrypt_swap P (m.next tr) Q me s cl pq w₁ w₂]

theorem honestSalts_encrypt_swap {r : Records} {P Q : List Move} {me : Participant}
    {s cl pq : Nat} {w₁ w₂ : Option (Nat × Nat)} :
    honestSalts r (P ++ .encrypt me s cl pq w₂ :: Q) = honestSalts r (P ++ .encrypt me s cl pq w₁ :: Q) := by
  unfold honestSalts; congr 1; exact honestKeysFrom_encrypt_swap P (r.setupMove.next Trace.nil) Q me s cl pq w₁ w₂

theorem encSend_filter_pt (tr tr' : ExecTrace) (w : Option (Nat × Nat)) :
    (encSend tr tr' w).filter (·.kind == .pt) = [] := by
  unfold encSend; cases lastSent tr tr' <;> cases w <;> rfl

theorem encrypt_vis_filter_pt_wrap (tr : ExecTrace) (me : Participant) (s cl pq : Nat) (w₁ w₂ : Option (Nat × Nat)) :
    ((Move.encrypt me s cl pq w₂).vis tr).filter (·.kind == .pt) =
      ((Move.encrypt me s cl pq w₁).vis tr).filter (·.kind == .pt) := by
  simp only [Move.vis, WsIdx1DecompSwap.encrypt_next_eq_wrap tr me s cl pq w₂ w₁,
    encVis, ↓reduceIte, List.filter_append, encSend_filter_pt]

theorem runMoves_snd_filter_pt_encrypt_swap :
    ∀ (P : List Move) (tr : ExecTrace) (Q : List Move) (me : Participant) (s cl pq : Nat) (w₁ w₂ : Option (Nat × Nat)),
      ((runMoves (P ++ .encrypt me s cl pq w₂ :: Q) tr).2).filter (·.kind == .pt) =
        ((runMoves (P ++ .encrypt me s cl pq w₁ :: Q) tr).2).filter (·.kind == .pt)
  | [], tr, Q, me, s, cl, pq, w₁, w₂ => by
    simp only [List.nil_append, runMoves, WsIdx1DecompSwap.encrypt_next_eq_wrap tr me s cl pq w₂ w₁,
      List.filter_append, encrypt_vis_filter_pt_wrap tr me s cl pq w₁ w₂]
  | m :: P, tr, Q, me, s, cl, pq, w₁, w₂ => by
    simp only [List.cons_append, runMoves, List.filter_append]
    rw [runMoves_snd_filter_pt_encrypt_swap P (m.next tr) Q me s cl pq w₁ w₂]

theorem plaintextTerms_runVis_encrypt_swap {r : Records} {P Q : List Move} {me : Participant}
    {s cl pq : Nat} {w₁ w₂ : Option (Nat × Nat)} :
    plaintextTerms (runVis r (P ++ .encrypt me s cl pq w₂ :: Q)) =
      plaintextTerms (runVis r (P ++ .encrypt me s cl pq w₁ :: Q)) := by
  unfold plaintextTerms runVis; simp only [runMoves, List.filter_append]
  rw [runMoves_snd_filter_pt_encrypt_swap P (r.setupMove.next Trace.nil) Q me s cl pq w₁ w₂]

open DY.Libsignal.TripleRatchet (parseTrSignalMsg)

theorem list_eq_seven_splits {α : Type} {a0 a1 a2 a3 a4 a5 a6 x : α} {xs ys : List α}
    (h : [a0, a1, a2, a3, a4, a5, a6] = xs ++ x :: ys) :
    (xs = [] ∧ x = a0 ∧ ys = [a1, a2, a3, a4, a5, a6]) ∨
    (xs = [a0] ∧ x = a1 ∧ ys = [a2, a3, a4, a5, a6]) ∨
    (xs = [a0, a1] ∧ x = a2 ∧ ys = [a3, a4, a5, a6]) ∨
    (xs = [a0, a1, a2] ∧ x = a3 ∧ ys = [a4, a5, a6]) ∨
    (xs = [a0, a1, a2, a3] ∧ x = a4 ∧ ys = [a5, a6]) ∨
    (xs = [a0, a1, a2, a3, a4] ∧ x = a5 ∧ ys = [a6]) ∨
    (xs = [a0, a1, a2, a3, a4, a5] ∧ x = a6 ∧ ys = []) := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, xs⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact Or.inl ⟨rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))))

theorem callsOf_cliEvents : callsOf cliEvents =
    [("alice", true), ("alice", true), ("alice", true), ("bob", true),
     ("alice", true), ("alice", true), ("bob", true)] := rfl

set_option linter.unnecessarySeqFocus false in
theorem schedFits_cliEvents : SchedFits (callsOf cliEvents)
    Witnesses.Cheval26WeakStateIdx1.who Witnesses.Cheval26WeakStateIdx1.ok := by
  rw [callsOf_cliEvents]; refine ⟨by decide, fun k p b hget => ?_⟩
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp at hget <;> obtain ⟨rfl, rfl⟩ := hget <;> rfl

theorem invisible_prefix_eq_of_party_local :
    ∀ {pre₁ pre₂ rest₁ rest₂ : List Step} {s₁ s₂ : Step},
      (∀ x ∈ pre₁, x.cls = .invisible) → (∀ x ∈ pre₂, x.cls = .invisible) →
      s₁.cls ≠ .invisible → s₂.cls ≠ .invisible →
      pre₁ ++ s₁ :: rest₁ = pre₂ ++ s₂ :: rest₂ → pre₁ = pre₂ ∧ s₁ = s₂ ∧ rest₁ = rest₂
  | [], [], _, _, _, _, _, _, _, _, h => ⟨rfl, (List.cons.inj h).1, (List.cons.inj h).2⟩
  | x :: _, [], _, _, _, _, h₁, _, _, hs₂, h => False.elim (hs₂ ((List.cons.inj h).1 ▸ h₁ x List.mem_cons_self))
  | [], y :: _, _, _, _, _, _, h₂, hs₁, _, h => False.elim (hs₁ ((List.cons.inj h).1.symm ▸ h₂ y List.mem_cons_self))
  | x :: pre₁, _ :: _, _, _, _, _, h₁, h₂, hs₁, hs₂, h => by
    obtain ⟨rfl, htail⟩ := List.cons.inj h
    obtain ⟨hp, hs, hr⟩ := invisible_prefix_eq_of_party_local
      (fun z hz => h₁ z (List.mem_cons_of_mem _ hz)) (fun z hz => h₂ z (List.mem_cons_of_mem _ hz)) hs₁ hs₂ htail
    exact ⟨congrArg (x :: ·) hp, hs, hr⟩

theorem runSteps_append_local (pre ss : List Step) (tr : ExecTrace) :
    runSteps (pre ++ ss) tr = runSteps ss (runSteps pre tr) := by
  induction pre generalizing tr with | nil => rfl | cons s pre ih => exact ih (s.next tr)

theorem stepsWF_of_append_local : ∀ {a b : List Step} {tr : ExecTrace}, StepsWF (a ++ b) tr → StepsWF a tr
  | [], _, _, _ => trivial
  | _ :: _, _, _, h => ⟨h.1, h.2.1, stepsWF_of_append_local h.2.2⟩

theorem stepsStateFaithful_of_append_local {r : ProtocolSetup} {a b : List Step}
    (h : StepsStateFaithful r (a ++ b)) : StepsStateFaithful r a := by
  intro i j si sj p k bb hij hi hj hload hok hload'
  have hilt : i < a.length := (List.getElem?_eq_some_iff.mp hi).1
  have hjlt : j < a.length := (List.getElem?_eq_some_iff.mp hj).1
  refine h i j si sj p k bb hij (by rw [List.getElem?_append_left hilt]; exact hi)
    (by rw [List.getElem?_append_left hjlt]; exact hj) hload ?_ hload'
  rw [List.take_append_of_le_length (Nat.le_of_lt hilt)]; exact hok

theorem modelRunWF_of_append_local {r : ProtocolSetup} {a b : List Step}
    (h : ModelRunWF r (a ++ b)) : ModelRunWF r a :=
  ⟨h.1, h.2.1, stepsWF_of_append_local h.2.2.1, stepsStateFaithful_of_append_local h.2.2.2⟩

theorem matchesEventsClassical_prepend_invisible_local {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {pre : List Step}
    (hinv : ∀ x ∈ pre, x.cls = .invisible) :
    ∀ {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry},
      MatchesEventsClassicalAt interp r S g initIds (runSteps pre tr) ss evs vis →
      MatchesEventsClassicalAt interp r S g initIds tr (pre ++ ss) evs vis
  | _, _, _, _, _, .nil h => .nil fun x hx => (List.mem_append.mp hx).elim (hinv x) (h x)
  | _, _, _, _, _, .run1 (pre := pre') hp hrm hrest => by
    have hp' : ∀ x ∈ pre ++ pre', x.cls = .invisible := fun x hx => (List.mem_append.mp hx).elim (hinv x) (hp x)
    rw [← runSteps_append_local] at hrm hrest; simpa [List.append_assoc] using MatchesEventsClassicalAt.run1 hp' hrm hrest
  | _, _, _, _, _, .run0 (pre := pre') hp hrej hrest => by
    have hp' : ∀ x ∈ pre ++ pre', x.cls = .invisible := fun x hx => (List.mem_append.mp hx).elim (hinv x) (hp x)
    rw [← runSteps_append_local] at hrest; simpa [List.append_assoc] using MatchesEventsClassicalAt.run0 hp' hrej hrest
  | _, _, _, _, _, .env (pre := pre') hp hem hrest => by
    have hp' : ∀ x ∈ pre ++ pre', x.cls = .invisible := fun x hx => (List.mem_append.mp hx).elim (hinv x) (hp x)
    rw [← runSteps_append_local] at hem hrest; simpa [List.append_assoc] using MatchesEventsClassicalAt.env hp' hem hrest

theorem matchesEventsClassical_split_party_sub {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ (evs₁ : List CliEvent) {initIds : Option BundlePreKeyIds} {tr₀ : ExecTrace} {ss₁ : List Step} {vis₁ : List VisEntry}
      {m : Step} {ss₂ : List Step} {ev : RunEvent} {evs₂ : List CliEvent} {vis : List VisEntry} {out : HwBytes},
      MatchesEventsClassicalAt interp r S g initIds tr₀ ss₁ evs₁ vis₁ → m.cls = .party → ev.exit = some (0, out) →
      MatchesEventsClassicalAt interp r S g initIds tr₀ (ss₁ ++ m :: ss₂) (evs₁ ++ .run ev :: evs₂) vis →
      (∀ ve ∈ vis₁, ve ∈ vis) ∧ ∃ v ids, RunMatches interp r S g (runSteps ss₁ tr₀) m ev v ids
  | [], _, _, ss₁, _, m, ss₂, _, _, _, out, .nil hinv₁, hm_cls, hexit, hme => by
    simp only [List.nil_append] at hme; generalize hss : ss₁ ++ m :: ss₂ = ss_tot at hme
    cases hme with
    | run0 _ hrej => exact False.elim (hrej out hexit)
    | @run1 _ _ pre₂ s _ _ _ v _ hinv₂ hrm _ =>
      have hm_ne : m.cls ≠ .invisible := by rw [hm_cls]; decide
      have hs_ne : s.cls ≠ .invisible := by rw [hrm.1]; decide
      obtain ⟨rfl, rfl, rfl⟩ := invisible_prefix_eq_of_party_local hinv₁ hinv₂ hm_ne hs_ne (by simpa [List.append_assoc] using hss)
      exact ⟨(fun _ h => nomatch h), v, _, hrm⟩
  | _ :: evs₁, _, _, ss₁, _, m, ss₂, _, _, _, out, hme₁, hm_cls, hexit, hme => by
    simp only [List.cons_append] at hme; generalize hss : ss₁ ++ m :: ss₂ = ss_tot at hme
    cases hme₁ with
    | @run0 _ _ _ _ _ _ _ hinv₁ hrej₁ hme_rem₁ =>
      cases hme with
      | run1 _ hrm₂ _ => obtain ⟨out₀, hexit₀⟩ := hrm₂.2.2.2.2.2.1; exact False.elim (hrej₁ out₀ hexit₀)
      | @run0 _ _ _ _ _ _ _ hinv₂ _ hme_rem₂ =>
        have h₁ := matchesEventsClassical_prepend_invisible_local hinv₁ hme_rem₁
        have h₂ := matchesEventsClassical_prepend_invisible_local hinv₂ hme_rem₂
        rw [← hss] at h₂; exact matchesEventsClassical_split_party_sub evs₁ h₁ hm_cls hexit h₂
    | @run1 _ _ _ s₁ _ _ _ v₁ vs₁ hinv₁ hrm₁ hme_rem₁ =>
      cases hme with
      | run0 _ hrej₂ _ => obtain ⟨out₀, hexit₀⟩ := hrm₁.2.2.2.2.2.1; exact False.elim (hrej₂ out₀ hexit₀)
      | @run1 _ _ _ s₂ _ _ _ v₂ vs₂ hinv₂ hrm₂ hme_rem₂ =>
        have hs₁_ne : s₁.cls ≠ .invisible := by rw [hrm₁.1]; decide
        have hs₂_ne : s₂.cls ≠ .invisible := by rw [hrm₂.1]; decide
        obtain ⟨rfl, rfl, rfl⟩ := invisible_prefix_eq_of_party_local hinv₁ hinv₂ hs₁_ne hs₂_ne (by simpa [List.append_assoc] using hss)
        have hv_eq : v₁ = v₂ := hrm₁.2.2.2.2.2.2.1.trans hrm₂.2.2.2.2.2.2.1.symm
        subst hv_eq; rw [runSteps_append_local, runSteps]
        obtain ⟨hsub, hrm_out⟩ := matchesEventsClassical_split_party_sub evs₁ hme_rem₁ hm_cls hexit hme_rem₂
        exact ⟨fun ve hve => (List.mem_append.mp hve).elim (List.mem_append_left _) (fun h => List.mem_append_right _ (hsub ve h)), hrm_out⟩
    | @env _ _ _ s₁ _ ev₀ _ v₁ vs₁ hinv₁ hem₁ hme_rem₁ =>
      cases hme with
      | @env _ _ _ s₂ _ _ _ v₂ vs₂ hinv₂ hem₂ hme_rem₂ =>
        have hs₁_ne : s₁.cls ≠ .invisible := by
          have hcls : s₁.cls = .env := by cases ev₀ <;> first | exact False.elim hem₁ | exact hem₁.1
          rw [hcls]; decide
        have hs₂_ne : s₂.cls ≠ .invisible := by
          have hcls : s₂.cls = .env := by cases ev₀ <;> first | exact False.elim hem₂ | exact hem₂.1
          rw [hcls]; decide
        obtain ⟨rfl, rfl, rfl⟩ := invisible_prefix_eq_of_party_local hinv₁ hinv₂ hs₁_ne hs₂_ne (by simpa [List.append_assoc] using hss)
        have hv_eq : v₁ = v₂ := by cases ev₀ <;> first | exact False.elim hem₁ | exact hem₁.2.2.2.1.trans hem₂.2.2.2.1.symm
        subst hv_eq; rw [runSteps_append_local, runSteps]
        obtain ⟨hsub, hrm_out⟩ := matchesEventsClassical_split_party_sub evs₁ hme_rem₁ hm_cls hexit hme_rem₂
        exact ⟨fun ve hve => (List.mem_append.mp hve).elim (List.mem_append_left _) (fun h => List.mem_append_right _ (hsub ve h)), hrm_out⟩

theorem step_le_next_local (s : Step) (tr : ExecTrace) : tr ≤ s.next tr :=
  ((reachability.step s.toInput).2.run tr).2.property

theorem runSteps_le_local : ∀ (ss : List Step) (tr : ExecTrace), tr ≤ runSteps ss tr
  | [], tr => DY.Trace.le_refl tr
  | s :: ss, tr => DY.Trace.le_trans _ _ _ (step_le_next_local s tr) (runSteps_le_local ss (s.next tr))

theorem matchesEventsClassical_nil_vis_local {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {initIds : Option BundlePreKeyIds}
    {tr : ExecTrace} {ss : List Step} {vis : List VisEntry}
    (h : MatchesEventsClassicalAt interp r S g initIds tr ss [] vis) : vis = [] := by cases h; rfl

theorem matchesEventsClassical_run_exit0_inv_local {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {initIds : Option BundlePreKeyIds}
    {tr : ExecTrace} {ss : List Step}
    {ev : RunEvent} {evs : List CliEvent} {vis : List VisEntry} {out : HwBytes}
    (hexit : ev.exit = some (0, out)) (h : MatchesEventsClassicalAt interp r S g initIds tr ss (.run ev :: evs) vis) :
    ∃ pre s ss' v vs, ss = pre ++ s :: ss' ∧ vis = v ++ vs ∧
      RunMatches interp r S g (runSteps pre tr) s ev v initIds ∧
      MatchesEventsClassicalAt interp r S g (nextBundleIds initIds ev) (s.next (runSteps pre tr)) ss' evs vs := by
  cases h with
  | run0 _ hrej _ => exact False.elim (hrej out hexit)
  | run1 _ hrm hmev => exact ⟨_, _, _, _, _, rfl, rfl, hrm, hmev⟩

open Symbolic.Swarm.COMPOSED.CompTrace in
theorem exists_aliceDone_of_pendingPreKey_local {tr₀ tr : ExecTrace} {stateIdx : Nat}
    {ek ct : DY.Bytes} (hle : tr₀ ≤ tr) (hppk : pendingPreKey tr₀ stateIdx = some (ek, ct)) :
    ∃ d a b ikA ikB spk pqpk opk keys,
      tr.EventLoggedAt (DY.Libsignal.PQXDH.PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) d := by
  unfold pendingPreKey DY.ExecTrace.getLocalStateAt at hppk
  cases hat_st : (tr₀.at? stateIdx :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState))) with
  | none => rw [hat_st] at hppk; cases hppk
  | some e =>
    rw [hat_st] at hppk
    dsimp only [Option.map, Option.bind] at hppk
    split at hppk
    · cases hppk
    · rw [List.findSome?_eq_some_iff] at hppk
      obtain ⟨_, ev, _, heq_evs, hmatch, _⟩ := hppk
      have hev_mem : ev ∈ DY.Libsignal.Composed.Refinement.sessionHandshakeEvents tr₀
          (e.st.state.sessionInfo e.st.participant) := by
        rw [heq_evs]; simp
      unfold DY.Libsignal.Composed.Refinement.sessionHandshakeEvents at hev_mem
      obtain ⟨i, _, hev⟩ := List.mem_filterMap.mp hev_mem
      (split at hev <;> try simp at hev); rename_i s d hcev; obtain ⟨_, hev⟩ := hev
      cases ev <;> simp at hmatch
      rename_i a b ikA ikB spk pqpk opk ek' ct' keys; obtain ⟨rfl, rfl⟩ := hmatch
      have hat₀ : (tr₀.at? d : Option PQXDHEntry) =
          some ⟨.AliceDone a b ikA ikB spk pqpk opk ek' ct' keys⟩ := by
        rw [DY.Trace.getEventAt_eq_1] at hev
        rcases hat : (tr₀.at? d : Option PQXDHEntry) with _ | ⟨ev'⟩ <;> rw [hat] at hev
        · cases hev
        · injection hev with hev'; rw [← hev']
      exact ⟨d, a, b, ikA, ikB, spk, pqpk, opk, keys,
        (Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.eventLoggedAt_iff_at?
          DY.Libsignal.PQXDH.PQXDHEvent _ _ _).mpr (at?_le_some hle hat₀)⟩

theorem runWrapped_ev1 : runWrapped ev1 = true := by
  unfold runWrapped ev1; dsimp only; rw [PtPrefixInv38.sendAt37_eq_fast, PtPrefixInv38.wire37Fast_head?]; rfl
theorem runWrapped_ev2 : runWrapped ev2 = true := by unfold runWrapped ev2; dsimp only; rw [wireAt40_head?]; rfl
theorem runWrapped_ev5 : runWrapped ev5 = true := by unfold runWrapped ev5; dsimp only; rw [sendAt80_head?]; rfl

open Symbolic.BugInjection.Proofs.Common443.CompRVariantFree38
  Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc
  Symbolic.BugInjection.Proofs.Common443.WsIdx1Prefix81EnumDefs in
theorem filter_send_aliceStart_nil (tr : ExecTrace) (a b : Participant) (ik spk : Nat)
    (hb : DY.Libsignal.PQXDH.BundleHandles) (sh : Nat) :
    ((Move.aliceStart a b ik spk hb sh).vis tr).filter (·.kind == .send) = [] := by
  rw [aliceStart_vis_eq, List.filter_eq_nil_iff]; intro v hv; simp only [beq_iff_eq]
  rcases xpl_aliceVis_kind (List.mem_of_mem_take hv) with hk | hk <;> (rw [hk]; decide)
open Symbolic.BugInjection.Proofs.Common443.WsIdx1Prefix81EnumDefs in
theorem filter_send_bobStart_nil (tr : ExecTrace) (b a : Participant)
    (kh : DY.Libsignal.PQXDH.BobKeyHandles) (regIdxA : Nat)
    (mh : DY.Libsignal.PQXDH.PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) (sh : Nat) :
    ((Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx sh).vis tr).filter (·.kind == .send) = [] := by
  rw [WsIdx1Prefix81Enum.bobStart_vis_eq, List.filter_eq_nil_iff]; intro v hv; simp only [beq_iff_eq]
  rcases xpl_bobVis_kind (List.mem_of_mem_take hv) with hk | hk | hk <;> (rw [hk]; decide)
open Symbolic.BugInjection.Proofs.Common443.CompRVariantFree38
  Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc in
theorem filter_send_encrypt_encNextTr {tr : ExecTrace} {me : Participant} {sIdx : Nat}
    {stA : DY.Libsignal.TripleRatchet.TRState} {cl pq e c : Nat}
    (hm : (Move.encrypt me sIdx cl pq (some (e, c))).next tr = encNextTr tr me sIdx stA cl pq) :
    ((Move.encrypt me sIdx cl pq (some (e, c))).vis tr).filter (·.kind == .send) =
      [⟨.send, received tr [e, c] ++ [encOut tr stA cl pq], .preKeySend, none⟩] := by
  rw [encrypt_vis_eq, hm]; unfold encVis
  have hdr : (encDraws (newRandoms tr (encNextTr tr me sIdx stA cl pq))).filter (·.kind == .send) = [] := by
    rw [List.filter_eq_nil_iff]; intro v hv; simp only [beq_iff_eq]
    rcases mem_encDraws_encNextTr hv with rfl | rfl <;> intro h <;> cases h
  simp only [↓reduceIte, List.filter_append, hdr, List.nil_append]; unfold encSend; rw [lastSent_encNextTr]; rfl

open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixInv78a (bobStartTr bobStartSkipTr bobStartPreSkipTr bobOutOf at?_append_other_eq' at?_append_same_eq' at?_other_logSkippedKeys) in
theorem eventLoggedAt_aliceDone_bobStartTr {tr : ExecTrace} {b a : Participant}
    {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat} {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (w : CompSetupSecrecy.BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx) {a' b' : Participant} {ikA ikB spk pqpk : DY.Bytes}
    {opk : Option DY.Bytes} {ek ct : DY.Bytes} {keys : DY.Libsignal.PQXDH.HandshakeKeys} {j : Nat}
    (h : (bobStartTr tr b a w).EventLoggedAt (DY.Libsignal.PQXDH.PQXDHEvent.AliceDone a' b' ikA ikB spk pqpk opk ek ct keys) j) :
    tr.EventLoggedAt (DY.Libsignal.PQXDH.PQXDHEvent.AliceDone a' b' ikA ikB spk pqpk opk ek ct keys) j := by
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.eventLoggedAt_eq_at? (E := DY.Libsignal.PQXDH.PQXDHEvent)] at h ⊢
  unfold PtPrefixInv78a.bobStartTr PtPrefixInv78a.bobStartSkipTr PtPrefixInv78a.bobStartPreSkipTr PtPrefixInv78a.bobOutOf at h; dsimp only at h
  rw [at?_append_other_eq' _ (Symbolic.Swarm.COMPOSED.CompTrace.TRStE _ _) rfl,
      at?_append_other_eq' _ (Symbolic.Swarm.COMPOSED.CompTrace.TREvE _) rfl,
      at?_append_other_eq' _ (Symbolic.Swarm.COMPOSED.CompTrace.TREvE _) rfl,
      at?_other_logSkippedKeys (fun _ => rfl),
      at?_append_other_eq' _ (Symbolic.Swarm.COMPOSED.CompTrace.CEvE _) rfl,
      at?_append_other_eq' _ (Symbolic.Swarm.COMPOSED.CompTrace.TREvE _) rfl,
      at?_append_other_eq' _ (Symbolic.Swarm.COMPOSED.CompTrace.TREvE _) rfl] at h
  cases hopk : w.opk <;> simp only [hopk, Option.map] at h
  · rw [at?_append_same_eq', at?_append_other_eq' _ (Symbolic.Swarm.CREF.TR.NetE _) rfl,
        at?_append_other_eq' _ (Symbolic.Swarm.CREF.TR.RndE _) rfl] at h
    split_ifs at h <;> first | exact h | nomatch h
  · rw [at?_append_same_eq', at?_append_same_eq', at?_append_other_eq' _ (Symbolic.Swarm.CREF.TR.NetE _) rfl,
        at?_append_other_eq' _ (Symbolic.Swarm.CREF.TR.RndE _) rfl] at h
    split_ifs at h <;> first | exact h | nomatch h

open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvStruct Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice
  Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc Symbolic.BugInjection.Proofs.Common443.CompPrefixInvBundle
  Symbolic.BugInjection.Proofs.Common443.CompRVariantFree38 Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixInv78a in
theorem aliceDone_split81_pin {r : Records} {pre₀ mid₁ mid₂ mid₃ mid₄ mid₅ post₅ : List Move}
    {m₁ m₂ m₃ m₄ m₅ : Move} {tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ : ExecTrace} {a₀ b₀ b_bob a_bob : Participant}
    {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regIdxA : Nat} {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    {w_bob : CompSetupSecrecy.BobStartOk tr_bob b_bob a_bob kh regIdxA mh pqIdx spqrMsgIdx}
    {o₁ o₂ : DY.Libsignal.PQXDH.AliceHandshakeOut} {me₁ me₂ me₅ : Participant}
    {s₁ cl₁ pq₁ s₂ cl₂ pq₂ s₅ cl₅ pq₅ : Nat} {stA₁ stA₁' stA₂ : DY.Libsignal.TripleRatchet.TRState}
    {a' b' : Participant} {ikA ikB spk pqpk : DY.Bytes} {opk : Option DY.Bytes}
    {ek ct : DY.Bytes} {keys : DY.Libsignal.PQXDH.HandshakeKeys} {j : Nat}
    (hNe : r.alice ≠ r.bob) (htr₁ : tr₁ = (runMoves pre₀ (setupTrace r)).1) (hpre₀ : MovesFrom InvisibleNoEffect (setupTrace r) pre₀)
    (htr₂ : tr₂ = (runMoves mid₁ (iniAliceStartTr tr₁ a₀ b₀ o₁)).1) (hmid₁ : MovesFrom InvisibleNoEffect (iniAliceStartTr tr₁ a₀ b₀ o₁) mid₁)
    (hm₁ : m₁.next tr₂ = encNextTr tr₂ me₁ s₁ stA₁ cl₁ pq₁)
    (htr₃ : tr₃ = (runMoves mid₂ (m₁.next tr₂)).1) (hmid₂ : MovesFrom InvisibleNoEffect (m₁.next tr₂) mid₂)
    (hm₂ : m₂.next tr₃ = encNextTr tr₃ me₂ s₂ stA₁' cl₂ pq₂)
    (htr_bob : tr_bob = (runMoves mid₃ (m₂.next tr₃)).1) (hmid₃ : MovesFrom InvisibleNoEffect (m₂.next tr₃) mid₃)
    (hm₃ : m₃.next tr_bob = bobStartTr tr_bob b_bob a_bob w_bob)
    (htr₄ : tr₄ = (runMoves mid₄ (m₃.next tr_bob)).1) (hmid₄ : MovesFrom InvisibleNoEffect (m₃.next tr_bob) mid₄)
    (hm₄ : m₄.next tr₄ = iniAliceStartTr tr₄ a₀ b₀ o₂)
    (htr₅ : tr₅ = (runMoves mid₅ (m₄.next tr₄)).1) (hmid₅ : MovesFrom InvisibleNoEffect (m₄.next tr₄) mid₅)
    (hm₅ : m₅.next tr₅ = encNextTr tr₅ me₅ s₅ stA₂ cl₅ pq₅) (hpost₅ : MovesFrom InvisibleNoEffect (m₅.next tr₅) post₅)
    (hEv : ((runMoves post₅ (m₅.next tr₅)).1).EventLoggedAt
      (DY.Libsignal.PQXDH.PQXDHEvent.AliceDone a' b' ikA ikB spk pqpk opk ek ct keys) j) :
    (ek = o₁.ek ∧ ct = o₁.ct) ∨ (ek = o₂.ek ∧ ct = o₂.ct) := by
  rw [eventLoggedAt_of_movesFrom_invisibleNoEffect hpost₅, hm₅] at hEv
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.eventLoggedAt_eq_at? (E := DY.Libsignal.PQXDH.PQXDHEvent),
      WsIdx1Prefix81Enum.at?_pqEv_encNextTr,
      ← Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.eventLoggedAt_eq_at? (E := DY.Libsignal.PQXDH.PQXDHEvent)] at hEv
  rw [htr₅, eventLoggedAt_of_movesFrom_invisibleNoEffect hmid₅, hm₄] at hEv
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.eventLoggedAt_eq_at? (E := DY.Libsignal.PQXDH.PQXDHEvent),
      WsIdx1Prefix81Enum.at?_pqEv_iniAliceStartTr] at hEv
  split at hEv
  · cases hEv; exact Or.inr ⟨rfl, rfl⟩
  · rw [← Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.eventLoggedAt_eq_at? (E := DY.Libsignal.PQXDH.PQXDHEvent),
        htr₄, eventLoggedAt_of_movesFrom_invisibleNoEffect hmid₄, hm₃] at hEv
    obtain ⟨_, _, _, _, _, _, _, _, rfl, rfl, _⟩ :=
      WsIdx1Prefix81Enum.aliceDone_tr_bob_pin hNe htr₁ hpre₀ htr₂ hmid₁ hm₁ htr₃ hmid₂ hm₂ htr_bob hmid₃
        (eventLoggedAt_aliceDone_bobStartTr w_bob hEv)
    exact Or.inl ⟨rfl, rfl⟩

private theorem eq_take_append_cons_drop_local :
    ∀ (ms : List Move) (k : Nat) {m : Move}, ms[k]? = some m → ms = ms.take k ++ m :: ms.drop (k + 1)
  | [], _, _, h => by simp at h
  | x :: xs, 0, _, h => by simp at h; subst h; rfl
  | x :: xs, k + 1, _, h => congrArg (x :: ·) (eq_take_append_cons_drop_local xs k h)

open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvStruct in
private theorem runTrace_eq_of_getElem?_local {r : Records} {ms : List Move} {k : Nat} {m : Move}
    {tr_k : ExecTrace} (htr_k : runTraceMoves r (ms.take k) = tr_k) (hget : ms[k]? = some m) :
    runTraceMoves r ms = (runMoves (ms.drop (k + 1)) (m.next tr_k)).1 := by
  conv => lhs; rw [eq_take_append_cons_drop_local ms k hget]
  rw [xpl_runTrace_eq, runMoves_append_fst, ← xpl_runTrace_eq, htr_k, runMoves_cons_fst]

private theorem next_le_runTrace_of_getElem?_local {r : Records} {ms : List Move} {k : Nat} {m : Move}
    {tr_k : ExecTrace} (htr_k : runTraceMoves r (ms.take k) = tr_k) (hget : ms[k]? = some m) :
    m.next tr_k ≤ runTraceMoves r ms := by
  rw [runTrace_eq_of_getElem?_local htr_k hget]
  exact CompPrefixInvEnc.runMoves_le (ms.drop (k + 1)) (m.next tr_k)

open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvStruct in
private theorem mem_runVis_of_getElem?_local {r : Records} {ms : List Move} {k : Nat} {m : Move}
    {tr_k : ExecTrace} (htr_k : runTraceMoves r (ms.take k) = tr_k) (hget : ms[k]? = some m)
    {v : VisEntry} (hv : v ∈ m.vis tr_k) : v ∈ runVis r ms := by
  change v ∈ r.setupMove.vis Trace.nil ++ (runMoves ms (setupTrace r)).2
  rw [eq_take_append_cons_drop_local ms k hget, runMoves_append_snd, ← xpl_runTrace_eq, htr_k]
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hv))

private theorem received_own_wrap_eq_local {tr₁ tr_k : ExecTrace} {a b : Participant}
    {o : DY.Libsignal.PQXDH.AliceHandshakeOut} (hle : CompPrefixInvAlice.iniAliceStartTr tr₁ a b o ≤ tr_k) :
    received tr_k [tr₁.length + 3, tr₁.length + 4] = [o.ek, o.ct] := by
  simp only [received, List.filterMap_cons, List.filterMap_nil,
    CompPrefixInvAlice.getMessageSentAt_of_netMsgAt (XplSteps.xat?_le_some hle (CompPrefixInvAlice.netMsgAt_ek_iniAliceStartTr tr₁ a b o)),
    CompPrefixInvAlice.getMessageSentAt_of_netMsgAt (XplSteps.xat?_le_some hle (CompPrefixInvAlice.netMsgAt_ct_iniAliceStartTr tr₁ a b o))]

private theorem next_le_runTrace_take_of_lt_local {r : Records} {ms : List Move} {k₁ k₂ : Nat}
    {m : Move} {tr₁ tr₂ : ExecTrace} (hk : k₁ < k₂) (htr₁ : runTraceMoves r (ms.take k₁) = tr₁)
    (hget₁ : ms[k₁]? = some m) (htr₂ : runTraceMoves r (ms.take k₂) = tr₂) : m.next tr₁ ≤ tr₂ := by
  rw [← htr₂]
  refine next_le_runTrace_of_getElem?_local ?_ (by rw [List.getElem?_take_of_lt hk]; exact hget₁)
  rwa [List.take_take, Nat.min_eq_left (Nat.le_of_lt hk)]

private theorem wrap_terms_mem_prefixTerms_of_getElem?_local {r : Records} {ms : List Move} {k : Nat}
    {tr_k : ExecTrace} {me : Participant} {sIdx cl pq e c : Nat} {stA : DY.Libsignal.TripleRatchet.TRState}
    (htr_k : runTraceMoves r (ms.take k) = tr_k) (hget : ms[k]? = some (Move.encrypt me sIdx cl pq (some (e, c))))
    (henc : (Move.encrypt me sIdx cl pq (some (e, c))).next tr_k = CompPrefixInvEnc.encNextTr tr_k me sIdx stA cl pq)
    {u : DY.Bytes} (hu : u ∈ received tr_k [e, c]) : u ∈ prefixTerms r (runTraceMoves r ms) (runVis r ms) := by
  refine CompRX0NBSC38Hmc.mem_prefixTerms_of_send_vis
    (v := ⟨.send, received tr_k [e, c] ++ [CompPrefixInvEnc.encOut tr_k stA cl pq], .preKeySend, none⟩)
    (mem_runVis_of_getElem?_local htr_k hget ?_) rfl (List.mem_append_left _ hu)
  rw [CompRX0NBSC38Parts.encrypt_vis_eq, henc]
  exact List.mem_append_right _ (by unfold encSend; rw [CompPrefixInvEnc.lastSent_encNextTr]; exact List.mem_singleton_self _)

open Symbolic.BugInjection.Proofs.Common443.WsIdx1PrefDefs in
theorem ek_ct_mem_prefixTerms_of_links40Own {r : Records} {ms' : List Move}
    {tr₁ tr₂ tr₃ : ExecTrace} {cl₁ cl₂ : Nat} (hown : Links40Own r ms' tr₁ tr₂ tr₃ cl₁ cl₂) :
    let o₁ := CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
    o₁.ek ∈ prefixTerms r (runTraceMoves r ms') (runVis r ms') ∧
    o₁.ct ∈ prefixTerms r (runTraceMoves r ms') (runVis r ms') := by
  intro o₁
  obtain ⟨_, _, _, _, _, _, _, hk₁₂, _, htr₁, hget₁, htr₂, hget₂, _, _, hnext₁, henc₂, _⟩ := hown
  have hrecv := received_own_wrap_eq_local (hnext₁ ▸ next_le_runTrace_take_of_lt_local hk₁₂ htr₁ hget₁ htr₂)
  exact ⟨wrap_terms_mem_prefixTerms_of_getElem?_local htr₂ hget₂ henc₂ (by rw [hrecv]; exact List.mem_cons_self),
         wrap_terms_mem_prefixTerms_of_getElem?_local htr₂ hget₂ henc₂ (by rw [hrecv]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩

open Symbolic.BugInjection.Proofs.Common443.WsIdx1PrefDefs in
theorem ek_ct_mem_prefixTerms_of_links81Own {r : Records} {ms' : List Move}
    {tr₁ tr₂ tr₃ tr₄ tr₅ : ExecTrace} {cl₁ cl₂ cl₅ : Nat} (hown : Links81Own r ms' tr₁ tr₂ tr₃ tr₄ tr₅ cl₁ cl₂ cl₅) :
    let o₁ := CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
    let o₂ := CompPrefixInvAlice.iniAliceOut tr₄ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
    o₁.ek ∈ prefixTerms r (runTraceMoves r ms') (runVis r ms') ∧ o₁.ct ∈ prefixTerms r (runTraceMoves r ms') (runVis r ms') ∧
    o₂.ek ∈ prefixTerms r (runTraceMoves r ms') (runVis r ms') ∧ o₂.ct ∈ prefixTerms r (runTraceMoves r ms') (runVis r ms') := by
  intro o₁ o₂
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hk₁₂, _, _, hk₄₅,
    htr₁, hget₁, htr₂, hget₂, _, _, htr₄, hget₄, htr₅, hget₅, hnext₁, hnext₄, henc₂, _, henc₅⟩ := hown
  have hrecv₁ := received_own_wrap_eq_local (hnext₁ ▸ next_le_runTrace_take_of_lt_local hk₁₂ htr₁ hget₁ htr₂)
  have hrecv₂ := received_own_wrap_eq_local (hnext₄ ▸ next_le_runTrace_take_of_lt_local hk₄₅ htr₄ hget₄ htr₅)
  exact ⟨wrap_terms_mem_prefixTerms_of_getElem?_local htr₂ hget₂ henc₂ (by rw [hrecv₁]; exact List.mem_cons_self),
         wrap_terms_mem_prefixTerms_of_getElem?_local htr₂ hget₂ henc₂ (by rw [hrecv₁]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)),
         wrap_terms_mem_prefixTerms_of_getElem?_local htr₅ hget₅ henc₅ (by rw [hrecv₂]; exact List.mem_cons_self),
         wrap_terms_mem_prefixTerms_of_getElem?_local htr₅ hget₅ henc₅ (by rw [hrecv₂]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩

def SendSwapRel (v₁ v₂ : VisEntry) : Prop :=
  v₁.terms.getLast? = v₂.terms.getLast? ∧ (v₂.terms.length ≤ 3 → v₁.terms.length ≤ 3)
theorem getLast?_append_singleton_local : ∀ (xs : List DY.Bytes) (y : DY.Bytes), (xs ++ [y]).getLast? = some y
  | [], _ | [_], _ => rfl
  | _ :: b :: xs, y => getLast?_append_singleton_local (b :: xs) y

theorem encSend_sendSwapRel (tr tr' : ExecTrace) (w₁ w₂ : Option (Nat × Nat)) :
    List.Forall₂ SendSwapRel
      ((encSend tr tr' w₁).filter (·.kind == .send)) ((encSend tr tr' w₂).filter (·.kind == .send)) := by
  unfold encSend; cases lastSent tr tr'
  · exact .nil
  · rename_i msg
    have hlen : ∀ e c, (received tr [e, c] ++ [msg]).length ≤ 3 := fun e c => by
      have := received_two_length_le tr e c; simp only [List.length_append, List.length_singleton]; omega
    cases w₁ <;> cases w₂ <;> refine .cons ⟨?_, fun _ => ?_⟩ .nil
    · rfl
    · simp
    · exact (getLast?_append_singleton_local _ _).symm
    · simp
    · exact getLast?_append_singleton_local _ _
    · exact hlen _ _
    · exact (getLast?_append_singleton_local _ _).trans (getLast?_append_singleton_local _ _).symm
    · exact hlen _ _

private theorem forall₂_append_local {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h₁ : List.Forall₂ R l₁ r₁) (h₂ : List.Forall₂ R l₂ r₂) : List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h₁ with | nil => exact h₂ | cons hr _ ih => exact .cons hr ih

private theorem forall₂_sendSwapRel_refl : ∀ (xs : List VisEntry), List.Forall₂ SendSwapRel xs xs
  | [] => .nil
  | _ :: xs => .cons ⟨rfl, id⟩ (forall₂_sendSwapRel_refl xs)

theorem forall₂_sendSwapRel_trans :
    ∀ {vs₁ vs₂ vs₃ : List VisEntry}, List.Forall₂ SendSwapRel vs₁ vs₂ → List.Forall₂ SendSwapRel vs₂ vs₃ → List.Forall₂ SendSwapRel vs₁ vs₃
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h₁ hs₁, .cons h₂ hs₂ => .cons ⟨h₁.1.trans h₂.1, h₁.2 ∘ h₂.2⟩ (forall₂_sendSwapRel_trans hs₁ hs₂)

theorem encrypt_vis_filter_send_swap (tr : ExecTrace) (me : Participant) (s cl pq : Nat) (w₁ w₂ : Option (Nat × Nat)) :
    List.Forall₂ SendSwapRel (((Move.encrypt me s cl pq w₁).vis tr).filter (·.kind == .send))
      (((Move.encrypt me s cl pq w₂).vis tr).filter (·.kind == .send)) := by
  simp only [Move.vis, WsIdx1DecompSwap.encrypt_next_eq_wrap tr me s cl pq w₁ w₂]
  unfold encVis; simp only [↓reduceIte, List.filter_append]
  exact forall₂_append_local
    (forall₂_append_local (forall₂_sendSwapRel_refl _) (encSend_sendSwapRel _ _ w₁ w₂))
    (forall₂_sendSwapRel_refl _)

theorem runMoves_snd_filter_send_encrypt_swap :
    ∀ (P : List Move) (tr : ExecTrace) (Q : List Move) (me : Participant) (s cl pq : Nat) (w₁ w₂ : Option (Nat × Nat)),
      List.Forall₂ SendSwapRel (((runMoves (P ++ .encrypt me s cl pq w₁ :: Q) tr).2).filter (·.kind == .send))
        (((runMoves (P ++ .encrypt me s cl pq w₂ :: Q) tr).2).filter (·.kind == .send))
  | [], tr, Q, me, s, cl, pq, w₁, w₂ => by
    simp only [List.nil_append, runMoves, WsIdx1DecompSwap.encrypt_next_eq_wrap tr me s cl pq w₁ w₂, List.filter_append]
    exact forall₂_append_local (encrypt_vis_filter_send_swap tr me s cl pq w₁ w₂) (forall₂_sendSwapRel_refl _)
  | m :: P, tr, Q, me, s, cl, pq, w₁, w₂ => by
    simp only [List.cons_append, runMoves, List.filter_append]
    exact forall₂_append_local (forall₂_sendSwapRel_refl _) (runMoves_snd_filter_send_encrypt_swap P (m.next tr) Q me s cl pq w₁ w₂)

theorem runVis_filter_send_encrypt_swap {r : Records}
    {P Q : List Move} {me : Participant} {s cl pq : Nat} {w₁ w₂ : Option (Nat × Nat)} :
    List.Forall₂ SendSwapRel ((runVis r (P ++ .encrypt me s cl pq w₁ :: Q)).filter (·.kind == .send))
      ((runVis r (P ++ .encrypt me s cl pq w₂ :: Q)).filter (·.kind == .send)) := by
  unfold runVis; simp only [runMoves, List.filter_append]
  exact forall₂_append_local (forall₂_sendSwapRel_refl _) (runMoves_snd_filter_send_encrypt_swap P (r.setupMove.next Trace.nil) Q me s cl pq w₁ w₂)

theorem split_three_of_append_eq {a b c d : DY.Bytes} {xs ys ys' : List DY.Bytes}
    (h : xs ++ ys = a :: b :: c :: ys') (hxs : xs.length ≤ 3) (hys : ys.length ≤ ys'.length) (hlast : xs.getLast? = some d) :
    c = d ∧ ys = ys' := by
  have hlen := congrArg List.length h; simp only [List.length_append, List.length_cons] at hlen
  rcases xs with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, xs⟩⟩⟩⟩ <;> simp only [List.length] at hxs hlen <;> try omega
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h; simp only [List.getLast?] at hlast
  exact ⟨h.2.2.1.symm.trans (Option.some.inj hlast), h.2.2.2⟩

theorem sendSwapRel_mkPreKeySend {v : VisEntry} {tr : ExecTrace} {e c : Nat} {msg : DY.Bytes}
    (h : SendSwapRel v ⟨.send, received tr [e, c] ++ [msg], .preKeySend, none⟩) :
    v.terms.getLast? = some msg ∧ v.terms.length ≤ 3 := by
  refine ⟨h.1.trans (getLast?_append_singleton_local _ _), h.2 ?_⟩
  have := received_two_length_le tr e c; simp only [List.length_append, List.length_singleton]; omega

theorem forall₂_sendSwapRel_two_eq {vs : List VisEntry}
    {tr₂ tr₃ : ExecTrace} {e₁ c₁ e₂ c₂ : Nat} {out₁ out₂ a₁ b₁ m₁ a₂ b₂ m₂ : DY.Bytes}
    (hrel : List.Forall₂ SendSwapRel vs
      [⟨.send, received tr₂ [e₁, c₁] ++ [out₁], .preKeySend, none⟩, ⟨.send, received tr₃ [e₂, c₂] ++ [out₂], .preKeySend, none⟩])
    (heq : vs.flatMap (·.terms) = [a₁, b₁, m₁, a₂, b₂, m₂]) : m₁ = out₁ ∧ m₂ = out₂ := by
  rcases hrel with _ | ⟨h₁, _ | ⟨h₂, _ | _⟩⟩
  obtain ⟨hl₁, hlen₁⟩ := sendSwapRel_mkPreKeySend h₁; obtain ⟨hl₂, hlen₂⟩ := sendSwapRel_mkPreKeySend h₂
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at heq
  obtain ⟨hm₁, heq₂⟩ := split_three_of_append_eq heq hlen₁ (by simp only [List.length_cons, List.length_nil]; omega) hl₁
  obtain ⟨hm₂, _⟩ := split_three_of_append_eq (ys := []) (by simpa using heq₂) hlen₂ (Nat.zero_le _) hl₂
  exact ⟨hm₁, hm₂⟩

theorem forall₂_sendSwapRel_three_eq {vs : List VisEntry}
    {tr₂ tr₃ tr₅ : ExecTrace} {e₁ c₁ e₂ c₂ e₅ c₅ : Nat} {out₁ out₂ out₅ a₁ b₁ m₁ a₂ b₂ m₂ a₅ b₅ m₅ : DY.Bytes}
    (hrel : List.Forall₂ SendSwapRel vs
      [⟨.send, received tr₂ [e₁, c₁] ++ [out₁], .preKeySend, none⟩,
       ⟨.send, received tr₃ [e₂, c₂] ++ [out₂], .preKeySend, none⟩,
       ⟨.send, received tr₅ [e₅, c₅] ++ [out₅], .preKeySend, none⟩])
    (heq : vs.flatMap (·.terms) = [a₁, b₁, m₁, a₂, b₂, m₂, a₅, b₅, m₅]) : m₁ = out₁ ∧ m₂ = out₂ ∧ m₅ = out₅ := by
  rcases hrel with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | _⟩⟩⟩
  obtain ⟨hl₁, hlen₁⟩ := sendSwapRel_mkPreKeySend h₁; obtain ⟨hl₂, hlen₂⟩ := sendSwapRel_mkPreKeySend h₂
  obtain ⟨hl₃, hlen₃⟩ := sendSwapRel_mkPreKeySend h₃
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at heq
  obtain ⟨hm₁, heq₂⟩ := split_three_of_append_eq heq hlen₁ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) hl₁
  obtain ⟨hm₂, heq₃⟩ := split_three_of_append_eq heq₂ hlen₂ (by simp only [List.length_cons, List.length_nil]; omega) hl₂
  obtain ⟨hm₃, _⟩ := split_three_of_append_eq (ys := []) (by simpa using heq₃) hlen₃ (Nat.zero_le _) hl₃
  exact ⟨hm₁, hm₂, hm₃⟩

theorem callsOf_append_local : ∀ (a b : List CliEvent), callsOf (a ++ b) = callsOf a ++ callsOf b
  | [], _ => rfl
  | .run _ :: a, b => by simp only [List.cons_append, callsOf, callsOf_append_local a b]; split <;> rfl
  | .env _ :: a, b => by simp only [List.cons_append, callsOf, callsOf_append_local a b]

theorem schedFits_prefix_cliEvents {evs₁ evs₂ : List CliEvent} (h : cliEvents = evs₁ ++ evs₂) :
    SchedFits (callsOf evs₁) Witnesses.Cheval26WeakStateIdx1.who Witnesses.Cheval26WeakStateIdx1.ok := by
  have h0 := schedFits_cliEvents; rw [h, callsOf_append_local] at h0
  refine ⟨?_, fun k p b hk => h0.2 k p b ?_⟩
  · obtain ⟨t, ht⟩ := h0.1; exact ⟨(callsOf evs₂).map Prod.fst ++ t, by simpa [List.map_append, List.append_assoc] using ht⟩
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]; exact hk

end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge
