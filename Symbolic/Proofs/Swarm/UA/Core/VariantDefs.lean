/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.UA.Defs

/-!
# Parametric Unified-Attacker / Classical Mode Combinators

Provides `UAMode`-indexed
uniform constructors, induction/inversion combinators, unfolding equivalences,
list-extension lemmas, and the `BrkMoveFor` / `BrkMovesExist` break-move interface.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.Core.VariantDefs

open Symbolic.Proofs.Swarm.UA.Defs
  (UAMode EnvMatchesM MatchesEventsAtM MatchesEventsM ExplainsM ReadCollisionCliM
   ModelAcceptsTermAfterAttackerSendsM RepresentationsCollideOrAcceptedCollideM
   SignalMsgAcceptedOnlyViaCollisionM PreKeyStartCollidesOrRejectsM
   PrefixExplainingGhostsM NextEventCollidesM CollisionAfterExplainedPrefixM
   UAInvM UASlotPostM UALeakSpecM UASlotInitSpecM UASlotSendSpecM UASlotRecvWSpecM
   UASlotRpkNOSpecM UASlotRpkPromSpecM UAInitWSpecM
   XlateInvSpecM XlateExcWSpecM XlateExcPSpecM)

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant ExecTrace)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (RunEvent EnvEvent CliEvent)
open _root_.DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost GhostWF GhostAndSemMatchSetup
   Step Move VisEntry BundlePreKeyIds nextBundleIds stepView invertEntry
   BytesMatchEntry RunMatches RunRejected EnvMatches EnvMatchesClassical
   MatchesEventsAt MatchesEventsClassicalAt ModelRunWF setupTrace runSteps runTrace
   PreKeyFields parsePreKeyWire KnownBaseKeyOn recvRepresentationsOn
   preKeyRepresentationsOn RecvCollisionOn ReselectCollisionOn
   BobSessionStartCollidesOrImplicitRejectsOn MemoCollisionOn ptEntryAt
   honestSaltsOf ecKey pubBytes secretBytes gamma)
open _root_.DY.Libsignal.Composed.Refinement.Cli (StepReadsCollisionOn)
open _root_.DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)

/-! ## Uniform Constructors, Eliminator, and Inversion for `MatchesEventsAtM` -/

theorem matchesEventsAtM_nil {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    (hinv : ∀ x ∈ ss, x.cls = .invisible) :
    MatchesEventsAtM m interp r S g initIds tr ss [] [] := by
  cases m
  · exact MatchesEventsAt.nil hinv
  · exact MatchesEventsClassicalAt.nil hinv

theorem matchesEventsAtM_run1 {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace}
    {pre : List Step} {s : Step} {ss : List Step} {ev : RunEvent}
    {evs : List CliEvent} {v vs : List VisEntry}
    (hpre : ∀ x ∈ pre, x.cls = .invisible)
    (hrm : RunMatches interp r S g (runSteps pre tr) s ev v initIds)
    (hrest : MatchesEventsAtM m interp r S g (nextBundleIds initIds ev)
      (s.next (runSteps pre tr)) ss evs vs) :
    MatchesEventsAtM m interp r S g initIds tr (pre ++ s :: ss)
      (.run ev :: evs) (v ++ vs) := by
  cases m
  · exact MatchesEventsAt.run1 hpre hrm hrest
  · exact MatchesEventsClassicalAt.run1 hpre hrm hrest

theorem matchesEventsAtM_run0 {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace}
    {pre ss : List Step} {ev : RunEvent} {evs : List CliEvent}
    {vs : List VisEntry}
    (hpre : ∀ x ∈ pre, x.cls = .invisible)
    (hrej : RunRejected ev)
    (hrest : MatchesEventsAtM m interp r S g initIds (runSteps pre tr) ss evs vs) :
    MatchesEventsAtM m interp r S g initIds tr (pre ++ ss)
      (.run ev :: evs) vs := by
  cases m
  · exact MatchesEventsAt.run0 hpre hrej hrest
  · exact MatchesEventsClassicalAt.run0 hpre hrej hrest

theorem matchesEventsAtM_env {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace}
    {pre : List Step} {s : Step} {ss : List Step} {ev : EnvEvent}
    {evs : List CliEvent} {v vs : List VisEntry}
    (hpre : ∀ x ∈ pre, x.cls = .invisible)
    (hem : EnvMatchesM m interp r S g (runSteps pre tr) s ev v)
    (hrest : MatchesEventsAtM m interp r S g initIds
      (s.next (runSteps pre tr)) ss evs vs) :
    MatchesEventsAtM m interp r S g initIds tr (pre ++ s :: ss)
      (.env ev :: evs) (v ++ vs) := by
  cases m
  · exact MatchesEventsAt.env hpre hem hrest
  · exact MatchesEventsClassicalAt.env hpre hem hrest

/-- Structural induction principle for `MatchesEventsAtM m`. -/
theorem matchesEventsAtM_rec {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {P : Option BundlePreKeyIds → ExecTrace → List Step → List CliEvent →
      List VisEntry → Prop}
    (hnil : ∀ initIds tr ss, (∀ x ∈ ss, x.cls = .invisible) →
      P initIds tr ss [] [])
    (hrun1 : ∀ initIds tr pre s ss ev evs v vs,
      (∀ x ∈ pre, x.cls = .invisible) →
      RunMatches interp r S g (runSteps pre tr) s ev v initIds →
      MatchesEventsAtM m interp r S g (nextBundleIds initIds ev)
        (s.next (runSteps pre tr)) ss evs vs →
      P (nextBundleIds initIds ev) (s.next (runSteps pre tr)) ss evs vs →
      P initIds tr (pre ++ s :: ss) (.run ev :: evs) (v ++ vs))
    (hrun0 : ∀ initIds tr pre ss ev evs vs,
      (∀ x ∈ pre, x.cls = .invisible) →
      RunRejected ev →
      MatchesEventsAtM m interp r S g initIds (runSteps pre tr) ss evs vs →
      P initIds (runSteps pre tr) ss evs vs →
      P initIds tr (pre ++ ss) (.run ev :: evs) vs)
    (henv : ∀ initIds tr pre s ss ev evs v vs,
      (∀ x ∈ pre, x.cls = .invisible) →
      EnvMatchesM m interp r S g (runSteps pre tr) s ev v →
      MatchesEventsAtM m interp r S g initIds
        (s.next (runSteps pre tr)) ss evs vs →
      P initIds (s.next (runSteps pre tr)) ss evs vs →
      P initIds tr (pre ++ s :: ss) (.env ev :: evs) (v ++ vs))
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {evs : List CliEvent} {vis : List VisEntry}
    (h : MatchesEventsAtM m interp r S g initIds tr ss evs vis) :
    P initIds tr ss evs vis := by
  cases m <;>
  · induction h with
    | nil hinv => exact hnil _ _ _ hinv
    | run1 hpre hrm hrest ih => exact hrun1 _ _ _ _ _ _ _ _ _ hpre hrm hrest ih
    | run0 hpre hrej hrest ih => exact hrun0 _ _ _ _ _ _ _ hpre hrej hrest ih
    | env hpre hem hrest ih => exact henv _ _ _ _ _ _ _ _ _ hpre hem hrest ih

/-- Case analysis (one-step inversion) for `MatchesEventsAtM m`. -/
theorem matchesEventsAtM_cases {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {evs : List CliEvent} {vis : List VisEntry}
    (h : MatchesEventsAtM m interp r S g initIds tr ss evs vis) :
    (evs = [] ∧ vis = [] ∧ ∀ x ∈ ss, x.cls = .invisible) ∨
    (∃ pre s ss' ev evs' v vs,
      ss = pre ++ s :: ss' ∧ evs = .run ev :: evs' ∧ vis = v ++ vs ∧
      (∀ x ∈ pre, x.cls = .invisible) ∧
      RunMatches interp r S g (runSteps pre tr) s ev v initIds ∧
      MatchesEventsAtM m interp r S g (nextBundleIds initIds ev)
        (s.next (runSteps pre tr)) ss' evs' vs) ∨
    (∃ pre ss' ev evs',
      ss = pre ++ ss' ∧ evs = .run ev :: evs' ∧
      (∀ x ∈ pre, x.cls = .invisible) ∧
      RunRejected ev ∧
      MatchesEventsAtM m interp r S g initIds (runSteps pre tr) ss' evs' vis) ∨
    (∃ pre s ss' ev evs' v vs,
      ss = pre ++ s :: ss' ∧ evs = .env ev :: evs' ∧ vis = v ++ vs ∧
      (∀ x ∈ pre, x.cls = .invisible) ∧
      EnvMatchesM m interp r S g (runSteps pre tr) s ev v ∧
      MatchesEventsAtM m interp r S g initIds
        (s.next (runSteps pre tr)) ss' evs' vs) := by
  cases m <;> cases h with
  | nil hinv => exact Or.inl ⟨rfl, rfl, hinv⟩
  | run1 hpre hrm hrest =>
    exact Or.inr (Or.inl ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, hpre, hrm, hrest⟩)
  | run0 hpre hrej hrest =>
    exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl, rfl, hpre, hrej, hrest⟩))
  | env hpre hem hrest =>
    exact Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, hpre, hem, hrest⟩))

/-! ## Uniform `EnvMatchesM` Properties -/

/-- Canonical visible entries produced by a matched environment step. -/
@[expose] def envVis (s : Step) (tr : ExecTrace) : EnvEvent → List VisEntry
  | .leak _ _ => stepView s tr false
  | .breakDH | .breakKEM => []
  | .invertDH _ _ => invertEntry s tr .leakRecord
  | .invertKEM _ _ => invertEntry s tr (.leakPq true)
  | .registerCorrupt _ _ => []

theorem envMatchesM_to_full {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {s : Step} {ev : EnvEvent} {vis : List VisEntry}
    (hem : EnvMatchesM m interp r S g tr s ev vis) :
    EnvMatches interp r S g tr s ev vis := by
  cases m
  · exact hem
  · cases ev
    · exact hem
    all_goals exact hem.elim

theorem envMatchesM_leak_iff {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {s : Step} {p : Participant} {k : HwBytes}
    {vis : List VisEntry} :
    EnvMatchesM m interp r S g tr s (.leak p k) vis ↔
      s.cls = .env ∧ s.IsLeak ∧ (∀ q, s.party? = some q → q = p) ∧
        vis = stepView s tr false ∧
        ∃ v, vis = [v] ∧ BytesMatchEntry interp r S g .leak k v := by
  cases m <;> rfl

theorem envMatchesM_breakDH_iff {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {s : Step} {vis : List VisEntry} :
    EnvMatchesM m interp r S g tr s .breakDH vis ↔
      m = .full ∧ s = .breakDH ∧ vis = [] := by
  cases m <;> simp [EnvMatchesM, EnvMatches, EnvMatchesClassical]

theorem envMatchesM_breakKEM_iff {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {s : Step} {vis : List VisEntry} :
    EnvMatchesM m interp r S g tr s .breakKEM vis ↔
      m = .full ∧ s = .breakKEM ∧ vis = [] := by
  cases m <;> simp [EnvMatchesM, EnvMatches, EnvMatchesClassical]

theorem envMatchesM_invertDH_iff {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {s : Step} {pk sk : HwBytes} {vis : List VisEntry} :
    EnvMatchesM m interp r S g tr s (.invertDH pk sk) vis ↔
      m = .full ∧
        ∃ h, s = .invertDH h ∧ s.ok tr = true ∧
          (tr.getMessageSentAt h).map (gamma interp S g) = some pk ∧
          vis = invertEntry s tr .leakRecord ∧
          ∃ v, vis = [v] ∧ BytesMatchEntry interp r S g .leak sk v := by
  cases m <;> simp [EnvMatchesM, EnvMatches, EnvMatchesClassical]

theorem envMatchesM_invertKEM_iff {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {s : Step} {pk sk : HwBytes} {vis : List VisEntry} :
    EnvMatchesM m interp r S g tr s (.invertKEM pk sk) vis ↔
      m = .full ∧
        ∃ h, s = .invertKEM h ∧ s.ok tr = true ∧
          (tr.getMessageSentAt h).map (gamma interp S g) = some pk ∧
          vis = invertEntry s tr (.leakPq true) ∧
          ∃ v, vis = [v] ∧ BytesMatchEntry interp r S g .leak sk v := by
  cases m <;> simp [EnvMatchesM, EnvMatches, EnvMatchesClassical]

theorem envMatchesM_registerCorrupt_iff {m : UAMode}
    {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {s : Step}
    {p : Participant} {k : HwBytes} {vis : List VisEntry} :
    EnvMatchesM m interp r S g tr s (.registerCorrupt p k) vis ↔ False := by
  cases m <;> simp [EnvMatchesM, EnvMatches, EnvMatchesClassical]

theorem envMatchesM_cls {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {s : Step} {ev : EnvEvent} {vis : List VisEntry}
    (hem : EnvMatchesM m interp r S g tr s ev vis) :
    s.cls = .env := by
  have hf := envMatchesM_to_full hem
  cases ev with
  | leak _ _ => exact hf.1
  | breakDH | breakKEM => rw [hf.1]; rfl
  | invertDH _ _ | invertKEM _ _ => obtain ⟨_, rfl, _⟩ := hf; rfl
  | registerCorrupt _ _ => exact hf.elim

theorem envMatchesM_vis {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {s : Step} {ev : EnvEvent} {vis : List VisEntry}
    (hem : EnvMatchesM m interp r S g tr s ev vis) :
    vis = envVis s tr ev := by
  have hf := envMatchesM_to_full hem
  cases ev with
  | leak _ _ => exact hf.2.2.2.1
  | breakDH | breakKEM => exact hf.2
  | invertDH _ _ | invertKEM _ _ => obtain ⟨_, _, _, _, hv, _⟩ := hf; exact hv
  | registerCorrupt _ _ => exact hf.elim

/-! ## Uniform Unfolding Equivalences -/

theorem explainsM_iff {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry} {evs : List CliEvent} :
    ExplainsM m interp r S g ss vis evs ↔
      GhostAndSemMatchSetup interp r S g ∧ GhostWF g vis ∧ ModelRunWF r ss ∧
        MatchesEventsM m interp r S g (setupTrace r) ss evs vis := by
  cases m <;> rfl

theorem readCollisionCliM_iff {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {evs : List CliEvent} :
    ReadCollisionCliM m interp r S g ss evs ↔
      ∃ (evs₁ : List CliEvent) (ev : RunEvent) (evs₂ : List CliEvent)
        (ss₁ ss₂ : List Step) (ms : Step) (vis₁ : List VisEntry) (out : HwBytes),
        evs = evs₁ ++ .run ev :: evs₂ ∧ ss = ss₁ ++ ms :: ss₂ ∧
        (∃ peer, ev.cmd = .recv peer) ∧ ev.exit = some (0, out) ∧
        MatchesEventsM m interp r S g (setupTrace r) ss₁ evs₁ vis₁ ∧
        StepReadsCollisionOn interp r S g (runTrace r ss₁) vis₁
          (honestSaltsOf r ss₁) ev.input ms := by
  cases m <;> rfl

theorem modelAcceptsM_iff {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {evs₁ : List CliEvent} {ev : RunEvent}
    {t : _root_.DY.Bytes} :
    ModelAcceptsTermAfterAttackerSendsM m interp r S g ss evs₁ ev t ↔
      ∃ (ext : List _root_.DY.Bytes) (ms : Step) (msgIdx : Nat)
        (g₁ : Ghost) (vis₁ : List VisEntry),
        (∀ x ∈ ext, x.AttackerKnows (runTrace r ss)) ∧
        ms.decryptMsgIdx? = some msgIdx ∧
        g₁.addr = g.addr ∧
        (∀ i, i < (runTrace r ss).length → g₁.σ i = g.σ i) ∧
        (runTrace r (ss ++ ext.map .network)).getMessageSentAt msgIdx = some t ∧
        ExplainsM m interp r S g₁ (ss ++ ext.map .network ++ [ms]) vis₁
          (evs₁ ++ [.run ev]) := by
  cases m <;> rfl

theorem repsCollideM_iff {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {evs₁ : List CliEvent}
    {g' : Ghost} {ss' : List Step} {vis' : List VisEntry}
    {ev : RunEvent} {b : HwBytes} :
    RepresentationsCollideOrAcceptedCollideM m interp r S evs₁ g' ss' vis' ev b ↔
      let tr := runTrace r ss'
      let salts := honestSaltsOf r ss'
      let reps := recvRepresentationsOn interp S g' tr b
      let accepts := ModelAcceptsTermAfterAttackerSendsM m interp r S g' ss' evs₁ ev
      (∀ t ∈ reps, RecvCollisionOn interp r S g' tr vis' salts t ∨
          ReselectCollisionOn interp r S g' tr vis' salts t) ∨
        ((∃ t ∈ reps, accepts t) ∧
          ∀ t ∈ reps, accepts t → RecvCollisionOn interp r S g' tr vis' salts t) := by
  cases m <;> rfl

theorem signalMsgExcM_iff {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {evs₁ : List CliEvent} {ev : RunEvent} {b : HwBytes} :
    SignalMsgAcceptedOnlyViaCollisionM m interp r S g ss evs₁ ev b ↔
      (∃ t, t ∈ recvRepresentationsOn interp S g (runTrace r ss) b) ∧
        ∀ g' ss' vis', ExplainsM m interp r S g' ss' vis' evs₁ →
          ¬ ReadCollisionCliM m interp r S g' ss' evs₁ →
          RepresentationsCollideOrAcceptedCollideM m interp r S evs₁
            g' ss' vis' ev b := by
  cases m <;> rfl

theorem preKeyExcM_iff {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {evs₁ : List CliEvent} {b : HwBytes} {p : PreKeyFields} :
    PreKeyStartCollidesOrRejectsM m interp r S g ss evs₁ b p ↔
      (∃ x, x ∈ preKeyRepresentationsOn interp r S g (runTrace r ss) b) ∧
        ∀ g' ss' vis', ExplainsM m interp r S g' ss' vis' evs₁ →
          ¬ ReadCollisionCliM m interp r S g' ss' evs₁ →
          ∀ x ∈ preKeyRepresentationsOn interp r S g' (runTrace r ss') b,
            BobSessionStartCollidesOrImplicitRejectsOn interp r S g'
              (runTrace r ss') vis' (honestSaltsOf r ss') p x := by
  cases m <;> rfl

theorem nextEventCollidesM_iff {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry} {evs₁ : List CliEvent}
    {ev : RunEvent} :
    NextEventCollidesM m interp r S g ss vis evs₁ ev ↔
      let tr := runTrace r ss
      match ev.cmd with
      | .recv _ =>
        (∃ out, ev.exit = some (0, out)) ∧
        match ev.input with
        | tag :: body =>
          (tag = wireWhisperTag ∧
            SignalMsgAcceptedOnlyViaCollisionM m interp r S g ss evs₁ ev body) ∨
          (∃ p, parsePreKeyWire (tag :: body) = some p ∧
            ((KnownBaseKeyOn interp S g tr p ∧ p.version = 4 ∧
                p.identityKey.take 33 = ecKey (pubBytes interp (secretBytes r 0)) ∧
                SignalMsgAcceptedOnlyViaCollisionM m interp r S g ss evs₁ ev
                  p.message) ∨
             (¬ KnownBaseKeyOn interp S g tr p ∧
                PreKeyStartCollidesOrRejectsM m interp r S g ss evs₁
                  (tag :: body) p)))
        | [] => False
      | .send _ =>
        let v := ptEntryAt tr
        BytesMatchEntry interp r S g .pt ev.input v ∧
          ∀ g' ∈ PrefixExplainingGhostsM m interp r S g ss evs₁,
            MemoCollisionOn interp r S g' (fun u => u.AttackerKnows tr) tr vis
              v.terms v.terms
      | .init _ _ => False
      | .keygen _ _ => False := by
  cases m <;> rfl

theorem collisionAfterM_iff {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {evs : List CliEvent} :
    CollisionAfterExplainedPrefixM m interp r S evs ↔
      ∃ (evs₁ : List CliEvent) (ev : RunEvent) (evs₂ : List CliEvent)
        (g : Ghost) (ss : List Step) (vis : List VisEntry),
        evs = evs₁ ++ .run ev :: evs₂ ∧
        ExplainsM m interp r S g ss vis evs₁ ∧
        NextEventCollidesM m interp r S g ss vis evs₁ ev := by
  cases m <;> rfl

/-! ## Uniform List-Extension Lemmas -/

theorem collisionAtCliM_append {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {evs : List CliEvent}
    (more : List CliEvent)
    (h : CollisionAfterExplainedPrefixM m interp r S evs) :
    CollisionAfterExplainedPrefixM m interp r S (evs ++ more) := by
  rw [collisionAfterM_iff] at h ⊢
  obtain ⟨evs₁, ev, evs₂, g, ss, vis, heq, hrest⟩ := h
  exact ⟨evs₁, ev, evs₂ ++ more, g, ss, vis, by simp [heq], hrest⟩

theorem matchesEventsAtM_snoc_rejected {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {ev : RunEvent} (hrej : RunRejected ev)
    {tr : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (h : MatchesEventsAtM m interp r S g initIds tr ss evs vis) :
    MatchesEventsAtM m interp r S g initIds tr ss (evs ++ [.run ev]) vis := by
  cases m <;> dsimp only [MatchesEventsAtM] at h ⊢ <;>
  · induction h with
    | nil hinv =>
      first
      | simpa using MatchesEventsAt.run0 (ss := []) hinv hrej (.nil nofun)
      | simpa using MatchesEventsClassicalAt.run0 (ss := []) hinv hrej (.nil nofun)
    | run1 hpre hrm _ ih => exact .run1 hpre hrm ih
    | run0 hpre hrej' _ ih => exact .run0 hpre hrej' ih
    | env hpre hem _ ih => exact .env hpre hem ih

theorem matchesEventsM_snoc_rejected {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ev : RunEvent}
    (hrej : RunRejected ev) {tr : ExecTrace} {ss : List Step}
    {evs : List CliEvent} {vis : List VisEntry}
    (h : MatchesEventsM m interp r S g tr ss evs vis) :
    MatchesEventsM m interp r S g tr ss (evs ++ [.run ev]) vis :=
  matchesEventsAtM_snoc_rejected hrej h

theorem explainsM_snoc_rejected {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry} {evs : List CliEvent} {ev : RunEvent}
    (hrej : RunRejected ev) (h : ExplainsM m interp r S g ss vis evs) :
    ExplainsM m interp r S g ss vis (evs ++ [.run ev]) := by
  rw [explainsM_iff] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, matchesEventsM_snoc_rejected hrej h.2.2.2⟩

theorem readCollisionCliM_append {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss₁ : List Step} {evs : List CliEvent} (ss₂ : List Step)
    (more : List CliEvent) (h : ReadCollisionCliM m interp r S g ss₁ evs) :
    ReadCollisionCliM m interp r S g (ss₁ ++ ss₂) (evs ++ more) := by
  rw [readCollisionCliM_iff] at h ⊢
  obtain ⟨e₁, ev, e₂, s₁, s₂, ms, vis₁, out, rfl, rfl, hrest⟩ := h
  exact ⟨e₁, ev, e₂ ++ more, s₁, s₂ ++ ss₂, ms, vis₁, out, by simp, by simp, hrest⟩

theorem matchesEventsAtM_append_invisible {m : UAMode}
    {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pre : List Step}
    (hinv : ∀ x ∈ pre, x.cls = .invisible)
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {evs : List CliEvent} {vis : List VisEntry}
    (h : MatchesEventsAtM m interp r S g initIds tr ss evs vis) :
    MatchesEventsAtM m interp r S g initIds tr (ss ++ pre) evs vis := by
  cases m <;>
  · induction h with
    | nil h' => exact .nil fun x hx => (List.mem_append.mp hx).elim (h' x) (hinv x)
    | run1 hp hrm _ ih => simpa [List.append_assoc] using .run1 hp hrm ih
    | run0 hp hrej _ ih => simpa [List.append_assoc] using .run0 hp hrej ih
    | env hp hem _ ih => simpa [List.append_assoc] using .env hp hem ih

theorem matchesEventsM_append_invisible {m : UAMode}
    {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pre : List Step}
    (hinv : ∀ x ∈ pre, x.cls = .invisible)
    {tr : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (h : MatchesEventsM m interp r S g tr ss evs vis) :
    MatchesEventsM m interp r S g tr (ss ++ pre) evs vis :=
  matchesEventsAtM_append_invisible hinv h

private theorem runSteps_append_v : ∀ (a b : List Step) (tr : ExecTrace),
    runSteps (a ++ b) tr = runSteps b (runSteps a tr)
  | [], _, _ => rfl
  | s :: a, b, tr => runSteps_append_v a b (s.next tr)

theorem matchesEventsAtM_snoc_env {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pre : List Step} {s : Step} {ev : EnvEvent} {v : List VisEntry}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {evs : List CliEvent} {vis : List VisEntry}
    (h : MatchesEventsAtM m interp r S g initIds tr ss evs vis)
    (hpre : ∀ x ∈ pre, x.cls = .invisible)
    (hem : EnvMatchesM m interp r S g (runSteps pre (runSteps ss tr)) s ev v) :
    MatchesEventsAtM m interp r S g initIds tr (ss ++ pre ++ [s])
      (evs ++ [.env ev]) (vis ++ v) := by
  refine matchesEventsAtM_rec
    (P := fun initIds tr ss evs vis =>
      EnvMatchesM m interp r S g (runSteps pre (runSteps ss tr)) s ev v →
      MatchesEventsAtM m interp r S g initIds tr (ss ++ pre ++ [s])
        (evs ++ [.env ev]) (vis ++ v))
    (fun _ _ ss₀ hinv hem' => by
      have hall : ∀ x ∈ ss₀ ++ pre, x.cls = .invisible := fun x hx =>
        (List.mem_append.mp hx).elim (hinv x) (hpre x)
      rw [← runSteps_append_v] at hem'
      simpa [List.append_assoc] using
        matchesEventsAtM_env hall hem' (matchesEventsAtM_nil (ss := []) nofun))
    (fun _ _ _ _ _ _ _ _ _ hpre₀ hrm₀ _ ih hem' => by
      rw [runSteps_append_v, runSteps] at hem'
      simpa [List.append_assoc] using matchesEventsAtM_run1 hpre₀ hrm₀ (ih hem'))
    (fun _ _ _ _ _ _ _ hpre₀ hrej₀ _ ih hem' => by
      rw [runSteps_append_v] at hem'
      simpa [List.append_assoc] using matchesEventsAtM_run0 hpre₀ hrej₀ (ih hem'))
    (fun _ _ _ _ _ _ _ _ _ hpre₀ hem₀ _ ih hem' => by
      rw [runSteps_append_v, runSteps] at hem'
      simpa [List.append_assoc] using matchesEventsAtM_env hpre₀ hem₀ (ih hem'))
    h hem

theorem matchesEventsM_snoc_env {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pre : List Step} {s : Step} {ev : EnvEvent} {v : List VisEntry}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (h : MatchesEventsM m interp r S g tr ss evs vis)
    (hpre : ∀ x ∈ pre, x.cls = .invisible)
    (hem : EnvMatchesM m interp r S g (runSteps pre (runSteps ss tr)) s ev v) :
    MatchesEventsM m interp r S g tr (ss ++ pre ++ [s])
      (evs ++ [.env ev]) (vis ++ v) :=
  matchesEventsAtM_snoc_env h hpre hem

/-! ## Break Move Specification -/

/-- Specification of a move `m` corresponding to a `breakDH` or `breakKEM` step `s`. -/
structure BrkMoveFor (m : Move) (s : Step) : Prop where
  next_eq : ∀ tr : ExecTrace, m.next tr = s.next tr
  vis_nil : ∀ tr : ExecTrace, m.vis tr = []
  move_ok : ∀ (r : ProtocolSetup) (tr : ExecTrace),
    _root_.DY.Libsignal.Composed.Refinement.MoveOK r m tr
  party_none : m.party? = none
  ppath_none : m.prekeyPath? = none
  sload_none : m.stateLoad? = none
  not_reject : ∀ ds, m ≠ .reject ds
  no_readcol : ∀ (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (pre : List Move)
    (e : _root_.DY.Libsignal.HwEvents.MachineEvent),
    ¬ _root_.DY.Libsignal.Composed.Refinement.MoveReadsCollidingMsg
        interp r S g pre e m
  keys_nil : ∀ tr : ExecTrace,
    _root_.DY.Libsignal.Composed.Refinement.honestKeysFrom tr [m] = []

/-- Existence of moves satisfying `BrkMoveFor` for `Step.breakDH` and
`Step.breakKEM`. -/
@[expose] def BrkMovesExist : Prop :=
  (∃ m, BrkMoveFor m .breakDH) ∧ ∃ m, BrkMoveFor m .breakKEM

end Symbolic.Proofs.Swarm.UA.Core.VariantDefs
