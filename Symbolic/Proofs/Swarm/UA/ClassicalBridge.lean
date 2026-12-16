/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredClassical -- proof-setup: allow-public-import

/-!
# Equivalence of Classical and Unified-Attacker Predicates on Break-Free Traces

Proves that on break-free CLI event lists (`BreakFree`), `Explains`, `ReadCollisionCli`, and
`ModelAcceptsTermAfterAttackerSends` coincide with their classical counterparts.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.ClassicalBridge

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (ExecTrace)
open _root_.DY.Libsignal.HwEvents (RunEvent EnvEvent CliEvent)
open _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed.Refinement.Cli

/-- No environment event in `evs` is a break or invert event. -/
@[expose] def BreakFree (evs : List CliEvent) : Prop :=
  ∀ e : EnvEvent, CliEvent.env e ∈ evs → ¬ e.IsBreakInvert

theorem breakFree_nil : BreakFree [] := fun _ he => nomatch he

theorem breakFree_of_cons {x : CliEvent} {evs : List CliEvent} (h : BreakFree (x :: evs)) :
    BreakFree evs := fun e he => h e (List.mem_cons_of_mem x he)

theorem breakFree_append {a b : List CliEvent} :
    BreakFree (a ++ b) ↔ BreakFree a ∧ BreakFree b :=
  ⟨fun h => ⟨fun e he => h e (List.mem_append_left b he),
      fun e he => h e (List.mem_append_right a he)⟩,
   fun ⟨ha, hb⟩ e he => (List.mem_append.mp he).elim (ha e) (hb e)⟩

theorem breakFree_run_cons {ev : RunEvent} {evs : List CliEvent} :
    BreakFree (.run ev :: evs) ↔ BreakFree evs :=
  ⟨breakFree_of_cons, fun h e he => (List.mem_cons.mp he).elim nofun (h e)⟩

private theorem matchesEventsAt_of_classical {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {initIds : Option BundlePreKeyIds} {tr : ExecTrace}
    {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (h : MatchesEventsClassicalAt interp r S g initIds tr ss evs vis) :
    MatchesEventsAt interp r S g initIds tr ss evs vis := by
  induction h with
  | nil hinv => exact .nil hinv
  | run1 hpre hrm _ ih => exact .run1 hpre hrm ih
  | run0 hpre hrej _ ih => exact .run0 hpre hrej ih
  | @env _ _ _ _ _ ev _ _ _ hpre hem _ ih =>
    exact .env hpre (by cases ev with | leak _ _ => exact hem | _ => exact hem.elim) ih

private theorem matchesEventsClassicalAt_of {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {initIds : Option BundlePreKeyIds} {tr : ExecTrace}
    {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (h : MatchesEventsAt interp r S g initIds tr ss evs vis) (hbf : BreakFree evs) :
    MatchesEventsClassicalAt interp r S g initIds tr ss evs vis := by
  revert hbf
  induction h with
  | nil hinv => exact fun _ => .nil hinv
  | run1 hpre hrm _ ih => exact fun hbf => .run1 hpre hrm (ih (breakFree_of_cons hbf))
  | run0 hpre hrej _ ih => exact fun hbf => .run0 hpre hrej (ih (breakFree_of_cons hbf))
  | @env _ _ _ _ _ ev _ _ _ hpre hem _ ih =>
    intro hbf
    refine .env hpre ?_ (ih (breakFree_of_cons hbf))
    have hbi := hbf ev (List.mem_cons_self ..)
    cases ev with
    | leak _ _ => exact hem
    | registerCorrupt _ _ => exact hem.elim
    | _ => exact (hbi trivial).elim

theorem explains_of_classical {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    {evs : List CliEvent} (h : ExplainsClassical interp r S g ss vis evs) :
    Explains interp r S g ss vis evs :=
  ⟨h.1, h.2.1, h.2.2.1, matchesEventsAt_of_classical h.2.2.2⟩

theorem explainsClassical_of {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    {evs : List CliEvent} (h : Explains interp r S g ss vis evs) (hbf : BreakFree evs) :
    ExplainsClassical interp r S g ss vis evs :=
  ⟨h.1, h.2.1, h.2.2.1, matchesEventsClassicalAt_of h.2.2.2 hbf⟩

theorem readCollisionCli_of_classical {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {evs : List CliEvent}
    (h : ReadCollisionCliClassical interp r S g ss evs) : ReadCollisionCli interp r S g ss evs :=
  let ⟨e₁, ev, e₂, s₁, s₂, m, v₁, out, h1, h2, h3, h4, hme, h6⟩ := h
  ⟨e₁, ev, e₂, s₁, s₂, m, v₁, out, h1, h2, h3, h4, matchesEventsAt_of_classical hme, h6⟩

theorem readCollisionCliClassical_of {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {evs : List CliEvent}
    (h : ReadCollisionCli interp r S g ss evs) (hbf : BreakFree evs) :
    ReadCollisionCliClassical interp r S g ss evs := by
  obtain ⟨e₁, ev, e₂, s₁, s₂, m, v₁, out, rfl, h2, h3, h4, hme, h6⟩ := h
  exact ⟨e₁, ev, e₂, s₁, s₂, m, v₁, out, rfl, h2, h3, h4,
    matchesEventsClassicalAt_of hme (breakFree_append.mp hbf).1, h6⟩

theorem acceptsViaCli_eq {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {evs₁ : List CliEvent}
    {ev : RunEvent} (hbf : BreakFree evs₁) :
    ModelAcceptsTermAfterAttackerSends interp r S g ss evs₁ ev =
      ModelAcceptsTermAfterAttackerSendsClassical interp r S g ss evs₁ ev := by
  have hbf' : BreakFree (evs₁ ++ [.run ev]) :=
    breakFree_append.mpr ⟨hbf, breakFree_run_cons.mpr breakFree_nil⟩
  funext t
  exact propext
    ⟨fun ⟨ext, m, idx, g₁, v₁, h1, h2, h3, h4, h5, hex⟩ =>
      ⟨ext, m, idx, g₁, v₁, h1, h2, h3, h4, h5, explainsClassical_of hex hbf'⟩,
     fun ⟨ext, m, idx, g₁, v₁, h1, h2, h3, h4, h5, hex⟩ =>
      ⟨ext, m, idx, g₁, v₁, h1, h2, h3, h4, h5, explains_of_classical hex⟩⟩

end Symbolic.Proofs.Swarm.UA.ClassicalBridge
