/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.ProtocolEvent
public import Symbolic.Proofs.LegacyFromInit.TraceExplanation
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.Steps
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.UA.Core.VariantDefs
import Symbolic.Proofs.Swarm.UA.SlotInitTransfer
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent

/-!
# Environment-Step Explanation Extensions

Combinators extending `GhostWF`, `ModelRunWF`, `MatchesEvents`, and `Explains` when a CLI
environment event `.env ev` is explained by an invisible-step prefix followed by an environment
step `s`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.BI.Step

open scoped _root_.DY.Libsignal.Composed _root_.DY.Libsignal.Composed.Refinement
cref_hide_foreign_instances

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (ExecTrace Traceful)
open _root_.DY.Libsignal.HwEvents (EnvEvent CliEvent)
open _root_.DY.Libsignal.Composed (reachability)
open _root_.DY.Libsignal.Composed.Refinement
open Symbolic.Proofs.Swarm.UA.Core.VariantDefs (matchesEventsAtM_snoc_env)
open Symbolic.Proofs.Swarm.UA.SlotInitTransfer (stepsWF_append_iff stepsStateFaithful_append_noLoad)

/-! ## Reachability Step Projections -/

theorem stepIn_preCond_of (c : _root_.DY.ReachabilityConfig)
    [inst : _root_.DY.ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) (h : c.PreCond x tr) :
    reachability.PreCond (stepIn c x) tr :=
  (inst.pf_pre x tr).mp h

theorem stepIn_next (c : _root_.DY.ReachabilityConfig)
    [inst : _root_.DY.ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((reachability.step (stepIn c x)).2.run tr).2.val = ((c.step x).2.run tr).2.val :=
  congrArg (fun s => (s.2.run tr).2.val) (inst.pf_step x).symm

theorem stepIn_ok (c : _root_.DY.ReachabilityConfig)
    [inst : _root_.DY.ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((reachability.step (stepIn c x)).2.run tr).1.isSome = ((c.step x).2.run tr).1.isSome :=
  congrArg (fun s => (s.2.run tr).1.isSome) (inst.pf_step x).symm

theorem preCond_breakDH (tr : ExecTrace) : Step.breakDH.PreCond tr :=
  stepIn_preCond_of _root_.DY.Libsignal.PQXDH.breakDH.reachability () tr trivial

theorem preCond_breakKEM (tr : ExecTrace) : Step.breakKEM.PreCond tr :=
  stepIn_preCond_of _root_.DY.Libsignal.PQXDH.breakKEM.reachability () tr trivial

private theorem logEvent_run_snd {Ev : Type}
    [_root_.DY.ExecTraceTypes.Has (_root_.DY.ProtocolEvent.ExecEntryT Ev)]
    (ev : Ev) (tr : ExecTrace) :
    ((_root_.DY.ProtocolEvent.logEvent ev).run tr).2.val =
      tr.append (⟨ev⟩ : _root_.DY.ProtocolEvent.ExecEntryT Ev) := by
  rw [DY.ProtocolEvent.logEvent_eq_1, Traceful.run_bind, DY.appendEntry_eq_1, Traceful.run_mk]
  dsimp only
  rw [Traceful.run_pure]

theorem next_breakDH (tr : ExecTrace) :
    Step.breakDH.next tr =
      tr.append (⟨_root_.DY.Libsignal.PQXDH.PQXDHEvent.BrokenDH⟩ :
        _root_.DY.ProtocolEvent.ExecEntryT _root_.DY.Libsignal.PQXDH.PQXDHEvent) :=
  (stepIn_next _root_.DY.Libsignal.PQXDH.breakDH.reachability () tr).trans (logEvent_run_snd _ tr)

theorem next_breakKEM (tr : ExecTrace) :
    Step.breakKEM.next tr =
      tr.append (⟨_root_.DY.Libsignal.PQXDH.PQXDHEvent.BrokenKEM⟩ :
        _root_.DY.ProtocolEvent.ExecEntryT _root_.DY.Libsignal.PQXDH.PQXDHEvent) :=
  (stepIn_next _root_.DY.Libsignal.PQXDH.breakKEM.reachability () tr).trans (logEvent_run_snd _ tr)

theorem next_network (msg : _root_.DY.Bytes) (tr : ExecTrace) :
    (Step.network msg).next tr = tr.append (⟨msg⟩ : _root_.DY.Network.ExecEntryT) := by
  refine (stepIn_next _root_.DY.Network.reachability msg tr).trans ?_
  dsimp only [_root_.DY.Network.reachability]
  rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, Traceful.run_mk]

theorem ok_invertDH_eq (pkIdx : Nat) (tr : ExecTrace) :
    (Step.invertDH pkIdx).ok tr =
      ((_root_.DY.Libsignal.PQXDH.invertDH pkIdx).run tr).1.isSome :=
  stepIn_ok _root_.DY.Libsignal.PQXDH.invertDH.reachability pkIdx tr

theorem next_invertDH_eq (pkIdx : Nat) (tr : ExecTrace) :
    (Step.invertDH pkIdx).next tr =
      ((_root_.DY.Libsignal.PQXDH.invertDH pkIdx).run tr).2.val :=
  stepIn_next _root_.DY.Libsignal.PQXDH.invertDH.reachability pkIdx tr

theorem ok_invertKEM_eq (pkIdx : Nat) (tr : ExecTrace) :
    (Step.invertKEM pkIdx).ok tr =
      ((_root_.DY.Libsignal.PQXDH.invertKEM pkIdx).run tr).1.isSome :=
  stepIn_ok _root_.DY.Libsignal.PQXDH.invertKEM.reachability pkIdx tr

theorem next_invertKEM_eq (pkIdx : Nat) (tr : ExecTrace) :
    (Step.invertKEM pkIdx).next tr =
      ((_root_.DY.Libsignal.PQXDH.invertKEM pkIdx).run tr).2.val :=
  stepIn_next _root_.DY.Libsignal.PQXDH.invertKEM.reachability pkIdx tr

/-! ## Environment-Event Extension Combinators -/

theorem ghostWF_append_nonRng {g : Ghost} {vis v : List VisEntry}
    (hg : GhostWF g vis) (hv : ∀ ve ∈ v, ve.kind ≠ .rng ∧ ve.kind ≠ .send) :
    GhostWF g (vis ++ v) :=
  ⟨fun w hw hwk => (List.mem_append.mp hw).elim (fun h => hg.1 w h hwk)
      (fun h => absurd hwk (hv w h).1),
    hg.2.1,
    fun w hw hwk => (List.mem_append.mp hw).elim (fun h => hg.2.2 w h hwk)
      (fun h => absurd hwk (hv w h).2)⟩

theorem stateLoad_eq_none_of_invisible {s : Step} (h : s.cls = .invisible) :
    s.stateLoad? = none := by
  cases s <;> simp_all [Step.cls, Step.stateLoad?]

theorem modelRunWF_append_noLoad {r : ProtocolSetup} {ss extra : List Step}
    (hwf : ModelRunWF r ss) (hsteps : StepsWF extra (runTrace r ss))
    (hnoload : ∀ s ∈ extra, s.stateLoad? = none) :
    ModelRunWF r (ss ++ extra) :=
  ⟨hwf.1, hwf.2.1,
    (stepsWF_append_iff ss extra (setupTrace r)).mpr ⟨hwf.2.2.1, hsteps⟩,
    stepsStateFaithful_append_noLoad hwf.2.2.2 hnoload⟩

/-- Extend `MatchesEventsAt` by an invisible prefix `pre` and one environment step `s` matching
`.env ev` with visible entries `v`. -/
theorem matchesEventsAt_snoc_env {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {initIds : Option BundlePreKeyIds} {tr : ExecTrace}
    {ss pre : List Step} {s : Step} {evs : List CliEvent} {ev : EnvEvent} {vis v : List VisEntry}
    (hme : MatchesEventsAt interp r S g initIds tr ss evs vis)
    (hpre : ∀ x ∈ pre, x.cls = .invisible)
    (hem : EnvMatches interp r S g (runSteps pre (runSteps ss tr)) s ev v) :
    MatchesEventsAt interp r S g initIds tr (ss ++ (pre ++ [s])) (evs ++ [.env ev]) (vis ++ v) := by
  have h : MatchesEventsAt interp r S g initIds tr (ss ++ pre ++ [s]) (evs ++ [.env ev]) (vis ++ v) :=
    matchesEventsAtM_snoc_env (m := .full) hme hpre hem
  simpa only [List.append_assoc] using h

theorem matchesEvents_snoc_env {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {ss pre : List Step} {s : Step}
    {evs : List CliEvent} {ev : EnvEvent} {vis v : List VisEntry}
    (hme : MatchesEvents interp r S g tr ss evs vis)
    (hpre : ∀ x ∈ pre, x.cls = .invisible)
    (hem : EnvMatches interp r S g (runSteps pre (runSteps ss tr)) s ev v) :
    MatchesEvents interp r S g tr (ss ++ (pre ++ [s])) (evs ++ [.env ev]) (vis ++ v) :=
  matchesEventsAt_snoc_env hme hpre hem

/-- Extends `Explains interp r S g ss vis evs` by an invisible-step prefix `pre` and an
environment step `s` with non-`rng`, non-`send` visible entries `v`. -/
theorem explains_snoc_env_with_pre {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss pre : List Step} {s : Step}
    {vis v : List VisEntry} {evs : List CliEvent} {ev : EnvEvent}
    (h : Explains interp r S g ss vis evs)
    (hpre_inv : ∀ x ∈ pre, x.cls = .invisible)
    (hpre_wf : StepsWF pre (runTrace r ss))
    (hs_pre : s.PreCond (runSteps pre (runTrace r ss)))
    (hs_lok : s.LocalOk (runSteps pre (runTrace r ss)))
    (hs_noload : s.stateLoad? = none)
    (hv : ∀ ve ∈ v, ve.kind ≠ .rng ∧ ve.kind ≠ .send)
    (hem : EnvMatches interp r S g (runSteps pre (runTrace r ss)) s ev v) :
    Explains interp r S g (ss ++ (pre ++ [s])) (vis ++ v) (evs ++ [.env ev]) :=
  ⟨h.1, ghostWF_append_nonRng h.2.1 hv,
    modelRunWF_append_noLoad h.2.2.1
      ((stepsWF_append_iff pre [s] (runTrace r ss)).mpr ⟨hpre_wf, hs_pre, hs_lok, trivial⟩)
      (fun x hx => (List.mem_append.mp hx).elim (fun hp => stateLoad_eq_none_of_invisible (hpre_inv x hp))
        (fun hs => List.mem_singleton.mp hs ▸ hs_noload)),
    matchesEvents_snoc_env h.2.2.2 hpre_inv hem⟩

theorem explains_snoc_env {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {s : Step}
    {vis v : List VisEntry} {evs : List CliEvent} {ev : EnvEvent}
    (h : Explains interp r S g ss vis evs)
    (hs_pre : s.PreCond (runTrace r ss))
    (hs_lok : s.LocalOk (runTrace r ss))
    (hs_noload : s.stateLoad? = none)
    (hv : ∀ ve ∈ v, ve.kind ≠ .rng ∧ ve.kind ≠ .send)
    (hem : EnvMatches interp r S g (runTrace r ss) s ev v) :
    Explains interp r S g (ss ++ [s]) (vis ++ v) (evs ++ [.env ev]) :=
  explains_snoc_env_with_pre (pre := []) h (by simp) trivial hs_pre hs_lok hs_noload hv hem

theorem explains_snoc_env_silent {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {s : Step}
    {vis : List VisEntry} {evs : List CliEvent} {ev : EnvEvent}
    (h : Explains interp r S g ss vis evs)
    (hs_pre : s.PreCond (runTrace r ss))
    (hs_lok : s.LocalOk (runTrace r ss))
    (hs_noload : s.stateLoad? = none)
    (hem : EnvMatches interp r S g (runTrace r ss) s ev []) :
    Explains interp r S g (ss ++ [s]) vis (evs ++ [.env ev]) := by
  simpa only [List.append_nil] using
    explains_snoc_env h hs_pre hs_lok hs_noload (by simp) hem

end Symbolic.Proofs.Swarm.UA.BI.Step
