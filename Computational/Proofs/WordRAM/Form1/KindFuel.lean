/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.ChainFromPhases  -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.IntermediateSpecs.MainSecurity.RAMNative  -- proof-setup: allow-public-import

/-!
# Form-1: per-kind handler fuels (`tStepK ≠ []`) — transducer, `PhaseOKG` monotonicity, budget packaging
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.KindFuel

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMSnapshot GameWireCodec
  OracleRAMTransducer TwoStageRAMTransducer stepFuel runnerIOK)
open _root_.MainSecurity.RAMBound (RAMKindBudget RAMKindBudget2 ramKindIO)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG)
open OracleComp OracleSpec

/-- `P` with per-kind handler fuels `ks` (programs and uniform fuels unchanged). -/
@[expose] def withKindFuels (P : OracleRAMTransducer) (ks : List Nat) : OracleRAMTransducer :=
  { P with tStepK := ks }

@[simp] theorem withKindFuels_tStep (P : OracleRAMTransducer) (ks : List Nat) :
    (withKindFuels P ks).tStep = P.tStep := rfl

@[simp] theorem withKindFuels_tInit (P : OracleRAMTransducer) (ks : List Nat) :
    (withKindFuels P ks).tInit = P.tInit := rfl

@[simp] theorem withKindFuels_tFin (P : OracleRAMTransducer) (ks : List Nat) :
    (withKindFuels P ks).tFin = P.tFin := rfl

@[simp] theorem withKindFuels_descBits (P : OracleRAMTransducer) (ks : List Nat) :
    (withKindFuels P ks).descBits = P.descBits := rfl

theorem stepFuel_cons {ιG : Type} {G : OracleSpec ιG} (w tStep a : Nat) (l : List Nat)
    (game : GameWireCodec G) (t : G.Domain) :
    stepFuel w tStep (a :: l) game t =
      min tStep ((a :: l).getD (game.kind t) tStep +
        runnerIOK * ((game.encQ t).length / w + 1)) := rfl

theorem le_stepFuel {ιG : Type} {G : OracleSpec ιG} {w tStep : Nat} {ks : List Nat}
    {game : GameWireCodec G} {t : G.Domain} {f : Nat} (h1 : f ≤ tStep)
    (h2 : f ≤ ks.getD (game.kind t) tStep + runnerIOK * ((game.encQ t).length / w + 1)) :
    f ≤ stepFuel w tStep ks game t := by
  cases ks with | nil => exact h1 | cons _ _ => exact le_min h1 h2

theorem stepFuel_le' {ιG : Type} {G : OracleSpec ιG} (w tStep : Nat) (ks : List Nat)
    (game : GameWireCodec G) (t : G.Domain) : stepFuel w tStep ks game t ≤ tStep := by
  cases ks with | nil => exact le_rfl | cons _ _ => exact min_le_left _ _

theorem phaseOKG_mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (p : RAMProgram numRegs) {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    (snap : RAMSnapshot numRegs) (bs : List Bool) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOKG w M enc A p fuel snap bs cm ρ m Rel) :
    PhaseOKG w M enc A p fuel' snap bs cm ρ m Rel := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    h1, h2, h3, h4, h5, h6, h7, by omega, h9⟩

theorem ramKindBudget_two (P : OracleRAMTransducer) (a b w n : Nat) (counts : Fin 2 → Nat)
    (steps : Nat)
    (h : P.tInit + counts 0 * (a + ramKindIO w n) + counts 1 * (b + ramKindIO w n) + P.tFin ≤
      steps) :
    RAMKindBudget (withKindFuels P [a, b]) w n 2 counts steps := by
  refine ⟨rfl, ?_⟩; rw [Fin.sum_univ_two]
  change P.tInit + (counts 0 * (a + ramKindIO w n) + counts 1 * (b + ramKindIO w n)) + P.tFin ≤
    steps
  omega

/-- Two-stage transducer with per-kind Stage-1 / Stage-2 handler fuels. -/
@[expose] def withKindFuels2 (P : TwoStageRAMTransducer) (ksPre ksPost : List Nat) :
    TwoStageRAMTransducer :=
  { P with tPreK := ksPre, tPostK := ksPost }

theorem ramKindBudget2_withKindFuels2 (P : TwoStageRAMTransducer) (ksPre ksPost : List Nat)
    (w n K : Nat) (counts : Fin K → Nat) (steps : Nat) (hlen1 : ksPre.length = K)
    (hlen2 : ksPost.length = K)
    (h : P.tInit + P.tCD + P.tRes + P.tFin +
      (∑ k : Fin K, counts k * (max (ksPre.getD k.val 0) (ksPost.getD k.val 0) + ramKindIO w n))
      ≤ steps) :
    RAMKindBudget2 (withKindFuels2 P ksPre ksPost) w n K counts steps :=
  ⟨hlen1, hlen2, h⟩

theorem ramKindBudget2_two (P : TwoStageRAMTransducer) (a₁ b₁ a₂ b₂ w n : Nat)
    (counts : Fin 2 → Nat) (steps : Nat)
    (h : P.tInit + P.tCD + P.tRes + P.tFin + counts 0 * (max a₁ a₂ + ramKindIO w n) +
      counts 1 * (max b₁ b₂ + ramKindIO w n) ≤ steps) :
    RAMKindBudget2 (withKindFuels2 P [a₁, b₁] [a₂, b₂]) w n 2 counts steps := by
  refine ⟨rfl, rfl, ?_⟩; rw [Fin.sum_univ_two]
  change P.tInit + P.tCD + P.tRes + P.tFin +
    (counts 0 * (max a₁ a₂ + ramKindIO w n) + counts 1 * (max b₁ b₂ + ramKindIO w n)) ≤ steps
  omega

end Computational.Proofs.WordRAM.Form1.KindFuel
