/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Accounting  -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.WordRAM.Form1.RestrictSupport  -- proof-setup: allow-public-import transitive signature types

/-!
# Form-1 bridge (G4): `SpaceInv` and `stepFuel_le`
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.ChainHalts

open _root_.MainSecurity (RAMSnapshot GameWireCodec stepFuel)
open OracleComp OracleSpec

variable {r : Nat}

/-- **Space invariant.** Touched cells lie in `[0, K]` plus at most `t` others. -/
@[expose] def SpaceInv (K t : Nat) (snap : RAMSnapshot r) : Prop :=
  ∃ X : Finset Nat, snap.touched ⊆ Finset.range (K + 1) ∪ X ∧ X.card ≤ t

theorem SpaceInv.empty (K : Nat) : SpaceInv K 0 (MainSecurity.RAMSnapshot.empty r) :=
  ⟨∅, by simp [MainSecurity.RAMSnapshot.empty], by simp⟩

theorem SpaceInv.card_le {K t : Nat} {snap : RAMSnapshot r} (h : SpaceInv K t snap) :
    snap.touched.card ≤ K + 1 + t := by
  obtain ⟨X, hX, hc⟩ := h
  have := (Finset.card_le_card hX).trans (Finset.card_union_le _ _)
  simp only [Finset.card_range] at this; omega

theorem SpaceInv.mono {K t t' : Nat} {snap : RAMSnapshot r} (h : SpaceInv K t snap) (ht : t ≤ t') :
    SpaceInv K t' snap :=
  let ⟨X, hX, hc⟩ := h; ⟨X, hX, hc.trans ht⟩

theorem stepFuel_le {ιG : Type} {G : OracleSpec ιG} (w tStep : Nat) (tStepK : List Nat)
    (game : GameWireCodec G) (t : G.Domain) : stepFuel w tStep tStepK game t ≤ tStep := by
  unfold stepFuel; split
  · exact le_rfl
  · exact min_le_left _ _

end Computational.Proofs.WordRAM.Form1.ChainHalts
