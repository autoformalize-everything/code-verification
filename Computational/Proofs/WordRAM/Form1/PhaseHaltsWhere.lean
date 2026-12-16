/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.ChainHalts  -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.WordRAM.Form1.PhaseOKHalts  -- proof-setup: allow-public-import transitive signature types

/-!
# Form-1 bridge: answer-restricted phase halting with space (`PhaseHaltsWhere`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.PhaseHaltsWhere

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMSnapshot ramRunPhase packBits
  RAMPhaseHalts)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_subset_support)
open Computational.Proofs.WordRAM.Form1.Accounting (ramRunPhase_acc)
open Computational.Proofs.WordRAM.Form1.ChainHalts (SpaceInv SpaceInv.card_le)
open OracleComp OracleSpec

variable {r : Nat} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- Short answer: query/answer encoding exceeds query encoding by at most `nAns` bits. -/
@[expose] def shortAns (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] (nAns : Nat) :
    ∀ q : spec.Domain, spec.Range q → Prop :=
  fun q a => (BitCodec.encode (⟨q, a⟩ : Σ q' : spec.Domain, spec.Range q')).length ≤
    (BitCodec.encode q).length + nAns

/-- `RAMPhaseHalts` over the answer-restricted support `supportWhere P`. -/
@[expose] def RAMPhaseHaltsWhere (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : ∀ q : spec.Domain, spec.Range q → Prop) (w : Nat) (M : RAMMacros) (p : RAMProgram r)
    (T Q S : Nat) (post : List Bool → RAMSnapshot r → Prop) (snap : RAMSnapshot r)
    (bs : List Bool) : Prop :=
  ∀ o ∈ supportWhere P (ramRunPhase (spec := spec) w M p T snap bs),
    ∃ out c, o = some (out, c) ∧ c.time ≤ T ∧ c.queries ≤ Q ∧ c.touched.card ≤ S ∧
      post out ⟨c.data, c.touched⟩

/-- At the short-answer restriction this is, by definition, the trusted `RAMPhaseHalts … nAns`. -/
theorem ramPhaseHalts_iff_where_short (w : Nat) (M : RAMMacros) (p : RAMProgram r)
    (T Q S nAns : Nat) (post : List Bool → RAMSnapshot r → Prop) (snap : RAMSnapshot r)
    (bs : List Bool) :
    RAMPhaseHalts spec w M p T Q S nAns post snap bs ↔
      RAMPhaseHaltsWhere spec (shortAns spec nAns) w M p T Q S post snap bs := Iff.rfl

/-- Restricted totality plus `SpaceInv K t` gives `RAMPhaseHaltsWhere` and `SpaceInv K (t + T)`. -/
theorem phaseHaltsWhere_of_totalWhere (P : ∀ q : spec.Domain, spec.Range q → Prop)
    {w : Nat} {M : RAMMacros} {p : RAMProgram r} {K t T S : Nat}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hK : (packBits w bs).length ≤ K) (hS : K + 1 + t + T ≤ S) (hinv : SpaceInv K t snap)
    (h : ∀ o ∈ supportWhere P (ramRunPhase (spec := spec) w M p T snap bs),
      ∃ out c, o = some (out, c) ∧ post out ⟨c.data, c.touched⟩) :
    RAMPhaseHaltsWhere spec P w M p T T S (fun out s => post out s ∧ SpaceInv K (t + T) s)
      snap bs := by
  intro o ho
  obtain ⟨out, c, rfl, hpost⟩ := h _ ho
  obtain ⟨hT, hq, X, hX, hXc⟩ :=
    ramRunPhase_acc (spec := spec) w M p T snap bs out c (supportWhere_subset_support P _ ho)
  obtain ⟨Y, hY, hYc⟩ := hinv
  have hinv' : SpaceInv K (t + T) ⟨c.data, c.touched⟩ := ⟨Y ∪ X, fun x hx => by
    have hx' := hX hx; simp only [Finset.mem_union, Finset.mem_range] at hx' ⊢
    rcases hx' with (hs | hr) | hx'
    · have := hY hs; simp only [Finset.mem_union, Finset.mem_range] at this; tauto
    · left; omega
    · tauto, (Finset.card_union_le Y X).trans (by omega)⟩
  have hcard := hinv'.card_le; simp only at hcard
  exact ⟨out, c, rfl, hT, by omega, by omega, hpost, hinv'⟩

end Computational.Proofs.WordRAM.Form1.PhaseHaltsWhere
