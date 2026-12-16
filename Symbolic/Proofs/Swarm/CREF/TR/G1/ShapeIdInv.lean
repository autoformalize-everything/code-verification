/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.Concretization
public import Symbolic.Specifications.Refinement.ModelTraces
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DyLeanLemmas.DY.Bytes.Basic
import Symbolic.Proofs.Swarm.CREF.Prelude

/-!
# Double Ratchet Term Shape-Identity Closure

Defines `TermShapeId` (terms whose `.shape` under `gamma'` is identically `u` for all `(i, S, g)`)
and proves closure over Double Ratchet term constructors (`Literal`, `randTerm 32`, `dhPk`, `dh`,
and `normalizeX25519Key`).
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1

open DY.Bytes.PartialFunction (combine_eq)

cref_open
open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal (HwBytes)
open CryptoProofLib.Refinement (ExternInterpretation)

unseal DY.Bytes in
private theorem rec_all {SubF : Type → Type} [SubBytesFunctor SubF] [BytesFunctor.Has SubF]
    (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (gF : DY.Bytes.PartialFunction SubF ConcretizedTerm)
    (hsub : DY.Bytes.SubFunction gF (concretizeAll i S g)) (x : SubF DY.Bytes) :
    gamma' i S g (BytesView.pack x) = gF x (fun y _ => gamma' i S g y) :=
  DY.Bytes.rec_eq gF (concretizeAll i S g) x

unseal DY.Bytes in
local macro "mk_sub_c" : term =>
  `(@DY.Bytes.SubFunction.mk _ _ _ _ _ _ _
    ⟨fun _ _ => by simp only [concretizeAll, allFuns, litFuns, dhFuns, x25519Funs, combine_eq]; rfl⟩)

/-- A term `u : DY.Bytes` whose `.shape` under `gamma'` is identically `u` for all `(i, S, g)`. -/
abbrev TermShapeId (u : DY.Bytes) : Prop := ∀ i S g, (gamma' i S g u).shape = u

unseal DY.Bytes in
theorem termShapeId_literalToBytes (b : ByteArray) : TermShapeId (Literal.literalToBytes b) := by
  intro i S g
  exact congrArg ConcretizedTerm.shape <| rec_all i S g concretizeLit mk_sub_c
    ({ lit := b } : DY.Literal.Literal.SubF DY.Bytes)

theorem termShapeId_litOf (v : HwBytes) : TermShapeId (litOf v) := termShapeId_literalToBytes _

unseal DY.Bytes in
theorem termShapeId_randTerm_of_ne_zero (t n : Nat) (hn : n ≠ 0) : TermShapeId (randTerm t n) := by
  intro i S g
  unfold randTerm
  rw [rec_all i S g (concretizeRandom g) mk_sub_c]
  simp [concretizeRandom, hn]; rfl

theorem termShapeId_randTerm32 (t : Nat) : TermShapeId (randTerm t 32) :=
  termShapeId_randTerm_of_ne_zero t 32 (by decide)

unseal DY.Bytes in
private theorem shape_dhPk_sid (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (sk : DY.Bytes) : (gamma' i S g (dhPk sk)).shape = dhPk (gamma' i S g sk).shape :=
  congrArg ConcretizedTerm.shape <| rec_all i S g (concretizeDhPk i) mk_sub_c
    ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)

theorem termShapeId_dhPk {sk : DY.Bytes} (hsk : TermShapeId sk) : TermShapeId (dhPk sk) :=
  fun i S g => (shape_dhPk_sid i S g sk).trans (congrArg dhPk (hsk i S g))

unseal DY.Bytes in
private theorem termShapeId_dh_pack {pk sk : DY.Bytes} (hpk : TermShapeId pk)
    (hsk : TermShapeId sk) :
    TermShapeId (({ pk := pk, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) := fun i S g => by
  have h := congrArg ConcretizedTerm.shape <| rec_all i S g (concretizeDh i) mk_sub_c
    ({ pk := pk, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes)
  dsimp only [concretizeDh] at h; rw [h, hpk i S g, hsk i S g]; rfl

theorem termShapeId_dh {pk sk : DY.Bytes} (hpk : TermShapeId pk) (hsk : TermShapeId sk) :
    TermShapeId (DY.DiffieHellman.dh pk sk) := by
  dsimp only [CanDH.dh]
  have hv := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF pk
  cases hview : pk.view? DY.DiffieHellman.DhPk.SubF with
  | none => exact termShapeId_dh_pack hpk hsk
  | some y =>
    rw [hview] at hv; dsimp only at hv; rcases y with ⟨sk2⟩
    have hsk2 : TermShapeId sk2 := fun i S g => by
      have h2 := hpk i S g; rw [← hv] at h2
      change (gamma' i S g (dhPk sk2)).shape = dhPk sk2 at h2
      rw [shape_dhPk_sid] at h2
      have h3 := congrArg (·.view? DY.DiffieHellman.DhPk.SubF) h2
      change DY.Bytes.view? (({ sk := (gamma' i S g sk2).shape } :
        DY.DiffieHellman.DhPk.SubF DY.Bytes).pack) _ =
        DY.Bytes.view? (({ sk := sk2 } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack) _ at h3
      rw [DY.BytesView.view_pack, DY.BytesView.view_pack, Option.some.injEq] at h3
      exact congrArg DY.DiffieHellman.DhPk.SubF.sk h3
    by_cases hle : sk ≤ sk2 <;> simp only [hle, ↓reduceIte]
    · exact termShapeId_dh_pack (termShapeId_dhPk hsk2) hsk
    · exact termShapeId_dh_pack (termShapeId_dhPk hsk) hsk2

unseal DY.Bytes in
theorem shape_variant_pack_sid (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.X25519.Variant.SubF DY.Bytes) :
    (gamma' i S g x.pack).shape =
      ({ key := (gamma' i S g x.key).shape, variation := x.variation, torsion := x.torsion } :
        DY.X25519.Variant.SubF DY.Bytes).pack :=
  congrArg ConcretizedTerm.shape <| rec_all i S g (concretizeVariant i) mk_sub_c x

theorem termShapeId_x25519Key {pk : DY.Bytes} (hpk : TermShapeId pk) :
    TermShapeId (DY.X25519.normalizeX25519Key pk) := by
  unfold DY.X25519.normalizeX25519Key
  have hv := DY.Bytes.pack_view? DY.X25519.Variant.SubF pk
  cases hview : pk.view? DY.X25519.Variant.SubF with
  | none => exact hpk
  | some x =>
    rw [hview] at hv; dsimp only at hv; intro i S g
    have h1 := hpk i S g; rw [← hv, shape_variant_pack_sid] at h1
    have h2 := congrArg (·.view? DY.X25519.Variant.SubF) h1
    rw [DY.BytesView.view_pack, DY.BytesView.view_pack, Option.some.injEq] at h2
    exact congrArg DY.X25519.Variant.SubF.key h2

end Symbolic.Swarm.CREF.TR.G1
