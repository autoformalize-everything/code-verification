/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.TraceExplanation
import DY.ALaCarte.Basic
import DY.Bytes.Basic
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Actions.Network
import Symbolic.Proofs.Swarm.CREF.GammaBridge
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil

/-!
# Kyber `Encap` and `SharedSecret` Concretization and Shape Inversion

Concretization, 13-functor `.shape` classification, and twin-inversion lemmas for `DY.PQKem`,
together with concretization of Bob's KEM share (`gamma_bobKemShare`).
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber

open DY ByteSpecs DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal (HwBytes)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol)
open DY.Libsignal.PQXDH (errToOption)
open DY.PQKem (kemEncap kemDecap kemPk kemRejKey)
open DY.BytesView (pack view_pack view?_pack_eq_none pack_ne_pack_of_proj_none)
open DY.ALaCarte.Container (PartialFunDep pack_view view_pack_cross)
open Symbolic.Swarm.CREF.TR (setupTr1 setupTr2 setupTr3 setupTr4 setupTr5)

/-! ## `PQKem` Term-Algebra Pack, View, and Injectivity Lemmas -/

private theorem pack_inj {F : Type → Type} [SubBytesFunctor F] [BytesFunctor.Has F]
    {x y : F Bytes} (h : pack x = pack y) : x = y := by
  have hv := congrArg (fun b : Bytes => b.view? F) h
  rwa [view_pack, view_pack, Option.some.injEq] at hv

theorem kemEncap_fst_eq_pack (pk e : Bytes) :
    (kemEncap pk e).1 = ({ pk := pk, entropy := e } : PQKem.Encap.SubF Bytes).pack := rfl

theorem kemEncap_snd_eq_pack (pk e : Bytes) :
    (kemEncap pk e).2 = ({ pk := pk, entropy := e } : PQKem.SharedSecret.SubF Bytes).pack := rfl

@[simp] theorem view_kemEncap_pack (x : PQKem.Encap.SubF Bytes) : x.pack.view? PQKem.Encap.SubF = some x :=
  view_pack x

@[simp] theorem view_kemSS_pack (x : PQKem.SharedSecret.SubF Bytes) : x.pack.view? PQKem.SharedSecret.SubF = some x :=
  view_pack x

@[simp] theorem view_kemRejKey_pack (x : PQKem.RejKey.SubF Bytes) : x.pack.view? PQKem.RejKey.SubF = some x :=
  view_pack x

theorem kemEncap_fst_inj {pk₁ e₁ pk₂ e₂ : Bytes} (h : (kemEncap pk₁ e₁).1 = (kemEncap pk₂ e₂).1) :
    pk₁ = pk₂ ∧ e₁ = e₂ := by cases pack_inj (F := PQKem.Encap.SubF) h; exact ⟨rfl, rfl⟩

theorem kemEncap_snd_inj {pk₁ e₁ pk₂ e₂ : Bytes} (h : (kemEncap pk₁ e₁).2 = (kemEncap pk₂ e₂).2) :
    pk₁ = pk₂ ∧ e₁ = e₂ := by cases pack_inj (F := PQKem.SharedSecret.SubF) h; exact ⟨rfl, rfl⟩

theorem kemRejKey_inj {sk₁ ct₁ sk₂ ct₂ : Bytes} (h : kemRejKey sk₁ ct₁ = kemRejKey sk₂ ct₂) :
    sk₁ = sk₂ ∧ ct₁ = ct₂ := by cases pack_inj (F := PQKem.RejKey.SubF) h; exact ⟨rfl, rfl⟩

theorem randTerm_inj {ts₁ sz₁ ts₂ sz₂ : Nat} (h : randTerm ts₁ sz₁ = randTerm ts₂ sz₂) :
    ts₁ = ts₂ ∧ sz₁ = sz₂ := by cases pack_inj (F := Random.Random) h; exact ⟨rfl, rfl⟩

@[simp] theorem kemDecap_kemEncap (sk e : Bytes) :
    kemDecap sk (kemEncap (kemPk sk) e).1 = some (kemEncap (kemPk sk) e).2 := by
  simp only [kemDecap, PQKem.CanPQKem.kemDecap, kemEncap, PQKem.CanPQKem.kemEncap,
    kemPk, PQKem.CanPQKem.kemPk, view_pack, ↓reduceIte]

theorem kemDecap_eq_some_iff {sk ct ss : Bytes} :
    kemDecap sk ct = some ss ↔ ∃ e : Bytes, ct = (kemEncap (kemPk sk) e).1 ∧ ss = (kemEncap (kemPk sk) e).2 := by
  constructor
  · intro h; dsimp only [kemDecap, PQKem.CanPQKem.kemDecap] at h
    have hct_pack := Bytes.pack_view? PQKem.Encap.SubF ct
    rcases hct : ct.view? PQKem.Encap.SubF with _ | ⟨pk, e⟩; · simp [hct] at h
    rw [hct] at h hct_pack; dsimp only at h
    have hpk_pack := Bytes.pack_view? PQKem.Pk.SubF pk
    rcases hpk : pk.view? PQKem.Pk.SubF with _ | ⟨sk'⟩; · simp [hpk] at h
    rw [hpk] at h hpk_pack; dsimp only at h
    split at h; swap; · cases h
    rename_i hsk; subst hsk; injection h with hss
    exact ⟨e, by rw [← hct_pack, ← hpk_pack]; rfl, by rw [← hss, ← hpk_pack]; rfl⟩
  · rintro ⟨e, rfl, rfl⟩; exact kemDecap_kemEncap sk e

theorem errToOption_kemDecap_eq_some_iff {sk ct ss : Bytes} :
    errToOption (kemDecap sk ct) = some ss ↔
      ∃ e : Bytes, ct = (kemEncap (kemPk sk) e).1 ∧ ss = (kemEncap (kemPk sk) e).2 :=
  kemDecap_eq_some_iff

unseal Bytes in @[simp] theorem view_litOf_kemPk_eq_none (v : HwBytes) : (litOf v).view? PQKem.Pk.SubF = none :=
  view?_pack_eq_none PQKem.Pk.SubF _

unseal Bytes in @[simp] theorem view_litOf_kemEncap_eq_none (v : HwBytes) : (litOf v).view? PQKem.Encap.SubF = none :=
  view?_pack_eq_none PQKem.Encap.SubF _

unseal Bytes in @[simp] theorem view_litOf_kemSS_eq_none (v : HwBytes) : (litOf v).view? PQKem.SharedSecret.SubF = none :=
  view?_pack_eq_none PQKem.SharedSecret.SubF _

unseal Bytes in @[simp] theorem view_litOf_random_eq_none (v : HwBytes) : (litOf v).view? Random.Random = none :=
  view?_pack_eq_none Random.Random _

unseal Bytes in @[simp] theorem view_litOf_kemRejKey_eq_none (v : HwBytes) : (litOf v).view? PQKem.RejKey.SubF = none :=
  view?_pack_eq_none PQKem.RejKey.SubF _

unseal Bytes in
@[simp] theorem rejKey_length_eq_32 (sk ct : Bytes) : (kemRejKey sk ct).length = 32 := by
  change (({ sk := sk, cipher := ct } : PQKem.RejKey.SubF Bytes).pack).length = 32
  rw [Bytes.length_eq_1, Bytes.rec_eq PQKem.RejKey.SubF.length BytesLength.funs]; rfl

unseal Bytes in
theorem view?_kemRejKey_disjoint (sk ct : Bytes) :
    (kemRejKey sk ct).view? Concat.Concat.SubF = none ∧
    (kemRejKey sk ct).view? DiffieHellman.DhPk.SubF = none ∧
    (kemRejKey sk ct).view? DiffieHellman.Dh.SubF = none ∧
    (kemRejKey sk ct).view? KdfExtract.KdfExtract.SubF = none ∧
    (kemRejKey sk ct).view? SymEnc.Enc.SubF = none ∧
    (kemRejKey sk ct).view? Trunc.Trunc8.SubF = none ∧
    (kemRejKey sk ct).view? Random.Random = none ∧
    (kemRejKey sk ct).view? PQKem.Pk.SubF = none ∧
    (kemRejKey sk ct).view? PQKem.Encap.SubF = none ∧
    (kemRejKey sk ct).view? PQKem.SharedSecret.SubF = none ∧
    (kemRejKey sk ct).view? X25519.Variant.SubF = none ∧
    (kemRejKey sk ct).view? TrWire.TrWireMsg.SubF = none := by
  change (({ sk := sk, cipher := ct } : PQKem.RejKey.SubF Bytes).pack).view? _ = _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact view?_pack_eq_none _ _

/-! ## `SubFunction` Instances and `gamma'` / `gamma` Unfold Lemmas -/

section SubFunctions
variable (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)

unseal Bytes in
instance subKemRej : Bytes.SubFunction (concretizeKemRej S) (concretizeAll i S g) :=
  @Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by
    simp only [concretizeAll, allFuns, kemFuns, Bytes.PartialFunction.combine_eq]; rfl⟩

theorem gamma'_pack_random (x : Random.Random Bytes) :
    gamma' i S g x.pack = concretizeRandom g x (fun y _ => gamma' i S g y) :=
  Bytes.rec_eq (concretizeRandom g) (concretizeAll i S g) x

theorem gamma'_kemEncap_of_len32 {pk e : Bytes} (h32 : (gamma i S g e).length = 32) :
    gamma' i S g (kemEncap pk e).1 =
      node (((i kyberEncapsSymbol [gamma i S g pk, gamma i S g e]).getD []).take 1568) (kemEncap pk e).1
        ({ pk := (gamma' i S g pk).shape, entropy := (gamma' i S g e).shape } : PQKem.Encap.SubF Bytes).pack
        [gamma' i S g pk, gamma' i S g e] := by
  rw [kemEncap_fst_eq_pack]; unfold gamma'
  rw [Bytes.rec_eq (concretizeKemEncap i) (concretizeAll i S g)]
  dsimp only [concretizeKemEncap]; change (if (gamma i S g e).length = 32 then _ else _) = _
  simp only [h32, ↓reduceIte]; rfl

private theorem gamma'_kemEncap_of_len_ne32 {pk e : Bytes} (hne : (gamma i S g e).length ≠ 32) :
    gamma' i S g (kemEncap pk e).1 = opaqueNode [] [gamma' i S g pk, gamma' i S g e] := by
  rw [kemEncap_fst_eq_pack]; unfold gamma'
  rw [Bytes.rec_eq (concretizeKemEncap i) (concretizeAll i S g)]
  dsimp only [concretizeKemEncap]; change (if (gamma i S g e).length = 32 then _ else _) = _
  simp only [hne, ↓reduceIte]

theorem gamma'_kemSS_of_len32 {pk e : Bytes} (h32 : (gamma i S g e).length = 32) :
    gamma' i S g (kemEncap pk e).2 =
      node (((i kyberEncapsSymbol [gamma i S g pk, gamma i S g e]).getD []).drop 1568) (kemEncap pk e).2
        ({ pk := (gamma' i S g pk).shape, entropy := (gamma' i S g e).shape } : PQKem.SharedSecret.SubF Bytes).pack
        [gamma' i S g pk, gamma' i S g e] := by
  rw [kemEncap_snd_eq_pack]; unfold gamma'
  rw [Bytes.rec_eq (concretizeKemSS i S) (concretizeAll i S g)]
  dsimp only [concretizeKemSS]; change (if (gamma i S g e).length = 32 then _ else _) = _
  simp only [h32, ↓reduceIte]; rfl

private theorem gamma'_kemSS_of_len_ne32 {pk e : Bytes} (hne : (gamma i S g e).length ≠ 32) :
    gamma' i S g (kemEncap pk e).2 = opaqueNode [] [gamma' i S g pk, gamma' i S g e] := by
  rw [kemEncap_snd_eq_pack]; unfold gamma'
  rw [Bytes.rec_eq (concretizeKemSS i S) (concretizeAll i S g)]
  dsimp only [concretizeKemSS]; change (if (gamma i S g e).length = 32 then _ else _) = _
  simp only [hne, ↓reduceIte]

theorem gamma_kemEncap_fst (pk e : Bytes) : gamma i S g (kemEncap pk e).1 =
    if (gamma i S g e).length = 32 then
      ((i kyberEncapsSymbol [gamma i S g pk, gamma i S g e]).getD []).take 1568
    else [] := by
  by_cases h32 : (gamma i S g e).length = 32 <;> simp only [h32, ↓reduceIte]
  · exact congrArg ConcretizedTerm.bytes (gamma'_kemEncap_of_len32 i S g (pk := pk) h32)
  · exact congrArg ConcretizedTerm.bytes (gamma'_kemEncap_of_len_ne32 i S g (pk := pk) h32)

theorem gamma_kemEncap_snd (pk e : Bytes) : gamma i S g (kemEncap pk e).2 =
    if (gamma i S g e).length = 32 then
      ((i kyberEncapsSymbol [gamma i S g pk, gamma i S g e]).getD []).drop 1568
    else [] := by
  by_cases h32 : (gamma i S g e).length = 32 <;> simp only [h32, ↓reduceIte]
  · exact congrArg ConcretizedTerm.bytes (gamma'_kemSS_of_len32 i S g (pk := pk) h32)
  · exact congrArg ConcretizedTerm.bytes (gamma'_kemSS_of_len_ne32 i S g (pk := pk) h32)

theorem gamma_kemPk_eq (sk : Bytes) : gamma i S g (kemPk sk) = S.kemPk (gamma i S g sk) := by
  unfold gamma gamma'
  change ((({ sk := sk } : PQKem.Pk.SubF Bytes).pack).rec (concretizeAll i S g)).bytes = _
  rw [Bytes.rec_eq (concretizeKemPk S) (concretizeAll i S g)]; rfl

theorem gamma_kemRejKey_eq (sk ct : Bytes) :
    gamma i S g (kemRejKey sk ct) = S.kemDecap (gamma i S g sk) (gamma i S g ct) := by
  unfold gamma gamma'
  change ((({ sk := sk, cipher := ct } : PQKem.RejKey.SubF Bytes).pack).rec (concretizeAll i S g)).bytes = _
  rw [Bytes.rec_eq (concretizeKemRej S) (concretizeAll i S g)]; rfl

end SubFunctions

/-! ## `assumedInjective` Characterization -/

local macro "close_ai_false" : tactic => `(tactic| (
  unfold assumedInjective
  rw [view?_pack_eq_none Random.Random, view?_pack_eq_none DiffieHellman.DhPk.SubF,
      view?_pack_eq_none DiffieHellman.Dh.SubF, view?_pack_eq_none KdfExtract.KdfExtract.SubF,
      view?_pack_eq_none SymEnc.Enc.SubF, view?_pack_eq_none Trunc.Trunc8.SubF,
      view?_pack_eq_none PQKem.Encap.SubF, view?_pack_eq_none PQKem.SharedSecret.SubF]
  rfl))

unseal Bytes in
@[simp] theorem assumedInjective_kemPk_eq_false (sk : Bytes) : assumedInjective (kemPk sk) = false := by
  change assumedInjective (({ sk := sk } : PQKem.Pk.SubF Bytes).pack) = false; close_ai_false

unseal Bytes in
@[simp] theorem assumedInjective_litOf_eq_false (v : HwBytes) : assumedInjective (litOf v) = false := by
  unfold litOf; close_ai_false

theorem assumedInjective_eq_true_iff (t : Bytes) : assumedInjective t = true ↔
      (∃ r : Random.Random Bytes, t.view? Random.Random = some r ∧ r.size ≠ 0) ∨
      (t.view? DiffieHellman.DhPk.SubF).isSome = true ∨
      (t.view? DiffieHellman.Dh.SubF).isSome = true ∨
      (t.view? KdfExtract.KdfExtract.SubF).isSome = true ∨
      (t.view? SymEnc.Enc.SubF).isSome = true ∨
      (t.view? Trunc.Trunc8.SubF).isSome = true ∨
      (t.view? PQKem.Encap.SubF).isSome = true ∨
      (t.view? PQKem.SharedSecret.SubF).isSome = true := by
  unfold assumedInjective; simp only [Bool.or_eq_true, or_assoc]; apply or_congr_left
  cases t.view? Random.Random <;> simp [bne_iff_ne]

/-! ## Shape Head Disjointness and `gamma'.shape` Classification -/

section ShapeInversion
variable (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)

unseal Bytes in
theorem shape_kemSS_ne_concat (pk e a b : Bytes) :
    (gamma' i S g (kemEncap pk e).2).shape ≠ (gamma' i S g (Concat.concat a b)).shape := by
  intro h
  have h1 : ((gamma' i S g (kemEncap pk e).2).shape).view? Concat.Concat.SubF = none := by
    by_cases h32 : (gamma i S g e).length = 32
    · rw [gamma'_kemSS_of_len32 i S g h32]; exact view?_pack_eq_none Concat.Concat.SubF _
    · rw [gamma'_kemSS_of_len_ne32 i S g h32]; exact view?_pack_eq_none Concat.Concat.SubF _
  have h2 : (gamma' i S g (Concat.concat a b)).shape =
      ({ lhs := (gamma' i S g a).shape, rhs := (gamma' i S g b).shape } : Concat.Concat.SubF Bytes).pack := by
    change ((({ lhs := a, rhs := b } : Concat.Concat.SubF Bytes).pack).rec (concretizeAll i S g)).shape = _
    rw [Bytes.rec_eq concretizeConcat (concretizeAll i S g)]; rfl
  have hv := congrArg (fun t : Bytes => t.view? Concat.Concat.SubF) h
  rw [h1, h2, view_pack] at hv; cases hv

unseal Bytes in
private theorem partialFunDep_shape_cases_step
    {F : Type → Type} [SubBytesFunctor F] [BytesFunctor.Has F] {M : Bytes → Prop}
    (pf : Bytes.PartialFunction F ConcretizedTerm) [Bytes.SubFunction pf (concretizeAll i S g)]
    (hstep : ∀ x : F Bytes, (gamma' i S g (pack x)).shape = (pf x (fun y _ => gamma' i S g y)).shape →
      M (pack x)) : PartialFunDep F (g := BytesF) M := fun x _ =>
  (BytesView.pack_eq_container_pack x) ▸ hstep x (by
    change ((pack x).rec (concretizeAll i S g)).shape = _
    rw [Bytes.rec_eq pf (concretizeAll i S g) x]; rfl)

/-- Canonical top-level forms of `(gamma' i S g u).shape`. -/
@[expose] def Gamma'ShapeClass (u : Bytes) : Prop :=
  (∃ v : HwBytes, (gamma' i S g u).shape = litOf v) ∨
  (∃ x : Literal.Literal.SubF Bytes, u = pack x ∧ (gamma' i S g u).shape = pack x) ∨
  (∃ r : Random.Random Bytes, r.size ≠ 0 ∧ u = pack r ∧ (gamma' i S g u).shape = pack r) ∨
  (∃ y : Concat.Concat.SubF Bytes, (gamma' i S g u).shape = pack y) ∨
  (∃ y : DiffieHellman.DhPk.SubF Bytes, (gamma' i S g u).shape = pack y) ∨
  (∃ y : DiffieHellman.Dh.SubF Bytes, (gamma' i S g u).shape = pack y) ∨
  (∃ y : KdfExtract.KdfExtract.SubF Bytes, (gamma' i S g u).shape = pack y) ∨
  (∃ y : SymEnc.Enc.SubF Bytes, (gamma' i S g u).shape = pack y) ∨
  (∃ y : Trunc.Trunc8.SubF Bytes, (gamma' i S g u).shape = pack y) ∨
  (∃ y : X25519.Variant.SubF Bytes, (gamma' i S g u).shape = pack y) ∨
  (∃ x : PQKem.Encap.SubF Bytes, u = x.pack ∧ (gamma i S g x.entropy).length = 32 ∧ (gamma' i S g u).shape =
      ({ pk := (gamma' i S g x.pk).shape, entropy := (gamma' i S g x.entropy).shape } : PQKem.Encap.SubF Bytes).pack) ∨
  (∃ x : PQKem.SharedSecret.SubF Bytes, u = x.pack ∧ (gamma i S g x.entropy).length = 32 ∧ (gamma' i S g u).shape =
      ({ pk := (gamma' i S g x.pk).shape, entropy := (gamma' i S g x.entropy).shape } : PQKem.SharedSecret.SubF Bytes).pack) ∨
  (∃ x : PQKem.RejKey.SubF Bytes, u = x.pack ∧ (gamma' i S g u).shape =
      ({ sk := (gamma' i S g x.sk).shape, cipher := (gamma' i S g x.cipher).shape } : PQKem.RejKey.SubF Bytes).pack) ∨
  (∃ y : TrWire.TrWireMsg.SubF Bytes, (gamma' i S g u).shape = pack y)

unseal Bytes in
private theorem pack_inj_step {SubF : Type → Type} [ALaCarte.FunctorSizeOf SubF]
    [ALaCarte.SubFunctorTC SubF BytesF] {M : Bytes → Prop} (v : SubF (ALaCarte.ContainerFor BytesF))
    (hm : M (ALaCarte.Container.pack SubF v)) :
    M (ALaCarte.Container.pack BytesF (ALaCarte.SubFunctorTC.inj (g := BytesF) v)) := by
  have hv : ALaCarte.Container.view BytesF (ALaCarte.Container.pack SubF v) =
      some (ALaCarte.SubFunctorTC.inj (g := BytesF) v) := by rw [view_pack_cross]; rfl
  have hp := pack_view (f := BytesF) (ALaCarte.Container.pack SubF v)
  rw [hv] at hp; exact hp ▸ hm

local macro "sh_lit " f:term : tactic =>
  `(tactic| exact pack_inj_step _ (partialFunDep_shape_cases_step _ _ _ $f (fun _ hsh => .inl ⟨_, hsh⟩) _ ‹_›))

local macro "sh_pos " f:term "," n:num : tactic =>
  `(tactic| exact pack_inj_step _ (partialFunDep_shape_cases_step _ _ _ $f
    (fun _ hsh => by unfold Gamma'ShapeClass; (iterate $n right); left; exact ⟨_, hsh⟩) _ ‹_›))

unseal Bytes in
theorem gamma'_shape_cases (u : Bytes) : Gamma'ShapeClass i S g u := by
  refine ALaCarte.Container.rec (f := BytesF) (motive := Gamma'ShapeClass i S g) ?_ u
  rintro ⟨⟨id, hid⟩, val⟩ rec
  match id with
  | 0 =>
    refine pack_inj_step _ (partialFunDep_shape_cases_step i S g (concretizeRandom g) ?_ val rec)
    intro x hsh; dsimp only [concretizeRandom] at hsh
    by_cases h0 : x.size = 0 <;> simp only [h0, ↓reduceIte] at hsh
    · exact .inl ⟨[], hsh⟩
    · exact .inr (.inr (.inl ⟨x, h0, rfl, hsh⟩))
  | 1 => rcases val with ⟨⟨sid, hsid⟩, v⟩; match sid with
    | 0 => exact pack_inj_step _ (partialFunDep_shape_cases_step i S g concretizeLit (fun x hsh => .inr (.inl ⟨x, rfl, hsh⟩)) v rec)
    | _ + 1 => omega
  | 2 => rcases val with ⟨⟨sid, hsid⟩, v⟩; match sid with | 0 => sh_pos concretizeConcat, 3 | _ + 1 => omega
  | 3 => rcases val with ⟨⟨sid, hsid⟩, v⟩; match sid with
    | 0 => sh_pos (concretizeDhPk i), 4 | 1 => sh_pos (concretizeDh i), 5 | _ + 2 => omega
  | 4 => rcases val with ⟨⟨sid, hsid⟩, v⟩; match sid with | 0 => sh_pos (concretizeKdf i), 6 | _ + 1 => omega
  | 5 => rcases val with ⟨⟨sid, hsid⟩, v⟩; match sid with | 0 => sh_pos (concretizeSym i), 7 | _ + 1 => omega
  | 6 => rcases val with ⟨⟨sid, hsid⟩, v⟩; match sid with | 0 => sh_pos concretizeTrunc, 8 | _ + 1 => omega
  | 7 => rcases val with ⟨⟨sid, hsid⟩, v⟩; match sid with | 0 => sh_pos (concretizeVariant i), 9 | _ + 1 => omega
  | 8 => rcases val with ⟨⟨sid, hsid⟩, v⟩; match sid with
    | 0 => sh_lit (concretizeKemPk S)
    | 1 =>
      refine pack_inj_step _ (partialFunDep_shape_cases_step i S g (concretizeKemEncap i) (fun x _ => ?_) v rec)
      by_cases h32 : (gamma i S g x.entropy).length = 32
      · unfold Gamma'ShapeClass; (iterate 10 right); left
        exact ⟨x, rfl, h32, congrArg ConcretizedTerm.shape (gamma'_kemEncap_of_len32 i S g (pk := x.pk) h32)⟩
      · exact .inl ⟨[], congrArg ConcretizedTerm.shape (gamma'_kemEncap_of_len_ne32 i S g (pk := x.pk) h32)⟩
    | 2 =>
      refine pack_inj_step _ (partialFunDep_shape_cases_step i S g (concretizeKemSS i S) (fun x _ => ?_) v rec)
      by_cases h32 : (gamma i S g x.entropy).length = 32
      · unfold Gamma'ShapeClass; (iterate 11 right); left
        exact ⟨x, rfl, h32, congrArg ConcretizedTerm.shape (gamma'_kemSS_of_len32 i S g (pk := x.pk) h32)⟩
      · exact .inl ⟨_, congrArg ConcretizedTerm.shape (gamma'_kemSS_of_len_ne32 i S g (pk := x.pk) h32)⟩
    | 3 =>
      refine pack_inj_step _ (partialFunDep_shape_cases_step i S g (concretizeKemRej S) (fun x hsh => ?_) v rec)
      unfold Gamma'ShapeClass; (iterate 12 right); left; exact ⟨x, rfl, hsh⟩
    | _ + 4 => omega
  | 9 => rcases val with ⟨⟨sid, hsid⟩, v⟩; match sid with
    | 0 => sh_lit (concretizeVk S) | 1 => sh_lit (concretizeSign S) | _ + 2 => omega
  | 10 => rcases val with ⟨⟨sid, hsid⟩, v⟩; match sid with
    | 0 => sh_lit (concretizeSpqrInit S) | 1 => sh_lit (concretizeSpqrSendState S)
    | 2 => sh_lit (concretizeSpqrSendKey S) | 3 => sh_lit (concretizeSpqrSendMsg S)
    | 4 => sh_lit (concretizeSpqrRecvState S) | 5 => sh_lit (concretizeSpqrRecvKey S)
    | 6 => sh_lit (concretizeSpqrChainKey S) | _ + 7 => omega
  | 11 => rcases val with ⟨⟨sid, hsid⟩, v⟩; match sid with
    | 0 =>
      refine pack_inj_step _ (partialFunDep_shape_cases_step i S g (concretizeTrWire g) (fun _ hsh => ?_) v rec)
      unfold Gamma'ShapeClass; (iterate 13 right); exact ⟨_, hsh⟩
    | _ + 1 => omega
  | _ + 12 => omega

unseal Bytes in
theorem shape_eq_randTerm_iff (u : Bytes) {ts sz : Nat} (hsz : sz ≠ 0) :
    (gamma' i S g u).shape = randTerm ts sz ↔ u = randTerm ts sz := by
  constructor
  · intro hsh
    have hr : ∃ r0 : Random.Random Bytes, randTerm ts sz = pack r0 := ⟨_, rfl⟩
    rcases hr with ⟨r0, hr0⟩
    rcases gamma'_shape_cases i S g u with
      ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
      ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩
    · rw [h, hr0] at hsh
      have hv2 := congrArg (fun b : Bytes => b.view? Random.Random) hsh; simp [view_pack] at hv2
    all_goals try (rw [h, hr0] at hsh; exact False.elim (pack_ne_pack_of_proj_none hsh))
    rwa [h] at hsh
  · rintro rfl; unfold randTerm; rw [gamma'_pack_random]; dsimp only [concretizeRandom]
    simp only [hsz, ↓reduceIte]; rfl

unseal Bytes in
theorem eq_kemSS_of_shape_eq_kemSS_len32 {u pk₁ e₁ : Bytes} (h32 : (gamma i S g e₁).length = 32)
    (hsh : (gamma' i S g u).shape = (gamma' i S g (kemEncap pk₁ e₁).2).shape) :
    ∃ pk₂ e₂ : Bytes, u = (kemEncap pk₂ e₂).2 ∧ (gamma i S g e₂).length = 32 ∧
      (gamma' i S g pk₂).shape = (gamma' i S g pk₁).shape ∧
      (gamma' i S g e₂).shape = (gamma' i S g e₁).shape := by
  rw [gamma'_kemSS_of_len32 i S g h32] at hsh; dsimp only [node] at hsh
  rcases gamma'_shape_cases i S g u with
    ⟨w, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
    ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨⟨pk', e'⟩, rfl, h32', h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩
  · rw [h] at hsh; have hv := congrArg (fun b : Bytes => b.view? PQKem.SharedSecret.SubF) hsh; simp at hv
  all_goals try (rw [h] at hsh; exact False.elim (pack_ne_pack_of_proj_none hsh))
  rw [h] at hsh; injection pack_inj (F := PQKem.SharedSecret.SubF) hsh with hp he
  exact ⟨pk', e', rfl, h32', hp, he⟩

theorem kemSS_rand32_twin_ts_eq {pk₁ pk₂ : Bytes} {ts₁ ts₂ : Nat}
    (h32₁ : (gamma i S g (randTerm ts₁ 32)).length = 32)
    (hsh : (gamma' i S g (kemEncap pk₁ (randTerm ts₁ 32)).2).shape =
           (gamma' i S g (kemEncap pk₂ (randTerm ts₂ 32)).2).shape) : ts₁ = ts₂ := by
  obtain ⟨_, _, hu_eq, _, _, he_sh⟩ := eq_kemSS_of_shape_eq_kemSS_len32 i S g h32₁ hsh.symm
  obtain ⟨_, rfl⟩ := kemEncap_snd_inj hu_eq
  have hsz : (32 : Nat) ≠ 0 := by decide
  rw [(shape_eq_randTerm_iff i S g (randTerm ts₁ 32) hsz).mpr rfl] at he_sh
  exact (randTerm_inj ((shape_eq_randTerm_iff i S g (randTerm ts₂ 32) hsz).mp he_sh)).1.symm

end ShapeInversion

/-! ## Bob's KEM Share Concretization -/

private theorem setup_pqpk_and_randoms (r : ProtocolSetup) (halice : r.alice ≠ r.bob) :
    setupPublic r 6 = kemPk (setupSecret r 4) ∧
    setupRandomsAt r = if r.withOpk then
        [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64), (22, 32)]
      else [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] := by
  have hs4 : setupSecret r 4 = randTerm 16 64 := by
    rw [setupSecret, Symbolic.Swarm.CREF.TR.setupRandoms_eq r halice]; cases r.withOpk <;> rfl
  have hlen4 : (setupTr4 r.alice r.bob).length = 22 := by
    simp only [setupTr4, setupTr3, setupTr2, setupTr1, Trace.append_eq_1, Trace.length_eq_1, Trace.length_eq_2]
  have hlen5 : (setupTr5 r.alice r.bob).length = 26 := by
    simp only [setupTr5, setupTr4, setupTr3, setupTr2, setupTr1, Trace.append_eq_1, Trace.length_eq_1, Trace.length_eq_2]
  have hr22 : List.range' 0 (22 - 0) = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] := rfl
  have hr26 : List.range' 0 (26 - 0) = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] := rfl
  constructor
  · rw [hs4, setupPublic, setupSent, Symbolic.Swarm.CREF.TR.setupTrace_eq r halice]
    cases r.withOpk <;>
      simp only [Bool.false_eq_true, ↓reduceIte, newIndices, Trace.length_eq_1, hlen4, hlen5,
        hr22, hr26, List.filterMap_cons, List.filterMap_nil] <;>
      (simp [Trace.getMessageSentAt_eq_1, setupTr5, setupTr4, setupTr3, setupTr2, setupTr1,
        Trace.append_eq_1, Trace.at?, Trace.at_eq_2, Trace.length_eq_1, Trace.length_eq_2]; rfl)
  · rw [setupRandomsAt, Symbolic.Swarm.CREF.TR.setupTrace_eq r halice]
    cases r.withOpk <;>
      simp only [Bool.false_eq_true, ↓reduceIte, newIndices, Trace.length_eq_1, hlen4, hlen5,
        hr22, hr26, List.filterMap_cons, List.filterMap_nil] <;>
      (simp [setupTr5, setupTr4, setupTr3, setupTr2, setupTr1, Trace.append_eq_1,
        Trace.at?, Trace.at_eq_2, Trace.length_eq_1, Trace.length_eq_2]; rfl)

theorem gamma_bobKemShare {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields} {x : PreKeyRep}
    (halice : r.alice ≠ r.bob) (hsetup : GhostAndSemMatchSetup interp r S g)
    (hnkm : ¬ KyberMismatchOn interp r S g p x)
    (hct_p : p.kyberCiphertext = some (kyberKey (gamma interp S g x.ct)))
    (hct_len : (gamma interp S g x.ct).length = 1568) :
    gamma interp S g ((errToOption (kemDecap (setupSecret r 4) x.ct)).getD
        (kemRejKey (setupSecret r 4) x.ct)) =
      (kyberDecapsBytes interp r (gamma interp S g x.ct)).getD [] := by
  obtain ⟨hp6, hrand⟩ := setup_pqpk_and_randoms r halice
  have hpk_gamma : gamma interp S g (kemPk (setupSecret r 4)) = r.opaqueBytes (setupPublic r 6) :=
    hp6 ▸ hsetup.2.1 r.pqpkPubTerm (by simp)
  cases hdec : errToOption (kemDecap (setupSecret r 4) x.ct) with
  | none =>
    have hs4 : setupSecret r 4 = randTerm 16 64 := by
      rw [setupSecret, Symbolic.Swarm.CREF.TR.setupRandoms_eq r halice]; cases r.withOpk <;> rfl
    have hg4 : gamma interp S g (setupSecret r 4) = secretBytes r 4 := by
      rw [hs4, show secretBytes r 4 = r.fresh 16 64 by unfold secretBytes; rw [hrand]; cases r.withOpk <;> rfl,
        ← hsetup.1 (16, 64) (by rw [hrand]; cases r.withOpk <;> simp)]
      unfold gamma randTerm; rw [gamma'_pack_random]; rfl
    dsimp only [Option.getD]; rw [gamma_kemRejKey_eq, hg4]; exact hsetup.2.2 _
  | some ss =>
    dsimp only [Option.getD]
    obtain ⟨eTerm, hct_eq, hss_eq⟩ := errToOption_kemDecap_eq_some_iff.mp hdec
    have hct_gamma : (if (gamma interp S g eTerm).length = 32 then
          ((interp kyberEncapsSymbol [r.opaqueBytes (setupPublic r 6), gamma interp S g eTerm]).getD []).take 1568
        else []) = gamma interp S g x.ct := by
      conv_rhs => rw [hct_eq, gamma_kemEncap_fst, hpk_gamma]
    have hss_gamma : gamma interp S g ss = if (gamma interp S g eTerm).length = 32 then
          ((interp kyberEncapsSymbol [r.opaqueBytes (setupPublic r 6), gamma interp S g eTerm]).getD []).drop 1568
        else [] := by rw [hss_eq, gamma_kemEncap_snd, hpk_gamma]
    have he_len : (gamma interp S g eTerm).length = 32 := by
      by_contra hne; simp only [hne, ↓reduceIte] at hct_gamma; rw [← hct_gamma] at hct_len; simp at hct_len
    simp only [he_len, ↓reduceIte] at hct_gamma hss_gamma
    have henc : kyberEncapsBytes interp r (gamma interp S g eTerm) =
        some (gamma interp S g x.ct, gamma interp S g ss) := by
      unfold kyberEncapsBytes; rw [show r.pqpkPubTerm = setupPublic r 6 from rfl]
      cases hout : interp kyberEncapsSymbol [r.opaqueBytes (setupPublic r 6), gamma interp S g eTerm] with
      | none => simp [hout] at hct_gamma; rw [hct_gamma] at hct_len; simp at hct_len
      | some out =>
        rw [hout] at hct_gamma hss_gamma; dsimp only [Option.getD] at hct_gamma hss_gamma
        rw [← hct_gamma, hss_gamma]; rfl
    have hdec_eq : kyberDecapsBytes interp r (gamma interp S g x.ct) = some (gamma interp S g ss) :=
      Classical.byContradiction fun hne => hnkm
        ⟨eTerm, gamma interp S g x.ct, gamma interp S g ss, by rw [hct_eq, ← hp6]; rfl, he_len, hct_p, henc, hne⟩
    rw [hdec_eq]

theorem kyberMismatchOn_congr_ct {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields} {x y : PreKeyRep} (h : x.ct = y.ct) :
    KyberMismatchOn interp r S g p x ↔ KyberMismatchOn interp r S g p y := by
  unfold KyberMismatchOn; rw [h]

end Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber
