/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Solvers
public meta import ProofLib.Solvers
public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Specifications.MainSecurity.RAMCore
public import Computational.Proofs.MainSecurity.BitCodecProofs  -- proof-setup: allow-public-import registers @[bound_simp]/@[bit_schema_simp] rules on BitCodec length lemmas
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import gsupp appears in exported @[supp_simp]/@[supp_inv] bridge lemmas
public import Computational.Proofs.WordRAM.Form1.RestrictSupport  -- proof-setup: allow-public-import supportWhere appears in exported @[supp_simp]/@[supp_inv] bridge lemmas

/-!
# WordRAM Bridge to `ProofLib.Solvers` (`ProofLibBridge`)

**Not trusted.** Connects the WordRAM / VCVio / `BitCodec` proof layers of `crypto-verification`
to the deterministic pure tactics of `ProofLib.Solvers`:

* **`@[supp_simp]` & `@[supp_inv]` (`supp_norm`, `supp_solve`, `supp_solve!`)**:
  registers `OracleComp.support` (`support_pure`, `mem_support_bind_iff`, `support_map`,
  `simulateQ_pure`, `simulateQ_bind`, `simulateQ_spec_query`), `StateT.run_*`, `supportWhere`,
  and `gsupp` simplification/transfer rules.
* **`@[bound_simp]` (`bound_norm`, `bound_solve`)**:
  registers `BitCodec` encoded bit-length lemmas, `wordsFor`, `Fits`, `RAMWordWindow`, and
  `RAMWidthOK` arithmetic helpers.
* **`@[bit_schema_simp]` & `BitSchema.ofBitCodec` (`bit_schema_solve`)**:
  bridges any `LawfulBitCodec α` to `AtomSep.Solvers.BitSchema α` and registers canonical
  `BitCodec` encoded-length equations.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec LawfulBitCodec Fits wordsFor RAMWidthOK RAMWordWindow)
open ReductionDsl (Sig Ty Iface)
open Computational.Proofs.MainSecurity.BitCodecProofs
  (encode_unit_length encode_bool_length encode_bitVec_length encode_uint8_length
   encode_prod_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard wireSpec gsupp)
open Computational.Proofs.WordRAM.Form1.RestrictSupport
  (supportWhere supportWhere_pure supportWhere_subset_support mem_supportWhere_bind)

namespace Computational.Proofs.WordRAM.ProofLibBridge

/-! ## 1. `OracleComp.support`, `StateT`, `supportWhere`, and `gsupp` Rules -/

@[supp_simp] theorem mem_support_pure_iff {ι α : Type} {spec : OracleSpec ι} (a x : α) :
    x ∈ support (pure a : OracleComp spec α) ↔ x = a := by
  simp only [support_pure, Set.mem_singleton_iff]

@[supp_simp] theorem mem_support_map_iff_bridge {ι α β : Type} {spec : OracleSpec ι}
    (f : α → β) (oa : OracleComp spec α) (y : β) :
    y ∈ support (f <$> oa) ↔ ∃ x ∈ support oa, f x = y := by
  simp only [support_map, Set.mem_image]

@[supp_simp] theorem mem_supportWhere_pure_iff {ι α : Type} {spec : OracleSpec ι}
    (P : ∀ q : spec.Domain, spec.Range q → Prop) (a x : α) :
    x ∈ supportWhere P (pure a : OracleComp (unifSpec + spec) α) ↔ x = a := by
  simp only [supportWhere_pure, Set.mem_singleton_iff]

@[supp_inv] theorem mem_support_of_mem_supportWhere {ι α : Type} {spec : OracleSpec ι}
    {P : ∀ q : spec.Domain, spec.Range q → Prop} {oa : OracleComp (unifSpec + spec) α} {x : α}
    (hx : x ∈ supportWhere P oa) : x ∈ support oa :=
  supportWhere_subset_support P oa hx

@[supp_simp] theorem mem_gsupp_pure_iff {S : Sig} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (A : AnsPred I) {α : Type} (a x : α) :
    x ∈ gsupp I A (pure a : OracleComp (unifSpec + wireSpec I) α) ↔ x = a := by
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_pure, OptionT.run_pure,
    support_pure, Set.mem_singleton_iff, Option.some.injEq]

@[supp_simp] theorem mem_gsupp_bind_iff {S : Sig} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (A : AnsPred I) {α β : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α)
    (k : α → OracleComp (unifSpec + wireSpec I) β) (y : β) :
    y ∈ gsupp I A (oa >>= k) ↔ ∃ x ∈ gsupp I A oa, y ∈ gsupp I A (k x) := by
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind,
    Option.elimM, mem_support_bind_iff]
  constructor
  · rintro ⟨ox, hx, hy⟩
    rcases ox with _ | x
    · simp only [Option.elim, support_pure, Set.mem_singleton_iff, reduceCtorEq] at hy
    · exact ⟨x, hx, hy⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨some x, hx, hy⟩

@[supp_simp] theorem mem_gsupp_map_iff {S : Sig} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (A : AnsPred I) {α β : Type}
    (f : α → β) (oa : OracleComp (unifSpec + wireSpec I) α) (y : β) :
    y ∈ gsupp I A (f <$> oa) ↔ ∃ x ∈ gsupp I A oa, f x = y := by
  rw [map_eq_bind_pure_comp, mem_gsupp_bind_iff]
  constructor
  · rintro ⟨x, hx, hy⟩
    simp only [Function.comp_apply, mem_gsupp_pure_iff] at hy
    exact ⟨x, hx, hy.symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simp only [Function.comp_apply, mem_gsupp_pure_iff]⟩

attribute [supp_simp]
  support_pure
  mem_support_bind_iff
  support_map
  simulateQ_pure
  simulateQ_bind
  simulateQ_spec_query
  OracleQuery.input_query
  OracleQuery.cont_query
  Set.mem_singleton_iff
  Set.mem_image
  Set.mem_iUnion
  StateT.run_pure
  StateT.run_bind
  StateT.run_map
  StateT.run_get
  StateT.run_set
  StateT.run_modify
  StateT.run_modifyGet
  StateT.run_mk
  StateT.run_lift
  id_map
  map_pure
  bind_map_left
  Prod.map
  id_eq
  supportWhere_pure
  mem_supportWhere_bind

/-! ## 2. `BitCodec`, `wordsFor`, `Fits`, and `RAMWidthOK` Bounds -/

@[bound_simp, bit_schema_simp] theorem encode_option_none_length {α : Type} [BitCodec α] :
    (BitCodec.encode (none : Option α)).length = 1 := rfl

@[bound_simp, bit_schema_simp] theorem encode_option_some_length {α : Type} [BitCodec α] (a : α) :
    (BitCodec.encode (some a)).length = (BitCodec.encode a).length + 1 := by
  change (false :: BitCodec.encode a).length = _
  simp only [List.length_cons]

@[bound_simp, bit_schema_simp] theorem encode_sum_inl_length {α β : Type} [BitCodec α] [BitCodec β]
    (a : α) : (BitCodec.encode (Sum.inl a : α ⊕ β)).length = (BitCodec.encode a).length + 1 := by
  change (false :: BitCodec.encode a).length = _
  simp only [List.length_cons]

@[bound_simp, bit_schema_simp] theorem encode_sum_inr_length {α β : Type} [BitCodec α] [BitCodec β]
    (b : β) : (BitCodec.encode (Sum.inr b : α ⊕ β)).length = (BitCodec.encode b).length + 1 := by
  change (true :: BitCodec.encode b).length = _
  simp only [List.length_cons]

@[bound_simp, bit_schema_simp] theorem encode_bytes_length_eq :
    ∀ bs : List (BitVec 8), (BitCodec.encode bs).length = 9 * bs.length + 1
  | [] => rfl
  | b :: tl => by
      change (true :: (BitCodec.encode b ++ BitCodec.encode tl)).length = 9 * (tl.length + 1) + 1
      simp only [List.length_cons, List.length_append, encode_bitVec_length, encode_bytes_length_eq tl]
      omega

@[bound_simp, bit_schema_simp] theorem encode_vector_bv8_length {ℓ : Nat}
    (v : List.Vector (BitVec 8) ℓ) : (BitCodec.encode v).length = 8 * ℓ := by
  rcases v with ⟨xs, hxs⟩
  change (xs.flatMap BitCodec.encode).length = 8 * ℓ
  subst hxs
  induction xs with
  | nil => rfl
  | cons b tl ih =>
      simp only [List.flatMap_cons, List.length_append, encode_bitVec_length, ih, List.length_cons]
      omega

attribute [bound_simp, bit_schema_simp]
  encode_unit_length
  encode_bool_length
  encode_bitVec_length
  encode_uint8_length
  encode_prod_length

@[bound_simp] theorem wordsFor_zero_left (n : Nat) : wordsFor 0 n = 0 := rfl

@[bound_simp] theorem wordsFor_zero_right (w : Nat) : wordsFor w 0 = 0 := by
  unfold wordsFor
  split
  · rfl
  · exact Nat.div_eq_of_lt (by omega)

theorem wordsFor_mono {w a b : Nat} (hab : a ≤ b) : wordsFor w a ≤ wordsFor w b := by
  unfold wordsFor
  split
  · exact Nat.le_refl 0
  · exact Nat.div_le_div_right (by omega)

theorem wordsFor_le_of_pos {w n : Nat} (hw : 0 < w) : wordsFor w n = (n + w - 1) / w := by
  unfold wordsFor
  have hne : w ≠ 0 := Nat.ne_of_gt hw
  simp only [hne, ↓reduceIte]

theorem fits_iff (w v : Nat) : Fits w v ↔ v < 2 ^ w := Iff.rfl

theorem fits_of_lt_of_le {w₁ w₂ v : Nat} (hv : v < 2 ^ w₁) (hw : w₁ ≤ w₂) : Fits w₂ v :=
  Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hw)

theorem ramWordWindow_ge_64 {w : Nat} (h : RAMWordWindow w) : 64 ≤ w := h.1

theorem ramWordWindow_le_192 {w : Nat} (h : RAMWordWindow w) : w ≤ 192 := h.2

/-! ## 3. Bridge from `LawfulBitCodec` to `AtomSep.Solvers.BitSchema` -/

/-- Lift any `LawfulBitCodec α` into an `AtomSep.Solvers.BitSchema Bool α` for `bit_schema_solve`. -/
@[expose] def bitSchemaOfBitCodec {α : Type} [BitCodec α] (hLaw : LawfulBitCodec α) :
    AtomSep.Solvers.BitSchema Bool α where
  encode := BitCodec.encode
  decode := BitCodec.decode
  roundtrip := hLaw

@[bit_schema_simp] theorem bitSchemaOfBitCodec_encode {α : Type} [BitCodec α]
    (hLaw : LawfulBitCodec α) (x : α) :
    (bitSchemaOfBitCodec hLaw).encode x = BitCodec.encode x := rfl

@[bit_schema_simp] theorem bitSchemaOfBitCodec_decode {α : Type} [BitCodec α]
    (hLaw : LawfulBitCodec α) (bs : List Bool) :
    (bitSchemaOfBitCodec hLaw).decode bs = BitCodec.decode bs := rfl

end Computational.Proofs.WordRAM.ProofLibBridge
