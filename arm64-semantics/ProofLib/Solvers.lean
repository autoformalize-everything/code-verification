/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import ProofLib.Solvers.ListSliceLemmas
public import ProofLib.Solvers.ListSlice
public import ProofLib.Solvers.NatAlgebraLemmas
public import ProofLib.Solvers.NatAlgebra
public import ProofLib.Solvers.CondNormLemmas
public import ProofLib.Solvers.CondNorm
public import ProofLib.Solvers.ListSumLemmas
public import ProofLib.Solvers.ListSum
public import ProofLib.Solvers.EncCursorLemmas
public import ProofLib.Solvers.EncCursor
public import ProofLib.Solvers.BoundSolveLemmas
public import ProofLib.Solvers.BoundSolve
public import ProofLib.Solvers.BitSchemaLemmas
public import ProofLib.Solvers.BitSchema
public import ProofLib.Solvers.SupportSolveLemmas
public import ProofLib.Solvers.SupportSolve
public meta import ProofLib.Solvers.ListSlice
public meta import ProofLib.Solvers.NatAlgebra
public meta import ProofLib.Solvers.CondNorm
public meta import ProofLib.Solvers.ListSum
public meta import ProofLib.Solvers.EncCursor
public meta import ProofLib.Solvers.BoundSolve
public meta import ProofLib.Solvers.BitSchema
public meta import ProofLib.Solvers.SupportSolve

/-!
# Deterministic Pure Solvers Umbrella (`ProofLib.Solvers`)

- **Layer / Role**: Untrusted deterministic solver suite (`ProofLib:Proof`, zero extra axioms,
  zero Mathlib/ISA/SepProp imports).
- **Purpose**: Re-exports deterministic non-BV, non-SMT solvers for pure structural and algebraic
  obligations:
  - `ProofLib.Solvers.ListSlice`: piece-table / segment-interval solver `list_solve` and
    normalizer `list_norm` for `List` / byte-slice / `readSlice` / `writeSlice` / `set` /
    `replicate` / `map` / indexing / little-endian roundtrip goals.
  - `ProofLib.Solvers.NatAlgebra`: Mathlib-free zero-axiom reflective commutative semiring/ring
    & modular polynomial normalizer (`nat_ring`) and radix-`2^k` Euclidean `div`/`mod`/shift/mask
    & alignment solver (`nat_divmod`).
  - `ProofLib.Solvers.CondNorm`: hypothesis-aware `ite`/`dite`/`cond` pruner, non-unfolding
    `Bool`↔`Prop` reflector, and `Option`/`Except`/`Prod` monadic inverter (`cond_norm`,
    `cond_solve`, `cond_solve!`).
  - `ProofLib.Solvers.ListSum`: linear functional normalizer for `List.sum`, `map`, `filter`,
    `flatMap`, `take`, `drop`, and `length` (`list_sum_solve`).
  - `ProofLib.Solvers.EncCursor`: relational `Specs.Codec.Enc` combinator & prefix-cursor
    wire-framing solver (`enc_cursor_norm`, `enc_cursor_solve`, `cursor_solve`).
  - `ProofLib.Solvers.BoundSolve`: deterministic `Nat` monotone-inequality & `2^k` budget
    solver (`bound_norm`, `bound_solve`, `@[bound_simp]`).
  - `ProofLib.Solvers.BitSchema`: declarative prefix-free bit/byte wire schema combinators
    (`BitSchema`) and roundtrip/uniqueness/length solver (`bit_schema_norm`, `bit_schema_solve`,
    `@[bit_schema_simp]`).
  - `ProofLib.Solvers.SupportSolve`: meta-level support-membership & invariant-propagation
    solver over open Lean terms (`supp_norm`, `supp_solve`, `supp_solve!`, `@[supp_simp]`,
    `@[supp_inv]`).
-/
