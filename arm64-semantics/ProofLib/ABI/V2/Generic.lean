/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# Architecture-Neutral Calling-Convention-Abstract Contracts (`ProofLib.ABI.V2.Generic`)

- **Layer / Role**: Untrusted verification core leaf (`ProofLib:Proof`, zero ISA-specific or
  `Iris` imports).
- **Purpose**: Extracts the ISA-agnostic procedure-boundary value representation (`AbiVal`),
  parameterized contract carrier (`GenericCallSpec`), and pure argument-list projection helpers
  (`CallSpec.listGetD`, `CallSpec.a64`, `CallSpec.a128`) so ISA backends (such as AArch64
  `ProofLib.ABI.V2.Contract`) share them without pulling in ISA-specific semantics.
-/

set_option autoImplicit false

public section

namespace AtomSep.ABI.V2

/-- Narrow register value passed across a procedure boundary (GPR 64-bit or SIMD 128-bit). -/
inductive AbiVal where
  | gpr  (v : BitVec 64)
  | simd (v : BitVec 128)
  deriving DecidableEq, Repr, Inhabited

/-- Project a 64-bit value from `AbiVal`. -/
@[expose, reducible] def AbiVal.as64 : AbiVal → BitVec 64
  | .gpr v => v
  | .simd v => v.truncate 64

/-- Project a 128-bit SIMD value from `AbiVal`. -/
@[expose, reducible] def AbiVal.as128 : AbiVal → BitVec 128
  | .simd v => v
  | .gpr v => v.zeroExtend 128

/-- Architecture-neutral calling-convention-abstract procedure contract parameterized by an
    ISA-specific calling-convention signature `Sig` and separation-logic carrier `Prop_`. -/
structure GenericCallSpec (Sig : Type) (Prop_ : Type) where
  sig  : Sig
  pre  : List AbiVal → Prop_
  post : List AbiVal → List AbiVal → Prop_

namespace CallSpec

/-- Total list indexing with a default element (reducible for ABI projection specs). -/
@[expose, reducible] def listGetD {α : Type _} : List α → Nat → α → α
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, d => listGetD xs n d
  | [], _, d => d

/-- Project the `i`-th 64-bit GPR argument/return value from `xs` (default `0#64`). -/
@[expose, reducible] def a64 (xs : List AbiVal) (i : Nat) : BitVec 64 :=
  (listGetD xs i (.gpr 0#64)).as64

/-- Project the `i`-th 128-bit SIMD argument/return value from `xs` (default `0#128`). -/
@[expose, reducible] def a128 (xs : List AbiVal) (i : Nat) : BitVec 128 :=
  (listGetD xs i (.simd 0#128)).as128

end CallSpec

end AtomSep.ABI.V2

