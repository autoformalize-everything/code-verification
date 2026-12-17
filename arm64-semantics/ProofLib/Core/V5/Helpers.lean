/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.Bytes
public import ProofLib.IPM.Memory

import ProofLib.Pure.BitOps.Arith
import ProofLib.Pure.Bytes
import ProofLib.Logic.SepPropCore
import ProofLib.Logic.WorldCore

/-!
# Common Pure, Byte-Encoding, & Separation-Logic Helpers (`ProofLib.Core.V5.Helpers`)

- **Layer / Role**: ISA-agnostic V5 proof helpers (`prooflib-core`, `Role::Proof`, zero `Arm64`
  imports, zero TCB edits).
- **Exports**:
  - **Pure bit-vector & little-endian byte helpers** (unqualified under `open ProofLib.Core.V5`):
    - `trunc32_zext64`: `(w.zeroExtend 64).truncate 32 = w` (`simp`-handled in V5 via
      `CorePureEval.bv32_trunc_zext64`; non-`@[simp]` in `AtomSep.Pure` to avoid breaking
      downstream `simp [...]; decide` proofs).
    - `bv64_add_ofNat`: `(a + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n)`.
    - `bv64_sub_ofNat`: `b ≤ a → BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b)`.
    - `leBytes64_len`: `(AsmCore.leBytes64 v).length = 8`.
    - `leBytes32_len`: `(AsmCore.leBytes32 v).length = 4`.
    - `leBytes128_append64`:
      `AsmCore.leBytes128 (q1 ++ q0) = AsmCore.leBytes64 q0 ++ AsmCore.leBytes64 q1`.
  - **`IpmLogic`-polymorphic separation-logic & memory helpers** (`protected` so opening both
    `AtomSep` and `ProofLib.Core.V5` resolves bare names unambiguously to `AtomSep.*`, while
    `V5.*` / `ProofLib.Core.V5.*` provides the carrier-polymorphic form):
    - `ProofLib.Core.V5.ptsToU64_to_uninit`, `ProofLib.Core.V5.ptsToU32_to_uninit`
    - `ProofLib.Core.V5.bupd_sep_pair`, `ProofLib.Core.V5.bupd_pair`
    - `ProofLib.Core.V5.ptsTo_split_prefix`, `ProofLib.Core.V5.ptsTo_split_at`
-/

set_option autoImplicit false

public section

namespace ProofLib.Core.V5

/-! ## 1. Pure Bit-Vector & Little-Endian Byte Helpers -/

/-- Truncating a zero-extended 32-bit word back to 32 bits recovers the original word
    (`(w.zeroExtend 64).truncate 32 = w`). -/
theorem trunc32_zext64 (w : BitVec 32) :
    (w.zeroExtend 64).truncate 32 = w :=
  AtomSep.Pure.trunc32_zext64 w

/-- Re-associate two natural-number additions on a 64-bit bit-vector into a single
    `BitVec.ofNat 64` offset:
    `(a + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n)`.
    Kept non-`@[simp]` to avoid unexpected pointer-offset re-association in general `simp` calls. -/
theorem bv64_add_ofNat (a : BitVec 64) (m n : Nat) :
    (a + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) :=
  AtomSep.Pure.bv64_add_ofNat a m n

/-- Subtract two `BitVec.ofNat 64` values when `b ≤ a` (no `< 2 ^ 64` upper bound required):
    `BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b)`.
    Kept non-`@[simp]` because it carries a side-condition `b ≤ a`. -/
theorem bv64_sub_ofNat {a b : Nat} (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) :=
  AtomSep.Pure.bv64_sub_ofNat hle

/-- Length of 64-bit little-endian byte encoding `AsmCore.leBytes64 v` is `8`. -/
theorem leBytes64_len (v : BitVec 64) :
    (AsmCore.leBytes64 v).length = 8 :=
  AtomSep.Pure.leBytes64_len v

/-- Length of 32-bit little-endian byte encoding `AsmCore.leBytes32 v` is `4`. -/
theorem leBytes32_len (v : BitVec 32) :
    (AsmCore.leBytes32 v).length = 4 :=
  AtomSep.Pure.leBytes32_len v

/-- Split a 128-bit little-endian encoding `AsmCore.leBytes128 (q1 ++ q0)` into low/high
    64-bit chunks `AsmCore.leBytes64 q0 ++ AsmCore.leBytes64 q1`. -/
theorem leBytes128_append64 (q1 q0 : BitVec 64) :
    AsmCore.leBytes128 (q1 ++ q0) = AsmCore.leBytes64 q0 ++ AsmCore.leBytes64 q1 :=
  AtomSep.Pure.leBytes128_append64 q1 q0

/-! ## 2. `IpmLogic`-Polymorphic Separation-Logic & Memory Helpers -/

/-- Reclaim an exclusive 64-bit cell (`ptsToU64G addr .full v`) into `L.ptsToUninit addr 8`
    via `L.bupd` (`|==>`). -/
protected theorem ptsToU64_to_uninit {Prop_ : Type} [L : AtomSep.IPM.IpmLogic Prop_]
    (addr : BitVec 64) (v : BitVec 64) :
    L.Entails (AtomSep.IPM.ptsToU64G (L := L) addr .full v) (L.bupd (L.ptsToUninit addr 8)) :=
  AtomSep.IPM.ptsToU64_to_uninit addr v

/-- Reclaim an exclusive 32-bit cell (`ptsToU32G addr .full v`) into `L.ptsToUninit addr 4`
    via `L.bupd` (`|==>`). -/
protected theorem ptsToU32_to_uninit {Prop_ : Type} [L : AtomSep.IPM.IpmLogic Prop_]
    (addr : BitVec 64) (v : BitVec 32) :
    L.Entails (AtomSep.IPM.ptsToU32G (L := L) addr .full v) (L.bupd (L.ptsToUninit addr 4)) :=
  AtomSep.IPM.ptsToU32_to_uninit addr v

/-- Combine two basic updates / view shifts (`|==>` / `L.bupd`) across a separating conjunction (`∗`). -/
protected theorem bupd_sep_pair {Prop_ : Type} [L : AtomSep.IPM.IpmLogic Prop_]
    {P1 Q1 P2 Q2 : Prop_}
    (h1 : L.Entails P1 (L.bupd Q1)) (h2 : L.Entails P2 (L.bupd Q2)) :
    L.Entails (L.sepConj P1 P2) (L.bupd (L.sepConj Q1 Q2)) :=
  AtomSep.bupd_sep_pairG h1 h2

/-- Combine two basic updates / view shifts (`|==>` / `L.bupd`) across a separating conjunction (`∗`)
    (canonical alias of `bupd_sep_pair`). -/
protected theorem bupd_pair {Prop_ : Type} [L : AtomSep.IPM.IpmLogic Prop_]
    {P1 Q1 P2 Q2 : Prop_}
    (h1 : L.Entails P1 (L.bupd Q1)) (h2 : L.Entails P2 (L.bupd Q2)) :
    L.Entails (L.sepConj P1 P2) (L.bupd (L.sepConj Q1 Q2)) :=
  AtomSep.bupd_sep_pairG h1 h2

/-- Split `L.ptsTo addr dq bs` into its length-`n` prefix `bs.take n` and remaining suffix `bs.drop n`. -/
protected theorem ptsTo_split_prefix {Prop_ : Type} [L : AtomSep.IPM.IpmLogic Prop_]
    {addr : BitVec 64} {dq : AtomSep.Dfrac} {bs : List (BitVec 8)} {n : Nat}
    (hn : n ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    L.ptsTo addr dq bs =
      L.sepConj (L.ptsTo addr dq (bs.take n))
        (L.ptsTo (addr + BitVec.ofNat 64 n) dq (bs.drop n)) :=
  AtomSep.ptsToG_split_prefix hn hbs

/-- Split `L.ptsTo addr dq bs` at index `n` into `bs.take n` and `bs.drop n`
    (canonical alias of `ptsTo_split_prefix`). -/
theorem ptsTo_split_at {Prop_ : Type} [L : AtomSep.IPM.IpmLogic Prop_]
    {addr : BitVec 64} {dq : AtomSep.Dfrac} {bs : List (BitVec 8)} {n : Nat}
    (hn : n ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    L.ptsTo addr dq bs =
      L.sepConj (L.ptsTo addr dq (bs.take n))
        (L.ptsTo (addr + BitVec.ofNat 64 n) dq (bs.drop n)) :=
  AtomSep.ptsToG_split_prefix hn hbs

end ProofLib.Core.V5
