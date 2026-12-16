/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# Architecture-Neutral Fractional Ownership & Ghost Names (`ProofLib.Core.Dfrac`)

- **Layer / Role**: Untrusted verification core leaf (`ProofLib:Proof`, zero ISA-specific or
  `Iris` imports).
- **Purpose**: Provides strictly positive fractions (`Carbon.Qp`), discardable fractions
  (`Carbon.Dfrac`, with `Dfrac.full`), and ghost-state identifiers (`Carbon.GName := Nat`) shared
  across ISA backends (such as `ProofLib.Logic.Core`) and architecture-neutral
  `VDecWorld` (`ProofLib.VDec.IR.World`).
-/

set_option autoImplicit false

public section

namespace AtomSep

/-! ## Positive Fractions (`Qp`) & Discardable Fractions (`Dfrac`) -/

/-- Strictly positive rational fraction (`0 < val`), used for fractional ownership assertions. -/
@[ext]
structure Qp where
  val : Rat
  pos : 0 < val
  deriving DecidableEq, Repr

instance : Inhabited Qp := ⟨⟨1, by decide⟩⟩

namespace Qp

/-- Full ownership fraction (`1`). -/
@[expose] def full : Qp := ⟨1, by decide⟩

/-- Half ownership fraction (`1 / 2`). -/
@[expose] def half : Qp := ⟨(1 : Rat) / 2, by grind⟩

/-- Sum of two positive fractions. -/
@[expose] def add (q1 q2 : Qp) : Qp :=
  ⟨q1.val + q2.val, by have h1 := q1.pos; have h2 := q2.pos; grind⟩

instance : HAdd Qp Qp Qp := ⟨Qp.add⟩

/-- Halve any positive fraction (`q = q.div2 + q.div2`). -/
@[expose] def div2 (q : Qp) : Qp :=
  ⟨q.val / 2, by have hq := q.pos; grind⟩

/-- Split a positive fraction into two equal halves. -/
@[expose] def split (q : Qp) : Qp × Qp := (q.div2, q.div2)

theorem add_comm (q1 q2 : Qp) : q1 + q2 = q2 + q1 := by
  ext; show q1.val + q2.val = q2.val + q1.val; grind

theorem add_assoc (q1 q2 q3 : Qp) : q1 + q2 + q3 = q1 + (q2 + q3) := by
  ext; show (q1.val + q2.val) + q3.val = q1.val + (q2.val + q3.val); grind

theorem eq_div2_add_div2 (q : Qp) : q = q.div2 + q.div2 := by
  ext; show q.val = q.val / 2 + q.val / 2; grind

theorem split_eq (q : Qp) : q.split.1 + q.split.2 = q :=
  (eq_div2_add_div2 q).symm

theorem full_eq_half_add_half : Qp.full = Qp.half + Qp.half := by
  ext; show (1 : Rat) = (1 : Rat) / 2 + (1 : Rat) / 2; grind

end Qp

/-- Discardable ownership fraction: either positive fraction `.own q` or persistent `.discarded`. -/
inductive Dfrac where
  | own (q : Qp)
  | discarded
  deriving DecidableEq, Repr, Inhabited

/-- Exclusive full ownership (`Dfrac.own Qp.full`). -/
abbrev Dfrac.full : Dfrac := Dfrac.own Qp.full

/-- Opaque ghost-location identifier for dynamic ghost heap assertions. -/
abbrev GName : Type := Nat

end AtomSep

namespace Carbon
export AtomSep (Qp Dfrac GName)

namespace Qp
export AtomSep.Qp (
  full half add div2 split
  add_comm add_assoc eq_div2_add_div2 split_eq full_eq_half_add_half
)
end Qp

namespace Dfrac
export AtomSep.Dfrac (own discarded full)
end Dfrac
end Carbon
