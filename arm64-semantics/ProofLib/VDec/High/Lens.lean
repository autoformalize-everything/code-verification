/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.High.LensCore
public import ProofLib.VDec.Extract.StateSound
import ProofLib.Sep.Tactics

/-!
# Verified Struct & Slice Lenses over `VDec.Extract.State` (`VDec.High.Lens`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Re-exports the architecture-neutral lens library (`ProofLib.VDec.High.LensCore`)
  together with the ARM64 `AtomSep.SepProp` specialization `structOwn`.
-/

public section

set_option autoImplicit false

namespace VDec.High

open Arm64 AtomSep VDec.Extract

/-- Exclusive separation-logic ownership of a struct `s : S` at `base`, backed directly by
    `VDec.Extract.rwBytesOwn`. -/
@[expose] def structOwn {S : Type} (c : StructCodec S) (base : BitVec 64) (s : S) :
    AtomSep.SepProp :=
  rwBytesOwn base (c.encode s)

theorem structOwn_eq_rwBytesOwn {S : Type} (c : StructCodec S) (base : BitVec 64) (s : S) :
    structOwn c base s = rwBytesOwn base (c.encode s) := rfl

/-- Construct `structOwn` from full `ptsTo` ownership when every encoded byte is initialized. -/
theorem structOwn_of_ptsTo {S : Type} (c : StructCodec S) (base : BitVec 64) (s : S)
    (bs : List (BitVec 8)) (h : c.encode s = bs.map some) :
    ptsTo base .full bs ⊢ structOwn c base s := by
  rw [structOwn, h]
  exact ptsTo_to_rwBytesOwn base bs

/-- Recover full `ptsTo` ownership from `structOwn` when every encoded byte is initialized. -/
theorem ptsTo_of_structOwn {S : Type} (c : StructCodec S) (base : BitVec 64) (s : S)
    (bs : List (BitVec 8)) (h : c.encode s = bs.map some) :
    structOwn c base s ⊢ ptsTo base .full bs := by
  rw [structOwn, h]
  exact rwBytesOwn_to_ptsTo base bs

/-- Package `structOwn` as a singleton `rwRegionsOwn` state for `VDec.Extract.StateSound`. -/
theorem structOwn_to_rwRegionsOwn_singleton {S : Type} (c : StructCodec S)
    (base : BitVec 64) (s : S) :
    structOwn c base s ⊢ rwRegionsOwn [(base, c.encode s)] := by
  change rwBytesOwn base (c.encode s) ⊢ rwBytesOwn base (c.encode s) ∗ emp
  sep_perm

/-- Unpack a singleton `rwRegionsOwn` state back into `structOwn`. -/
theorem rwRegionsOwn_singleton_to_structOwn {S : Type} (c : StructCodec S)
    (base : BitVec 64) (s : S) :
    rwRegionsOwn [(base, c.encode s)] ⊢ structOwn c base s := by
  change rwBytesOwn base (c.encode s) ∗ emp ⊢ rwBytesOwn base (c.encode s)
  sep_perm


end VDec.High
