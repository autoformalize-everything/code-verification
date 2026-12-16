/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.F128.F128TruncPure
public import VerifiedLibraries.MuslRust.Proofs.F128.F128TruncD
public import VerifiedLibraries.MuslRust.Proofs.F128.F128TruncS

/-!
# IEEE-754 `binary128` Narrowing Conversions Bundle (`__trunctfdf2`, `__trunctfsf2`)

Combines the placement-generic proofs from `F128TruncD` (`__trunctfdf2`) and
`F128TruncS` (`__trunctfsf2`) into a single `F128TruncIface`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

public section

/-- Persistent code context for `__trunctfdf2` and `__trunctfsf2`. -/
@[expose] def f128TruncCodeCtx (pl : LinkPlacement) : SepProp :=
  trunctfdf2CodeCtx pl ∗
  trunctfsf2CodeCtx pl

instance instSepPersistentF128TruncCodeCtx (pl : LinkPlacement) :
    SepPersistent (f128TruncCodeCtx pl) := by
  unfold f128TruncCodeCtx; infer_instance

/-- Placement conditions for `__trunctfdf2` and `__trunctfsf2`. -/
@[expose] def F128TruncPlacement (pl : LinkPlacement) : Prop :=
  Trunctfdf2Placement pl ∧
  Trunctfsf2Placement pl

/-- Existential interface bundle for `__trunctfdf2` and `__trunctfsf2`. -/
structure F128TruncIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  trunctfdf2_ok : AbiCallOk onExit (pl.symAddr "__trunctfdf2") Ctx trunctfdf2Spec
  trunctfsf2_ok : AbiCallOk onExit (pl.symAddr "__trunctfsf2") Ctx trunctfsf2Spec

attribute [instance] F128TruncIface.isPers

/-- Build `F128TruncIface` from `F128TruncPlacement`. -/
def mkF128TruncIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : F128TruncPlacement pl) : F128TruncIface onExit pl where
  Ctx := f128TruncCodeCtx pl
  trunctfdf2_ok :=
    AbiCallOk.mono_ctx (by unfold f128TruncCodeCtx; sep_cancel)
      (trunctfdf2_sym_ok onExit pl hPl.1)
  trunctfsf2_ok :=
    AbiCallOk.mono_ctx (by unfold f128TruncCodeCtx; sep_cancel)
      (trunctfsf2_sym_ok onExit pl hPl.2)

end

end VerifiedLibraries.MuslRust
