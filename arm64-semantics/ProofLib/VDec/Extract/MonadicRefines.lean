/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.MonadicRefinesCore
public import ProofLib.VDec.Extract.MonadicSound
import ProofLib.VDec.Transfer.Imperative

/-!
# Call-Return-Typed `MProg` Refinement & Smart Call Constructors (`VDec.Extract.MonadicRefines`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Re-exports `VDec.Extract.MonadicRefinesCore` together with the ARM64
  specializations `MProgOk.of_typedRefines`, `MProgOk.doCall0_frame_bind`, and
  `MProgOk.doCall1_frame_bind`.
-/

public section

set_option autoImplicit false

namespace VDec.Extract

open Arm64 AtomSep VDec.IR

/-- Once-and-for-all soundness of `MProgTypedRefines` into `MProgOk`. -/
theorem MProgOk.of_typedRefines {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α : Type} {p q : MProg α}
    {rw : List RWRegion} {P : SepProp} {Q : α → List RWRegion → SepProp}
    (href : MProgTypedRefines p q)
    (hok : MProgOk callees ro tailPost p rw P Q tailReclaim) :
    MProgOk callees ro tailPost q rw P Q tailReclaim :=
  mprogOk_ofW (MProgOkW.of_typedRefines href (mprogOk_toW hok))

/-- Typed 0-return frame-only call rule for `doCall0`: eliminates `List Val` unpacking and
    preserves `(ro, rw)` unchanged. -/
theorem MProgOk.doCall0_frame_bind {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α : Type}
    {sym : SymId} {args : List Val} {k : Unit → MProg α}
    {rw : List RWRegion} {PSub PKeep POut : SepProp} {Q : α → List RWRegion → SepProp}
    {spec : IRCallSpec}
    (hcall : callees.hasCall sym spec)
    (hpre : PSub ⊢ |==> spec.pre args)
    (hpost : spec.post args [] ⊢ |==> POut)
    (hk : MProgOk callees ro tailPost (k ()) rw (POut ∗ PKeep) Q tailReclaim) :
    MProgOk callees ro tailPost ((doCall0 sym args).bind k) rw (PSub ∗ PKeep) Q tailReclaim :=
  mprogOk_ofW (MProgOkW.doCall0_frame_bind (W := arm64VDecWorld) (callees := callees.toW)
    (spec := spec.toW) hcall hpre hpost (mprogOk_toW hk))

/-- Typed 1-return (`BitVec 64`) frame-only call rule for `doCall1`: passes the typed
    `r0 : BitVec 64` directly to both `hpost` and `hk` without `List Val` unpacking. -/
theorem MProgOk.doCall1_frame_bind {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α : Type}
    {sym : SymId} {args : List Val} {k : BitVec 64 → MProg α}
    {rw : List RWRegion} {PSub PKeep : SepProp} {POut : BitVec 64 → SepProp}
    {Q : α → List RWRegion → SepProp} {spec : IRCallSpec}
    (hcall : callees.hasCall sym spec)
    (hpre : PSub ⊢ |==> spec.pre args)
    (hpost : ∀ r0 : BitVec 64, spec.post args [.i64 r0] ⊢ |==> POut r0)
    (hk : ∀ r0 : BitVec 64, MProgOk callees ro tailPost (k r0) rw (POut r0 ∗ PKeep) Q tailReclaim) :
    MProgOk callees ro tailPost ((doCall1 sym args).bind k) rw (PSub ∗ PKeep) Q tailReclaim :=
  mprogOk_ofW (MProgOkW.doCall1_frame_bind (W := arm64VDecWorld) (callees := callees.toW)
    (spec := spec.toW) hcall hpre hpost (fun r0 => mprogOk_toW (hk r0)))

end VDec.Extract
