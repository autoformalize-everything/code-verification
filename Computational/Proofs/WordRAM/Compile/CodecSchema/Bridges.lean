/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodecSchema.Sound  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Native  -- proof-setup: allow-public-import

/-! # Canonical `Touched.Native` bridges for `CodecSchema` (`CodecSchema/Bridges`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodecSchema.Bridges

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram)
open _root_.ReductionDsl (Sig Ty)
open Interface (numRegs)
open Schema (BaseCodec WireSchema)
open SerSound (NSerIT)
open Sound (DesFOKNT CodecBundle)

theorem desFOKNT_toTouchedNative {S : Sig} {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs} {o len hb : Nat}
    {inp off inLen dstR : Fin numRegs} {Keep : Fin numRegs → Prop} {t : Ty S} {tD : Nat → Nat}
    {In : List Bool → t.denote → Prop}
    (h : DesFOKNT (spec := spec) w M enc p o len hb inp off inLen dstR Keep t tD In) :
    Touched.Native.DesFOKNT (spec := spec) w M enc p o len hb inp off inLen dstR Keep t tD In :=
  ⟨h.1, fun pre bs v hv => h.blockTouched pre bs v hv⟩

theorem nserIT_toTouchedNative {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (S0 : NSerIT w enc lenR t π) :
    Touched.Native.NSerIT S0.base :=
  fun M p o hb H R v acc hc => S0.blockTouched M p o hb H R v acc hc

theorem bundle_toTouchedNativeNSerIT {S : Sig} {bc : BaseCodec S} {w : Nat} {t : Ty S}
    {s : WireSchema S t} (B : CodecBundle bc w s) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (hNL : s.noList = true) (hV : ∀ v, s.Valid bc.enc v) (π : List Bool) :
    Touched.Native.NSerIT (B.toNSerIT h13 hNL hV π).base :=
  nserIT_toTouchedNative (B.toNSerIT h13 hNL hV π)

end Computational.Proofs.WordRAM.Compile.CodecSchema.Bridges
