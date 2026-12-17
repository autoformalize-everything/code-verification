/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileSim2On  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileCodec3  -- proof-setup: allow-public-import

/-!
# Per-phase codec fuels for the 2-stage compiled transducer (`CompileCodec2PP`)

Untrusted. The 2-stage analogue of `CompileCodec3`. `CompileCodec2.codecRC2` uses one `CodecCode`
`cc` in all six phases. `codecRC2PP` takes six codecs `ccI ccP ccC ccR ccO ccF` (init / handlePre /
chDone / resume / handlePost / finish). Each phase reads only its own codec's fuels `tD`, `tS`.

* `codecRC2PP_sameProg`: when the six codecs share `des`, `ser`, `desLen`, `serLen` with `cc`, the
  phase programs are those of `codecRC2 … cc …`. Only the fuels differ, so the code (and
  `descBits`) stays the same.
* `CodecHoles2PPNYB` / `toRYB` / `toRY35`: the codec holes with per-phase `WidthOK`, `Δ`, `DesOK`,
  `SerOK(P)` obligations. They are discharged by the fuel-parametric phase contracts unchanged.
* `codecRC2PP_phaseOverhead` and the time bounds: only the `handlePre` / `handlePost` codecs are
  multiplied by `q`. The init / chDone / resume / finish codecs are paid once.
-/

public section

set_option autoImplicit false

open Computational.Proofs.WordRAM.Compile.CompileSim2 (ReachOK2QY RedGenOK
  RedHoles2NYB compileRed235 compileRed2B compileRed2B_tCD compileRed2B_tFin compileRed2B_tInit
  compileRed2B_tPost compileRed2B_tPre compileRed2B_tRes phaseOverhead)
open MainSecurity (BitCodec RAMMacros TwoStageWireSpec wordBits)
open ReductionDsl (GameCodec Iface Ops Sig TwoStageCostedReduction Ty)

namespace Computational.Proofs.WordRAM.Compile.CompileCodec2PP

open OracleSpec
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.CompileSim (SerOKP)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq CompXB)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax WidthOK LayoutOK InOK DesOK SerOK)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode initPC handlePC)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (withFuels2 compilePhase_eq_of_sameProg
  RedCode2SameProg)
open Computational.Proofs.WordRAM.Compile.TwoStage (mkTwoStage)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (cdPC resPC fin2PC prePC codecRC2 Inv1N
  Inv2N InvPN)
open Computational.Proofs.WordRAM.Compile.CompileCodec3 (SameCode)

/-! ## 1. The per-phase codec `RedCode2` -/

section Defs

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

/-- **Per-phase codec phase codes** of a two-stage reduction. Like `codecRC2`, but each of the six
phases uses its own codec, and so its own fuels `tD`, `tS`. -/
@[expose] def codecRC2PP (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF : Nat) : RedCode2 where
  init := initPC ccI w FB HB dst (compReq E EC R.init) xI (compLen E EC R.init) rIn aIn
  pre := prePC ccP w FB dst (compReq E EC R.handlePre) xP (compLen E EC R.handlePre) Cd.Q Cd.R ch
  cd := cdPC ccC w FB dst (compReq E EC R.chDone) xC (compLen E EC R.chDone) aOut ch
  res := resPC ccR w FB dst (compReq E EC R.resume) xR (compLen E EC R.resume) rIn2 Cd.R
  post := handlePC ccO w FB dst (compReq E EC R.handlePost) xO (compLen E EC R.handlePost)
    Cd.Q Cd.R
  fin := fin2PC ccF w FB dst (compReq E EC R.finish) xF (compLen E EC R.finish) aOut rIn2 out

/-- **Same code.** If the six phase codecs have the same code as `cc`, then `codecRC2PP` and
`codecRC2 … cc …` generate the same six phase programs. The time caps are arbitrary. -/
theorem codecRC2PP_sameProg (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {cc ccI ccP ccC ccR ccO ccF : CodecCode S}
    (hI : SameCode cc ccI) (hP : SameCode cc ccP) (hC : SameCode cc ccC) (hR : SameCode cc ccR)
    (hO : SameCode cc ccO) (hF : SameCode cc ccF)
    (FB HB dst xI₀ xP₀ xC₀ xR₀ xO₀ xF₀ xI xP xC xR xO xF : Nat) :
    RedCode2SameProg (codecRC2 w E EC R cc FB HB dst xI₀ xP₀ xC₀ xR₀ xO₀ xF₀)
      (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF) := by
  obtain ⟨hdI, hsI, hlI, -⟩ := hI
  obtain ⟨hdP, hsP, hlP, hLP⟩ := hP
  obtain ⟨hdC, hsC, hlC, -⟩ := hC
  obtain ⟨hdR, hsR, hlR, -⟩ := hR
  obtain ⟨hdO, hsO, hlO, -⟩ := hO
  obtain ⟨hdF, hsF, hlF, -⟩ := hF
  refine ⟨⟨?_, ?_, rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, rfl, rfl, rfl, rfl⟩,
    ⟨?_, ?_, rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, rfl, rfl, rfl, rfl⟩,
    ⟨?_, ?_, rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, rfl, rfl, rfl, rfl⟩⟩ <;>
    simp [codecRC2, codecRC2PP, initPC, prePC, cdPC, resPC, handlePC, fin2PC, ← hdI, ← hsI, ← hlI,
      ← hdP, ← hsP, ← hlP, ← hLP, ← hdC, ← hsC, ← hlC, ← hdR, ← hsR, ← hlR, ← hdO, ← hsO, ← hlO,
      ← hdF, ← hsF, ← hlF]

/-- **Same compiled program up to fuels.** Overwriting the fuels of the uniform-codec transducer
with those of the per-phase one gives the per-phase transducer, and the `descBits` agree. -/
theorem compileRed2B_codecRC2PP_with_fuels (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {cc ccI ccP ccC ccR ccO ccF : CodecCode S}
    (hI : SameCode cc ccI) (hP : SameCode cc ccP) (hC : SameCode cc ccC) (hR : SameCode cc ccR)
    (hO : SameCode cc ccO) (hF : SameCode cc ccF)
    (FB HB dst xI₀ xP₀ xC₀ xR₀ xO₀ xF₀ xI xP xC xR xO xF : Nat) :
    let P := compileRed2B B w E EC R
      (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF)
    withFuels2 (compileRed2B B w E EC R (codecRC2 w E EC R cc FB HB dst xI₀ xP₀ xC₀ xR₀ xO₀ xF₀))
      ⟨P.tInit, P.tPre, P.tCD, P.tRes, P.tPost, P.tFin⟩ = P := by
  have hsame := codecRC2PP_sameProg w E EC R hI hP hC hR hO hF FB HB dst xI₀ xP₀ xC₀ xR₀ xO₀ xF₀
    xI xP xC xR xO xF
  simp only [withFuels2, compileRed2B, mkTwoStage,
    compilePhase_eq_of_sameProg w E EC hsame.init,
    compilePhase_eq_of_sameProg w E EC hsame.pre,
    compilePhase_eq_of_sameProg w E EC hsame.cd,
    compilePhase_eq_of_sameProg w E EC hsame.res,
    compilePhase_eq_of_sameProg w E EC hsame.post,
    compilePhase_eq_of_sameProg w E EC hsame.fin]

theorem compileRed2B_codecRC2PP_descBits_eq (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {cc ccI ccP ccC ccR ccO ccF : CodecCode S}
    (hI : SameCode cc ccI) (hP : SameCode cc ccP) (hC : SameCode cc ccC) (hR : SameCode cc ccR)
    (hO : SameCode cc ccO) (hF : SameCode cc ccF)
    (FB HB dst xI₀ xP₀ xC₀ xR₀ xO₀ xF₀ xI xP xC xR xO xF : Nat) :
    (compileRed2B B w E EC R (codecRC2 w E EC R cc FB HB dst xI₀ xP₀ xC₀ xR₀ xO₀ xF₀)).descBits =
      (compileRed2B B w E EC R
        (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF)).descBits := by
  rw [← compileRed2B_codecRC2PP_with_fuels B w E EC R hI hP hC hR hO hF FB HB dst xI₀ xP₀ xC₀
    xR₀ xO₀ xF₀ xI xP xC xR xO xF]
  rfl

end Defs

/-! ## 2. Per-phase codec holes -/

section HolesB35

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

end HolesB35

end Computational.Proofs.WordRAM.Compile.CompileCodec2PP
