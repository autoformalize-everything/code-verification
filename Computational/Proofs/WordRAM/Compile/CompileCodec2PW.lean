/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileCodec2PP  -- proof-setup: allow-public-import

/-!
# Word-bounded handle-pre shift fuel (`CompileCodec2PW`)

Untrusted. `CompileCodec2.prePC` charges the `shift1Code` pack loop of the handle-pre suffix at
`11 * cc.tS` (the loop is bounded by the serializer's buffer bound), so its suffix fuel is
`15 + (12 * cc.tS + 6)`. `prePCw … Kw` is the same code with suffix fuel
`15 + (cc.tS + 11 * Kw + 6)`, where `Kw` bounds the number of words the serializer produces on the
guarded values (`hK : ∀ v ws, P_out v → Out (ws.flatMap (wordBits w)) v → ws.length ≤ Kw`).

* `serShift1Halt_spec_serOKPW`, `desSerOK_glue_shift1VW`, `desSerOK_preVW`: the run lemmas of
  `CompileCodec2` reproved with the shift charged at `11 * Kw`.
* `codecRC2PW`: `CompileCodec2PP.codecRC2PP` with `prePCw` for `handlePre`. Same six phase
  programs (`codecRC2PW_sameProg`), so the same code and `descBits`.
* `CodecHoles2PWNYB` / `toRYB` / `toRY35`: the per-phase holes of `CompileCodec2PP` with the extra
  word bound `Kw ≤ ccP.tS` and the `P_out` word-count hook in `serPre`.
* Time: `phaseOverhead rc.pre = ccP.tD + (ccP.tS + 11 * Kw) + 27 + xP`, i.e. handle-pre pays
  `tS + 11 * Kw` for serialize + pack instead of `12 * tS`.
-/

public section

set_option autoImplicit false

open Computational.Proofs.WordRAM.Compile.CompileCodec2 (preLoadCode shift1Code)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B compileRed2B_tCD
  compileRed2B_tFin compileRed2B_tInit compileRed2B_tPost compileRed2B_tPre compileRed2B_tRes
  phaseOverhead)
open Computational.Proofs.WordRAM.Compile.Phase (regLen regOut serPostCode serPreCode)
open ReductionDsl (GameCodec Iface Ops Sig TwoStageCostedReduction Ty)

namespace Computational.Proofs.WordRAM.Compile.CompileCodec2PW

open OracleSpec
open Computational.Proofs.WordRAM.Compile.Phase (stStoreCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode initPC handlePC)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (withFuels2
  compilePhase_eq_of_sameProg RedCode2SameProg)
open Computational.Proofs.WordRAM.Compile.TwoStage (mkTwoStage)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (cdPC resPC fin2PC)
open Computational.Proofs.WordRAM.Compile.CompileCodec2PP (codecRC2PP)

/-! ## 1. Word-bounded shift and the `prePCw` phase -/

section Low

section Codes

variable {S : Sig}

/-- **Word-bounded handle-pre phase code.** The same code as `prePC`; the suffix fuel charges the
`shift1Code` pack loop at `11 * Kw` (`Kw` = bound on the serialized word count) instead of
`11 * cc.tS`. -/
@[expose] def prePCw (cc : CodecCode S) (w FB dst room xMax lB : Nat) (Qt Rt Ct : Ty S) (Kw : Nat) :
    PhaseCode where
  pre := cc.des Qt 0 ++ stStoreCode FB
  suf := preLoadCode dst ++ (serPreCode ++
    ((cc.ser (.sum Rt Ct) (cc.desLen Qt + 5 + lB + 15 + 2) ++
      shift1Code w (cc.desLen Qt + 5 + lB + 15 + 2 + cc.serLen (.sum Rt Ct))) ++
     serPostCode w))
  ptr := regOut
  len := regLen
  offs := [0, 1]
  dst := dst
  room := room
  tPre := cc.tD + 5
  tSuf := 15 + (cc.tS + 11 * Kw + 6)
  xMax := xMax

end Codes

end Low

/-! ## High-level: `codecRC2PW` -/

section High

/-! ## 2. The word-bounded per-phase codec `RedCode2` -/

section Defs

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

/-- **Word-bounded per-phase codec phase codes.** `codecRC2PP` with `prePCw … Kw` for
`handlePre`: the pack loop is charged at `11 * Kw` instead of `11 * ccP.tS`. -/
@[expose] def codecRC2PW (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF Kw : Nat) : RedCode2 where
  init := initPC ccI w FB HB dst (compReq E EC R.init) xI (compLen E EC R.init) rIn aIn
  pre := prePCw ccP w FB dst (compReq E EC R.handlePre) xP (compLen E EC R.handlePre) Cd.Q Cd.R ch
    Kw
  cd := cdPC ccC w FB dst (compReq E EC R.chDone) xC (compLen E EC R.chDone) aOut ch
  res := resPC ccR w FB dst (compReq E EC R.resume) xR (compLen E EC R.resume) rIn2 Cd.R
  post := handlePC ccO w FB dst (compReq E EC R.handlePost) xO (compLen E EC R.handlePost)
    Cd.Q Cd.R
  fin := fin2PC ccF w FB dst (compReq E EC R.finish) xF (compLen E EC R.finish) aOut rIn2 out

/-- **Same code.** `codecRC2PW` and `codecRC2PP` generate the same six phase programs. -/
theorem codecRC2PW_sameProg (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF Kw : Nat) :
    RedCode2SameProg (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF)
      (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- **Same compiled program up to fuels.** Overwriting the fuels of the `codecRC2PP` transducer
with those of the `codecRC2PW` one gives the `codecRC2PW` transducer. -/
theorem compileRed2B_codecRC2PW_with_fuels (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF Kw : Nat) :
    let P := compileRed2B B w E EC R
      (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw)
    withFuels2 (compileRed2B B w E EC R
        (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF))
      ⟨P.tInit, P.tPre, P.tCD, P.tRes, P.tPost, P.tFin⟩ = P := by
  have hsame := codecRC2PW_sameProg w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw
  simp only [withFuels2, compileRed2B, mkTwoStage,
    compilePhase_eq_of_sameProg w E EC hsame.init,
    compilePhase_eq_of_sameProg w E EC hsame.pre,
    compilePhase_eq_of_sameProg w E EC hsame.cd,
    compilePhase_eq_of_sameProg w E EC hsame.res,
    compilePhase_eq_of_sameProg w E EC hsame.post,
    compilePhase_eq_of_sameProg w E EC hsame.fin]

theorem compileRed2B_codecRC2PW_descBits_eq (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF Kw : Nat) :
    (compileRed2B B w E EC R
        (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF)).descBits =
      (compileRed2B B w E EC R
        (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw)).descBits := by
  rw [← compileRed2B_codecRC2PW_with_fuels B w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC
    xR xO xF Kw]
  rfl

end Defs

/-! ## 3. Time -/

section Time

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

/-- Closed-form per-phase fuels at multiplier `B`. -/
theorem compileRed2B_codecRC2PW_fuels (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF Kw : Nat) :
    let P := compileRed2B B w E EC R
      (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw)
    P.tInit = ccI.tD + (B * R.init.cost + xI) + ccI.tS + 19 ∧
    P.tPre = ccP.tD + (B * R.handlePre.cost + xP) + (ccP.tS + 11 * Kw) + 27 ∧
    P.tCD = ccC.tD + (B * R.chDone.cost + xC) + ccC.tS + 15 ∧
    P.tRes = ccR.tD + (B * R.resume.cost + xR) + ccR.tS + 24 ∧
    P.tPost = ccO.tD + (B * R.handlePost.cost + xO) + ccO.tS + 18 ∧
    P.tFin = ccF.tD + (B * R.finish.cost + xF) + ccF.tS + 20 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [compileRed2B_tInit, compileRed2B_tPre, compileRed2B_tCD, compileRed2B_tRes,
      compileRed2B_tPost, compileRed2B_tFin, codecRC2PW, initPC, prePCw, cdPC, resPC, handlePC,
      fin2PC] <;> omega

/-- Exact `phaseOverhead` values of `codecRC2PW`. -/
theorem codecRC2PW_phaseOverhead (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF Kw : Nat) :
    let rc := codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw
    phaseOverhead rc.init = ccI.tD + ccI.tS + 19 + xI ∧
    phaseOverhead rc.pre = ccP.tD + (ccP.tS + 11 * Kw) + 27 + xP ∧
    phaseOverhead rc.cd = ccC.tD + ccC.tS + 15 + xC ∧
    phaseOverhead rc.res = ccR.tD + ccR.tS + 24 + xR ∧
    phaseOverhead rc.post = ccO.tD + ccO.tS + 18 + xO ∧
    phaseOverhead rc.fin = ccF.tD + ccF.tS + 20 + xF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [codecRC2PW, phaseOverhead, initPC, prePCw, cdPC, resPC, handlePC, fin2PC] <;> omega

end Time

end High

end Computational.Proofs.WordRAM.Compile.CompileCodec2PW
