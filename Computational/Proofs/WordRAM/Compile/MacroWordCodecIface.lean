/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeMacroWord  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.QueryCodec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.OpNonFlat  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import

/-!
# `codecRC` Phase-Block `BlockAt` Extractors (`MacroWordCodecIface`)

Untrusted. Provides `BlockAt` layout and deserializer/serializer slice extractors for
`CompileCodec.codecRC` phases (`blockAt_{init,step,fin}_{layout,des,ser}`), plus public
re-exports of the codec code-size / `QueryCodec` / `CompileSim` modules for downstream callers.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.MacroWordCodecIface

open _root_.MainSecurity (RAMInstr)
open _root_.ReductionDsl (Sig Ty Ops Iface GameCodec CostedReduction)
open OracleSpec
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp)
open Computational.Proofs.WordRAM.Compile.Phase (regOut regLen stStoreCode pairLoadCode finLoadCode
  serPreCode serPostCode)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compileComp compLen)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseProg compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode initPC handlePC finishPC codecRC
  blockAt_whole blockAt_cons_right)

section BlockExtractors

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

theorem blockAt_init_layout (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat) :
    BlockAt (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).init R.init) 0
      ([.const regHp HB] ++ (cc.des rIn 1 ++ (stStoreCode FB ++
        (compileComp w E EC R.init [1] dst (1 + cc.desLen rIn + 5) ++
          (pairLoadCode dst ++ (serPreCode ++
            (cc.ser aIn (1 + cc.desLen rIn + 5 + compLen E EC R.init + 7 + 2) ++
              (serPostCode w ++ [.halt regOut regLen])))))))) := by
  set P := compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).init R.init with hP
  have hpre_len : (codecRC w E EC R cc FB HB dst xI xS xF).init.pre.length =
      1 + cc.desLen rIn + 5 := by
    simp [codecRC, initPC, cc.des_length, stStoreCode]; omega
  rw [hP, compilePhase, hpre_len]
  simp only [phaseProg, codecRC, initPC, List.append_assoc]
  exact blockAt_whole _

theorem blockAt_step_layout (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat) :
    BlockAt (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).step R.handle) 0
      (cc.des Cd.Q 0 ++ (stStoreCode FB ++
        (compileComp w E EC R.handle [0, 1] dst (cc.desLen Cd.Q + 5) ++
          (pairLoadCode dst ++ (serPreCode ++
            (cc.ser Cd.R (cc.desLen Cd.Q + 5 + compLen E EC R.handle + 7 + 2) ++
              (serPostCode w ++ [.halt regOut regLen]))))))) := by
  set P := compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).step R.handle with hP
  have hpre_len : (codecRC w E EC R cc FB HB dst xI xS xF).step.pre.length =
      cc.desLen Cd.Q + 5 := by
    simp [codecRC, handlePC, cc.des_length, stStoreCode]
  rw [hP, compilePhase, hpre_len]
  simp only [phaseProg, codecRC, handlePC, List.append_assoc]
  exact blockAt_whole _

theorem blockAt_fin_layout (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat) :
    BlockAt (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).fin R.finish) 0
      (cc.des aOut 0 ++ (stStoreCode FB ++
        (compileComp w E EC R.finish [0, 1] dst (cc.desLen aOut + 5) ++
          (finLoadCode dst ++ (serPreCode ++
            (cc.ser out (cc.desLen aOut + 5 + compLen E EC R.finish + 3 + 2) ++
              (serPostCode w ++ [.halt regOut regLen]))))))) := by
  set P := compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).fin R.finish with hP
  have hpre_len : (codecRC w E EC R cc FB HB dst xI xS xF).fin.pre.length =
      cc.desLen aOut + 5 := by
    simp [codecRC, finishPC, cc.des_length, stStoreCode]
  rw [hP, compilePhase, hpre_len]
  simp only [phaseProg, codecRC, finishPC, List.append_assoc]
  exact blockAt_whole _

theorem blockAt_init_des (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat) :
    BlockAt (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).init R.init) 1
      (cc.des rIn 1) :=
  (blockAt_cons_right (blockAt_init_layout w E EC R cc FB HB dst xI xS xF) (o' := 1) rfl).left

theorem blockAt_step_des (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat) :
    BlockAt (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).step R.handle) 0
      (cc.des Cd.Q 0) :=
  (blockAt_step_layout w E EC R cc FB HB dst xI xS xF).left

theorem blockAt_fin_des (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat) :
    BlockAt (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).fin R.finish) 0
      (cc.des aOut 0) :=
  (blockAt_fin_layout w E EC R cc FB HB dst xI xS xF).left

private theorem blockAt_ser_aux {p : List (RAMInstr numRegs)} {o dL bL lL : Nat}
    {d s b l sp ser tail : List (RAMInstr numRegs)}
    (h : BlockAt p o (d ++ (s ++ (b ++ (l ++ (sp ++ (ser ++ tail)))))))
    (hd : d.length = dL) (hs : s.length = 5) (hb : b.length = bL)
    (hl : l.length = lL) (hsp : sp.length = 2) :
    BlockAt p (o + dL + 5 + bL + lL + 2) ser := by
  have h1 := blockAt_cons_right h (o' := o + dL) (by omega)
  have h2 := blockAt_cons_right h1 (o' := o + dL + 5) (by omega)
  have h3 := blockAt_cons_right h2 (o' := o + dL + 5 + bL) (by omega)
  have h4 := blockAt_cons_right h3 (o' := o + dL + 5 + bL + lL) (by omega)
  exact (blockAt_cons_right h4 (o' := o + dL + 5 + bL + lL + 2) (by omega)).left

theorem blockAt_init_ser (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat)
    (hlB : (compileComp w E EC R.init [1] dst (1 + cc.desLen rIn + 5)).length =
      compLen E EC R.init) :
    let oS := 1 + cc.desLen rIn + 5 + compLen E EC R.init + 7 + 2
    BlockAt (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).init R.init) oS
      (cc.ser aIn oS) :=
  blockAt_ser_aux
    (blockAt_cons_right (blockAt_init_layout w E EC R cc FB HB dst xI xS xF) (o' := 1) rfl)
    (cc.des_length rIn 1) (by simp [stStoreCode]) hlB (by simp [pairLoadCode]) (by simp [serPreCode])

theorem blockAt_step_ser (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat)
    (hlB : (compileComp w E EC R.handle [0, 1] dst (cc.desLen Cd.Q + 5)).length =
      compLen E EC R.handle) :
    let oS := cc.desLen Cd.Q + 5 + compLen E EC R.handle + 7 + 2
    BlockAt (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).step R.handle) oS
      (cc.ser Cd.R oS) := by
  simpa only [Nat.zero_add] using blockAt_ser_aux (o := 0)
    (blockAt_step_layout w E EC R cc FB HB dst xI xS xF)
    (cc.des_length Cd.Q 0) (by simp [stStoreCode]) hlB (by simp [pairLoadCode]) (by simp [serPreCode])

theorem blockAt_fin_ser (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat)
    (hlB : (compileComp w E EC R.finish [0, 1] dst (cc.desLen aOut + 5)).length =
      compLen E EC R.finish) :
    let oS := cc.desLen aOut + 5 + compLen E EC R.finish + 3 + 2
    BlockAt (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).fin R.finish) oS
      (cc.ser out oS) := by
  simpa only [Nat.zero_add] using blockAt_ser_aux (o := 0)
    (blockAt_fin_layout w E EC R cc FB HB dst xI xS xF)
    (cc.des_length aOut 0) (by simp [stStoreCode]) hlB (by simp [finLoadCode]) (by simp [serPreCode])

end BlockExtractors

end Computational.Proofs.WordRAM.Compile.MacroWordCodecIface
