/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnSound
public import ProofLib.VDec.Lift.FnCert
public import Bzip2ProofLib.Atoms.Compress

/-!
# Decompiled `LowIR` + Translation Certificate for `compressBlock` (`.text.BZ2_compressBlock`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_compressBlock

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Compress

-- SymId 0: BZ2_blockSort (1 args -> 0 rets)
-- SymId 1: BZ2_bsInitWrite (1 args -> 0 rets)
-- SymId 2: atom:bsFinishWriteAtomId (1 args -> 0 rets)
-- SymId 3: atom:bsPutUCharAtomId (2 args -> 0 rets)
-- SymId 4: atom:bsPutUInt32AtomId (2 args -> 0 rets)
-- SymId 5: atom:bsWAtomId (3 args -> 0 rets)
-- SymId 6: atom:generateMTFValuesAtomId (1 args -> 0 rets)
-- SymId 7: atom:sendMTFValuesAtomId (1 args -> 1 rets)
-- SymId 8: fprintf (8 args -> 0 rets)
-- SymId 9: stderr (0 args -> 0 rets)
-- SymId 10: atom:str1_1_off0AtomId (0 args -> 0 rets)
-- SymId 11: atom:str1_1_off3eAtomId (0 args -> 0 rets)

private def compressBlock_blkBytes_0 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0x05#8, 0x6c#8, 0x40#8, 0xb9#8, 0xf4#8, 0x4f#8, 0x01#8, 0xa9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0xf4#8, 0x03#8, 0x01#8, 0x2a#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xbf#8, 0x04#8, 0x00#8, 0x71#8, 0x2b#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def compressBlock_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffe0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 5#5) (.Offset (.gpr 0#5) 0x6c#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x10#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 5#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x44#64 } }

private def compressBlock_blkBytes_1 : List (BitVec 8) :=
  [0x68#8, 0x8a#8, 0x42#8, 0xb9#8, 0x69#8, 0x8e#8, 0x42#8, 0xb9#8, 0x62#8, 0x96#8, 0x42#8, 0xb9#8, 0x04#8, 0x7d#8, 0xe9#8, 0x4a#8, 0xe3#8, 0x03#8, 0x28#8, 0x2a#8, 0x5f#8, 0x08#8, 0x00#8, 0x71#8, 0x63#8, 0x8a#8, 0x02#8, 0xb9#8, 0x64#8, 0x8e#8, 0x02#8, 0xb9#8, 0x4b#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def compressBlock_blk_1 : FnMachBlock :=
  { startOff := 32,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x288#64) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 19#5) 0x28c#64) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 19#5) 0x294#64) },
      { inst := .logicalShift .W32 .EON (.gpr 4#5) (.gpr 8#5) (.gpr 9#5) .ROR 31 },
      { inst := .logicalShift .W32 .ORN (.gpr 3#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 2#5) 2#12 false },
      { inst := .str .W32 (.gpr 3#5) (.Offset (.gpr 19#5) 0x288#64) },
      { inst := .str .W32 (.gpr 4#5) (.Offset (.gpr 19#5) 0x28c#64) }
    ],
    term := some { inst := .bCond .LT 0x8#64 } }

private def compressBlock_blkBytes_2 : List (BitVec 8) :=
  [0x7f#8, 0x76#8, 0x00#8, 0xb9#8]

@[expose] def compressBlock_blk_2 : FnMachBlock :=
  { startOff := 68,
    insts := [
      { inst := .str .W32 (.xzr) (.Offset (.gpr 19#5) 0x74#64) }
    ],
    term := none }

private def compressBlock_blkBytes_3 : List (BitVec 8) :=
  [0x68#8, 0x92#8, 0x42#8, 0xb9#8, 0x1f#8, 0x09#8, 0x00#8, 0x71#8, 0xca#8, 0x0b#8, 0x00#8, 0x54#8]

@[expose] def compressBlock_blk_3 : FnMachBlock :=
  { startOff := 72,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x290#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 2#12 false }
    ],
    term := some { inst := .bCond .GE 0x178#64 } }

private def compressBlock_blkBytes_4 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x65#8, 0x6e#8, 0x40#8, 0xb9#8]

@[expose] def compressBlock_blk_4 : FnMachBlock :=
  { startOff := 84,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_blockSort" false) 1 0 },
      { inst := .ldr .W32 .W32 false (.gpr 5#5) (.Offset (.gpr 19#5) 0x6c#64) }
    ],
    term := none }

private def compressBlock_blkBytes_5 : List (BitVec 8) :=
  [0x68#8, 0x12#8, 0x40#8, 0xf9#8, 0x69#8, 0x96#8, 0x42#8, 0xb9#8, 0x08#8, 0xc1#8, 0x25#8, 0x8b#8, 0x3f#8, 0x05#8, 0x00#8, 0x71#8, 0x68#8, 0x2a#8, 0x00#8, 0xf9#8, 0x21#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def compressBlock_blk_5 : FnMachBlock :=
  { startOff := 96,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x20#64) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 19#5) 0x294#64) },
      { inst := .addSubExt .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 5#5) .SXTW 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 1#12 false },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 19#5) 0x50#64) }
    ],
    term := some { inst := .bCond .NE 0x44#64 } }

private def compressBlock_blkBytes_6 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x41#8, 0x08#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x41#8, 0x0b#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x01#8, 0x0d#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x62#8, 0x4a#8, 0x39#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x01#8, 0xc1#8, 0x00#8, 0x11#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x65#8, 0x6e#8, 0x40#8, 0xb9#8]

@[expose] def compressBlock_blk_6 : FnMachBlock :=
  { startOff := 120,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "BZ2_bsInitWrite" false) 1 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x42#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsPutUCharAtomId 0) 2 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x5a#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsPutUCharAtomId 0) 2 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x68#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsPutUCharAtomId 0) 2 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x298#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 1#5) (.gpr 8#5) 48#12 false },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsPutUCharAtomId 0) 2 0 },
      { inst := .ldr .W32 .W32 false (.gpr 5#5) (.Offset (.gpr 19#5) 0x6c#64) }
    ],
    term := none }

private def compressBlock_blkBytes_7 : List (BitVec 8) :=
  [0xbf#8, 0x04#8, 0x00#8, 0x71#8, 0x4b#8, 0x04#8, 0x00#8, 0x54#8]

@[expose] def compressBlock_blk_7 : FnMachBlock :=
  { startOff := 184,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 5#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x88#64 } }

private def compressBlock_blkBytes_8 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x06#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x08#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x0b#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xc1#8, 0x04#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x61#8, 0x0a#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x0b#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x61#8, 0x8a#8, 0x42#8, 0xb9#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0xe2#8, 0x03#8, 0x1f#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x62#8, 0x32#8, 0x40#8, 0xb9#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x01#8, 0x03#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def compressBlock_blk_8 : FnMachBlock :=
  { startOff := 192,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x31#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsPutUCharAtomId 0) 2 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x41#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsPutUCharAtomId 0) 2 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x59#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsPutUCharAtomId 0) 2 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x26#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsPutUCharAtomId 0) 2 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x53#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsPutUCharAtomId 0) 2 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x59#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsPutUCharAtomId 0) 2 0 },
      { inst := .ldr .W32 .W32 false (.gpr 1#5) (.Offset (.gpr 19#5) 0x288#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 4 (.atom bsPutUInt32AtomId 0) 2 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 5 (.atom bsWAtomId 0) 3 0 },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 19#5) 0x30#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x18#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 5 (.atom bsWAtomId 0) 3 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 6 (.atom generateMTFValuesAtomId 0) 1 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 7 (.atom sendMTFValuesAtomId 0) 1 1 }
    ],
    term := none }

private def compressBlock_blkBytes_9 : List (BitVec 8) :=
  [0x9f#8, 0x1e#8, 0x00#8, 0x72#8, 0xa0#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def compressBlock_blk_9 : FnMachBlock :=
  { startOff := 324,
    insts := [
      { inst := .logicalImm .W32 .ANDS (.xzr) (.gpr 20#5) 0xff000000ff#64 }
    ],
    term := some { inst := .bCond .EQ 0x74#64 } }

private def compressBlock_blkBytes_10 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x02#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x41#8, 0x0e#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xa1#8, 0x08#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x01#8, 0x07#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x01#8, 0x0a#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x01#8, 0x12#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x61#8, 0x8e#8, 0x42#8, 0xb9#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x92#8, 0x42#8, 0xb9#8, 0x1f#8, 0x09#8, 0x00#8, 0x71#8, 0xca#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def compressBlock_blk_10 : FnMachBlock :=
  { startOff := 332,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x17#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsPutUCharAtomId 0) 2 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x72#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsPutUCharAtomId 0) 2 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x45#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsPutUCharAtomId 0) 2 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x38#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsPutUCharAtomId 0) 2 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x50#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsPutUCharAtomId 0) 2 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x90#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom bsPutUCharAtomId 0) 2 0 },
      { inst := .ldr .W32 .W32 false (.gpr 1#5) (.Offset (.gpr 19#5) 0x28c#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 4 (.atom bsPutUInt32AtomId 0) 2 0 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x290#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 2#12 false }
    ],
    term := some { inst := .bCond .GE 0x38#64 } }

private def compressBlock_blkBytes_11 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xf4#8, 0x4f#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def compressBlock_blk_11 : FnMachBlock :=
  { startOff := 428,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x20#64) }
    ],
    term := some { inst := .b 0x0#64, reloc := .jump26 2 (.atom bsFinishWriteAtomId 0) 1 } }

private def compressBlock_blkBytes_12 : List (BitVec 8) :=
  [0xf4#8, 0x4f#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def compressBlock_blk_12 : FnMachBlock :=
  { startOff := 444,
    insts := [
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x20#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def compressBlock_blkBytes_13 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8, 0x00#8, 0x01#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x9e#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def compressBlock_blk_13 : FnMachBlock :=
  { startOff := 456,
    insts := [
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 9 (.sym "stderr" false) (0) (.gpr 8#5) },
      { inst := .nop, reloc := .adrpAdd 10 (.atom str1_1_off0AtomId 0) 0 (.gpr 1#5) },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 9 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .bl 0x0#64, reloc := .call26 8 (.sym "fprintf" false) 8 0 }
    ],
    term := some { inst := .b 0xfffffffffffffe78#64 } }

private def compressBlock_blkBytes_14 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x62#8, 0x8e#8, 0x42#8, 0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8, 0x00#8, 0x01#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def compressBlock_blk_14 : FnMachBlock :=
  { startOff := 480,
    insts := [
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 9 (.sym "stderr" false) (0) (.gpr 8#5) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 19#5) 0x28c#64) },
      { inst := .nop, reloc := .adrpAdd 11 (.atom str1_1_off3eAtomId 0) 0 (.gpr 1#5) },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 9 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .bl 0x0#64, reloc := .call26 8 (.sym "fprintf" false) 8 0 }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

@[expose] def compressBlockMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "BZ2_blockSort" false, 1, 0), (.sym "BZ2_bsInitWrite" false, 1, 0), (.atom bsFinishWriteAtomId 0, 1, 0), (.atom bsPutUCharAtomId 0, 2, 0), (.atom bsPutUInt32AtomId 0, 2, 0), (.atom bsWAtomId 0, 3, 0), (.atom generateMTFValuesAtomId 0, 1, 0), (.atom sendMTFValuesAtomId 0, 1, 1), (.sym "fprintf" false, 8, 0), (.sym "stderr" false, 0, 0), (.atom str1_1_off0AtomId 0, 0, 0), (.atom str1_1_off3eAtomId 0, 0, 0)],
    blocks := [compressBlock_blk_0, compressBlock_blk_1, compressBlock_blk_2, compressBlock_blk_3, compressBlock_blk_4, compressBlock_blk_5, compressBlock_blk_6, compressBlock_blk_7, compressBlock_blk_8, compressBlock_blk_9, compressBlock_blk_10, compressBlock_blk_11, compressBlock_blk_12, compressBlock_blk_13, compressBlock_blk_14] }

@[expose] def compressBlockHints : FnHints :=
  { layout := {
      frameSize := 32,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .slot 3 24 8] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 5#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 5#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 5#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false }
    ],
    retRegs := [] }

-- Block 0 (%0=x0, %1=x1)
@[expose] def compressBlock_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x6c#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .W32 false false 0,  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.const32 0x0#32) [],  -- %7
      .pure .trunc64to32 [6],  -- %8
      .pure .or32 [1, 0],  -- %9
      .pure (.const32 0x1#32) [],  -- %10
      .pure .sub32 [6, 0],  -- %11
      .pure .subFlags32 [7, 1],  -- %12
      .pure .zext32to64 [8],  -- %13
      .pure .zext32to64 [4],  -- %14
      .pure .zext32to64 [10],  -- %15
      .pure .zext32to64 [6]  -- %16
    ],
    term := .condBr (.flags .LT 4) 5 [10, 3, 2] 1 [10, 1, 0] }

-- Block 1 (%0=x19, %1=x5, %2=x20)
@[expose] def compressBlock_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x288#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .W32 false false 0,  -- %5
      .pure (.const64 0x28c#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .W32 false false 0,  -- %8
      .pure (.const64 0x294#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .load .W32 false false 0,  -- %11
      .pure (.const32 0x1f#32) [],  -- %12
      .pure .ror32 [4, 0],  -- %13
      .pure .eon32 [8, 0],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure .orn32 [0, 10],  -- %16
      .pure (.const32 0x2#32) [],  -- %17
      .pure .sub32 [6, 0],  -- %18
      .pure .subFlags32 [7, 1],  -- %19
      .pure (.const64 0x288#64) [],  -- %20
      .pure .add64 [20, 0],  -- %21
      .store .W32 0 5,  -- effect
      .pure (.const64 0x28c#64) [],  -- %22
      .pure .add64 [22, 0],  -- %23
      .store .W32 0 9,  -- effect
      .pure .zext32to64 [12],  -- %24
      .pure .zext32to64 [8],  -- %25
      .pure .zext32to64 [11],  -- %26
      .pure .zext32to64 [15],  -- %27
      .pure .zext32to64 [11],  -- %28
      .pure .zext32to64 [14]  -- %29
    ],
    term := .condBr (.flags .LT 10) 3 [29, 5, 4, 3, 28, 27] 2 [29, 2, 1, 0, 28, 27] }

-- Block 2 (%0=x19, %1=x2, %2=x3, %3=x4, %4=x5, %5=x20)
@[expose] def compressBlock_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x74#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .store .W32 1 0  -- effect
    ],
    term := .jump 3 [8, 7, 6, 5, 4, 3] }

-- Block 3 (%0=x19, %1=x2, %2=x3, %3=x4, %4=x5, %5=x20)
@[expose] def compressBlock_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x290#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .W32 false false 0,  -- %8
      .pure (.const32 0x2#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure .subFlags32 [2, 1]  -- %11
    ],
    term := .condBr (.flags .GE 0) 13 [10, 9, 8, 7, 11, 6] 4 [11, 6] }

-- Block 4 (%0=x19, %1=x20)
@[expose] def compressBlock_ir_4 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [0, 2],  -- %3
      .call 0 [0] 0,  -- call (void)
      .pure (.const64 0x6c#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .W32 false false 0,  -- %6
      .pure .zext32to64 [0]  -- %7
    ],
    term := .jump 5 [7, 0, 6] }

-- Block 5 (%0=x19, %1=x5, %2=x20)
@[expose] def compressBlock_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .X64 false true 0,  -- %5
      .pure (.const64 0x294#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .W32 false false 0,  -- %8
      .pure .trunc64to32 [7],  -- %9
      .pure .sext32to64 [0],  -- %10
      .pure .add64 [5, 0],  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .pure .sub32 [4, 0],  -- %13
      .pure .subFlags32 [5, 1],  -- %14
      .pure (.const64 0x50#64) [],  -- %15
      .pure .add64 [15, 0],  -- %16
      .store .X64 0 5  -- effect
    ],
    term := .condBr (.flags .NE 2) 7 [15, 14, 16] 6 [16, 14] }

-- Block 6 (%0=x19, %1=x20)
@[expose] def compressBlock_ir_6 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [0, 2],  -- %3
      .call 1 [0] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 4],  -- %5
      .pure (.const32 0x42#32) [],  -- %6
      .pure .zext32to64 [0],  -- %7
      .call 3 [2, 0] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .pure (.const32 0x5a#32) [],  -- %10
      .pure .zext32to64 [0],  -- %11
      .call 3 [2, 0] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 12],  -- %13
      .pure (.const32 0x68#32) [],  -- %14
      .pure .zext32to64 [0],  -- %15
      .call 3 [2, 0] 0,  -- call (void)
      .pure (.const64 0x298#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .load .B8 false false 0,  -- %18
      .pure (.const64 0x0#64) [],  -- %19
      .pure .or64 [0, 19],  -- %20
      .pure (.const32 0x30#32) [],  -- %21
      .pure .add32 [3, 0],  -- %22
      .pure .zext32to64 [0],  -- %23
      .call 3 [3, 0] 0,  -- call (void)
      .pure (.const64 0x6c#64) [],  -- %24
      .pure .add64 [24, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure .zext32to64 [0]  -- %27
    ],
    term := .jump 7 [0, 26, 27] }

-- Block 7 (%0=x5, %1=x20, %2=x19)
@[expose] def compressBlock_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [2],  -- %3
      .pure (.const32 0x1#32) [],  -- %4
      .pure .sub32 [1, 0],  -- %5
      .pure .subFlags32 [2, 1]  -- %6
    ],
    term := .condBr (.flags .LT 0) 9 [5, 4] 8 [4, 5] }

-- Block 8 (%0=x19, %1=x20)
@[expose] def compressBlock_ir_8 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [0, 2],  -- %3
      .pure (.const32 0x31#32) [],  -- %4
      .pure .zext32to64 [0],  -- %5
      .call 3 [2, 0] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure (.const32 0x41#32) [],  -- %8
      .pure .zext32to64 [0],  -- %9
      .call 3 [2, 0] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 10],  -- %11
      .pure (.const32 0x59#32) [],  -- %12
      .pure .zext32to64 [0],  -- %13
      .call 3 [2, 0] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 14],  -- %15
      .pure (.const32 0x26#32) [],  -- %16
      .pure .zext32to64 [0],  -- %17
      .call 3 [2, 0] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %18
      .pure .or64 [0, 18],  -- %19
      .pure (.const32 0x53#32) [],  -- %20
      .pure .zext32to64 [0],  -- %21
      .call 3 [2, 0] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %22
      .pure .or64 [0, 22],  -- %23
      .pure (.const32 0x59#32) [],  -- %24
      .pure .zext32to64 [0],  -- %25
      .call 3 [2, 0] 0,  -- call (void)
      .pure (.const64 0x288#64) [],  -- %26
      .pure .add64 [26, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .pure (.const64 0x0#64) [],  -- %29
      .pure .or64 [0, 29],  -- %30
      .pure .zext32to64 [2],  -- %31
      .call 4 [1, 0] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %32
      .pure .or64 [0, 32],  -- %33
      .pure (.const32 0x1#32) [],  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure (.const32 0x0#32) [],  -- %36
      .pure .or32 [1, 0],  -- %37
      .pure .zext32to64 [3],  -- %38
      .pure .zext32to64 [1],  -- %39
      .call 5 [6, 1, 0] 0,  -- call (void)
      .pure (.const64 0x30#64) [],  -- %40
      .pure .add64 [40, 0],  -- %41
      .load .W32 false false 0,  -- %42
      .pure (.const64 0x0#64) [],  -- %43
      .pure .or64 [0, 43],  -- %44
      .pure (.const32 0x18#32) [],  -- %45
      .pure .zext32to64 [0],  -- %46
      .pure .zext32to64 [4],  -- %47
      .call 5 [3, 1, 0] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %48
      .pure .or64 [0, 48],  -- %49
      .call 6 [0] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %50
      .pure .or64 [0, 50],  -- %51
      .call 7 [0] 1  -- %52
    ],
    term := .jump 9 [51, 52] }

-- Block 9 (%0=x20, %1=x19)
@[expose] def compressBlock_ir_9 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure .trunc64to32 [1],  -- %2
      .pure (.const32 0xff#32) [],  -- %3
      .pure .and32 [1, 0],  -- %4
      .pure .andFlags32 [2, 1]  -- %5
    ],
    term := .condBr (.flags .EQ 0) 12 [] 10 [4] }

-- Block 10 (%0=x19)
@[expose] def compressBlock_ir_10 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %1
      .pure .or64 [0, 1],  -- %2
      .pure (.const32 0x17#32) [],  -- %3
      .pure .zext32to64 [0],  -- %4
      .call 3 [2, 0] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.const32 0x72#32) [],  -- %7
      .pure .zext32to64 [0],  -- %8
      .call 3 [2, 0] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 9],  -- %10
      .pure (.const32 0x45#32) [],  -- %11
      .pure .zext32to64 [0],  -- %12
      .call 3 [2, 0] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 13],  -- %14
      .pure (.const32 0x38#32) [],  -- %15
      .pure .zext32to64 [0],  -- %16
      .call 3 [2, 0] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %17
      .pure .or64 [0, 17],  -- %18
      .pure (.const32 0x50#32) [],  -- %19
      .pure .zext32to64 [0],  -- %20
      .call 3 [2, 0] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %21
      .pure .or64 [0, 21],  -- %22
      .pure (.const32 0x90#32) [],  -- %23
      .pure .zext32to64 [0],  -- %24
      .call 3 [2, 0] 0,  -- call (void)
      .pure (.const64 0x28c#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.const64 0x0#64) [],  -- %28
      .pure .or64 [0, 28],  -- %29
      .pure .zext32to64 [2],  -- %30
      .call 4 [1, 0] 0,  -- call (void)
      .pure (.const64 0x290#64) [],  -- %31
      .pure .add64 [31, 0],  -- %32
      .load .W32 false false 0,  -- %33
      .pure (.const32 0x2#32) [],  -- %34
      .pure .sub32 [1, 0],  -- %35
      .pure .subFlags32 [2, 1]  -- %36
    ],
    term := .condBr (.flags .GE 0) 14 [36] 11 [36] }

-- Block 11 (%0=x19)
@[expose] def compressBlock_ir_11 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %1
      .pure .or64 [0, 1]  -- %2
    ],
    term := .tailCall 2 [0] }

-- Block 12 (no params)
@[expose] def compressBlock_ir_12 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

-- Block 13 (%0=x2, %1=x3, %2=x4, %3=x5, %4=x19, %5=x20)
@[expose] def compressBlock_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 10 0) [],  -- %6
      .pure (.symAddr 9 0) [],  -- %7
      .load .X64 false true 0,  -- %8
      .undef64,  -- %9
      .undef64,  -- %10
      .call 8 [2, 4, 10, 9, 8, 7, 1, 0] 0  -- call (void)
    ],
    term := .jump 4 [6, 5] }

-- Block 14 (%0=x19)
@[expose] def compressBlock_ir_14 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x28c#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .W32 false false 0,  -- %3
      .pure (.symAddr 11 0) [],  -- %4
      .pure (.symAddr 9 0) [],  -- %5
      .load .X64 false true 0,  -- %6
      .pure .zext32to64 [3],  -- %7
      .undef64,  -- %8
      .undef64,  -- %9
      .undef64,  -- %10
      .undef64,  -- %11
      .undef64,  -- %12
      .call 8 [6, 8, 5, 4, 3, 2, 1, 0] 0  -- call (void)
    ],
    term := .jump 11 [12] }

@[expose] def compressBlockIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64],
    retTys := [],
    allocas := [],
    blocks := [compressBlock_ir_0, compressBlock_ir_1, compressBlock_ir_2, compressBlock_ir_3, compressBlock_ir_4, compressBlock_ir_5, compressBlock_ir_6, compressBlock_ir_7, compressBlock_ir_8, compressBlock_ir_9, compressBlock_ir_10, compressBlock_ir_11, compressBlock_ir_12, compressBlock_ir_13, compressBlock_ir_14] }

private def compressBlockBlockOffs : List Nat := [0, 32, 68, 72, 84, 96, 120, 184, 192, 324, 332, 428, 444, 456, 480]

private def compressBlockChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], compressBlock_blkBytes_0), ([], compressBlock_blkBytes_1), ([], compressBlock_blkBytes_2), ([], compressBlock_blkBytes_3), ([], compressBlock_blkBytes_4), ([], compressBlock_blkBytes_5), ([], compressBlock_blkBytes_6), ([], compressBlock_blkBytes_7), ([], compressBlock_blkBytes_8), ([], compressBlock_blkBytes_9), ([], compressBlock_blkBytes_10), ([], compressBlock_blkBytes_11), ([], compressBlock_blkBytes_12), ([], compressBlock_blkBytes_13), ([], compressBlock_blkBytes_14)]

private def compressBlockTail : List (BitVec 8) := []

private theorem compressBlock_meta_ok :
    checkFnCertMeta bZ2_compressBlockAtom compressBlockMachCFG compressBlockHints compressBlockIR compressBlockChunks compressBlockTail compressBlockBlockOffs = true := by
  decide +kernel

private theorem compressBlock_blk0_mach :
    checkFnMachBlockBytes bZ2_compressBlockAtom.relocs compressBlock_blkBytes_0 compressBlock_blk_0 = true := by
  decide +kernel
private theorem compressBlock_blk0_lift :
    (liftFnBlockFast compressBlockBlockOffs compressBlockHints 0 compressBlock_blk_0 == some compressBlock_ir_0) = true := by
  decide +kernel
private theorem compressBlock_blk1_mach :
    checkFnMachBlockBytes bZ2_compressBlockAtom.relocs compressBlock_blkBytes_1 compressBlock_blk_1 = true := by
  decide +kernel
private theorem compressBlock_blk1_lift :
    (liftFnBlockFast compressBlockBlockOffs compressBlockHints 1 compressBlock_blk_1 == some compressBlock_ir_1) = true := by
  decide +kernel
private theorem compressBlock_blk2_mach :
    checkFnMachBlockBytes bZ2_compressBlockAtom.relocs compressBlock_blkBytes_2 compressBlock_blk_2 = true := by
  decide +kernel
private theorem compressBlock_blk2_lift :
    (liftFnBlockFast compressBlockBlockOffs compressBlockHints 2 compressBlock_blk_2 == some compressBlock_ir_2) = true := by
  decide +kernel
private theorem compressBlock_blk3_mach :
    checkFnMachBlockBytes bZ2_compressBlockAtom.relocs compressBlock_blkBytes_3 compressBlock_blk_3 = true := by
  decide +kernel
private theorem compressBlock_blk3_lift :
    (liftFnBlockFast compressBlockBlockOffs compressBlockHints 3 compressBlock_blk_3 == some compressBlock_ir_3) = true := by
  decide +kernel
private theorem compressBlock_blk4_mach :
    checkFnMachBlockBytes bZ2_compressBlockAtom.relocs compressBlock_blkBytes_4 compressBlock_blk_4 = true := by
  decide +kernel
private theorem compressBlock_blk4_lift :
    (liftFnBlockFast compressBlockBlockOffs compressBlockHints 4 compressBlock_blk_4 == some compressBlock_ir_4) = true := by
  decide +kernel
private theorem compressBlock_blk5_mach :
    checkFnMachBlockBytes bZ2_compressBlockAtom.relocs compressBlock_blkBytes_5 compressBlock_blk_5 = true := by
  decide +kernel
private theorem compressBlock_blk5_lift :
    (liftFnBlockFast compressBlockBlockOffs compressBlockHints 5 compressBlock_blk_5 == some compressBlock_ir_5) = true := by
  decide +kernel
private theorem compressBlock_blk6_mach :
    checkFnMachBlockBytes bZ2_compressBlockAtom.relocs compressBlock_blkBytes_6 compressBlock_blk_6 = true := by
  decide +kernel
private theorem compressBlock_blk6_lift :
    (liftFnBlockFast compressBlockBlockOffs compressBlockHints 6 compressBlock_blk_6 == some compressBlock_ir_6) = true := by
  decide +kernel
private theorem compressBlock_blk7_mach :
    checkFnMachBlockBytes bZ2_compressBlockAtom.relocs compressBlock_blkBytes_7 compressBlock_blk_7 = true := by
  decide +kernel
private theorem compressBlock_blk7_lift :
    (liftFnBlockFast compressBlockBlockOffs compressBlockHints 7 compressBlock_blk_7 == some compressBlock_ir_7) = true := by
  decide +kernel
private theorem compressBlock_blk8_mach :
    checkFnMachBlockBytes bZ2_compressBlockAtom.relocs compressBlock_blkBytes_8 compressBlock_blk_8 = true := by
  decide +kernel
private theorem compressBlock_blk8_lift :
    (liftFnBlockFast compressBlockBlockOffs compressBlockHints 8 compressBlock_blk_8 == some compressBlock_ir_8) = true := by
  decide +kernel
private theorem compressBlock_blk9_mach :
    checkFnMachBlockBytes bZ2_compressBlockAtom.relocs compressBlock_blkBytes_9 compressBlock_blk_9 = true := by
  decide +kernel
private theorem compressBlock_blk9_lift :
    (liftFnBlockFast compressBlockBlockOffs compressBlockHints 9 compressBlock_blk_9 == some compressBlock_ir_9) = true := by
  decide +kernel
private theorem compressBlock_blk10_mach :
    checkFnMachBlockBytes bZ2_compressBlockAtom.relocs compressBlock_blkBytes_10 compressBlock_blk_10 = true := by
  decide +kernel
private theorem compressBlock_blk10_lift :
    (liftFnBlockFast compressBlockBlockOffs compressBlockHints 10 compressBlock_blk_10 == some compressBlock_ir_10) = true := by
  decide +kernel
private theorem compressBlock_blk11_mach :
    checkFnMachBlockBytes bZ2_compressBlockAtom.relocs compressBlock_blkBytes_11 compressBlock_blk_11 = true := by
  decide +kernel
private theorem compressBlock_blk11_lift :
    (liftFnBlockFast compressBlockBlockOffs compressBlockHints 11 compressBlock_blk_11 == some compressBlock_ir_11) = true := by
  decide +kernel
private theorem compressBlock_blk12_mach :
    checkFnMachBlockBytes bZ2_compressBlockAtom.relocs compressBlock_blkBytes_12 compressBlock_blk_12 = true := by
  decide +kernel
private theorem compressBlock_blk12_lift :
    (liftFnBlockFast compressBlockBlockOffs compressBlockHints 12 compressBlock_blk_12 == some compressBlock_ir_12) = true := by
  decide +kernel
private theorem compressBlock_blk13_mach :
    checkFnMachBlockBytes bZ2_compressBlockAtom.relocs compressBlock_blkBytes_13 compressBlock_blk_13 = true := by
  decide +kernel
private theorem compressBlock_blk13_lift :
    (liftFnBlockFast compressBlockBlockOffs compressBlockHints 13 compressBlock_blk_13 == some compressBlock_ir_13) = true := by
  decide +kernel
private theorem compressBlock_blk14_mach :
    checkFnMachBlockBytes bZ2_compressBlockAtom.relocs compressBlock_blkBytes_14 compressBlock_blk_14 = true := by
  decide +kernel
private theorem compressBlock_blk14_lift :
    (liftFnBlockFast compressBlockBlockOffs compressBlockHints 14 compressBlock_blk_14 == some compressBlock_ir_14) = true := by
  decide +kernel

theorem compressBlock_decompiled :
    checkFnDecompiled bZ2_compressBlockAtom compressBlockMachCFG compressBlockHints compressBlockIR = true :=
  checkFnDecompiled_of_perBlock compressBlockChunks compressBlockTail compressBlockBlockOffs compressBlock_meta_ok
    (.cons compressBlock_blk0_mach (.cons compressBlock_blk1_mach (.cons compressBlock_blk2_mach (.cons compressBlock_blk3_mach (.cons compressBlock_blk4_mach (.cons compressBlock_blk5_mach (.cons compressBlock_blk6_mach (.cons compressBlock_blk7_mach (.cons compressBlock_blk8_mach (.cons compressBlock_blk9_mach (.cons compressBlock_blk10_mach (.cons compressBlock_blk11_mach (.cons compressBlock_blk12_mach (.cons compressBlock_blk13_mach (.cons compressBlock_blk14_mach .nil)))))))))))))))
    (.cons compressBlock_blk0_lift (.cons compressBlock_blk1_lift (.cons compressBlock_blk2_lift (.cons compressBlock_blk3_lift (.cons compressBlock_blk4_lift (.cons compressBlock_blk5_lift (.cons compressBlock_blk6_lift (.cons compressBlock_blk7_lift (.cons compressBlock_blk8_lift (.cons compressBlock_blk9_lift (.cons compressBlock_blk10_lift (.cons compressBlock_blk11_lift (.cons compressBlock_blk12_lift (.cons compressBlock_blk13_lift (.cons compressBlock_blk14_lift .nil)))))))))))))))

theorem compressBlock_all64 : compressBlockHints.allBlockIn64 = true := by
  decide +kernel

theorem compressBlock_relocs_eq : bZ2_compressBlockAtom.relocs = [{ offset := 0x58, kind := .call26, target := .sym "BZ2_blockSort" false, addend := 0 }, { offset := 0x7c, kind := .call26, target := .sym "BZ2_bsInitWrite" false, addend := 0 }, { offset := 0x88, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 }, { offset := 0x94, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 }, { offset := 0xa0, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 }, { offset := 0xb0, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 }, { offset := 0xc8, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 }, { offset := 0xd4, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 }, { offset := 0xe0, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 }, { offset := 0xec, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 }, { offset := 0xf8, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 }, { offset := 0x104, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 }, { offset := 0x110, kind := .call26, target := .atom bsPutUInt32AtomId 0, addend := 0 }, { offset := 0x120, kind := .call26, target := .atom bsWAtomId 0, addend := 0 }, { offset := 0x130, kind := .call26, target := .atom bsWAtomId 0, addend := 0 }, { offset := 0x138, kind := .call26, target := .atom generateMTFValuesAtomId 0, addend := 0 }, { offset := 0x140, kind := .call26, target := .atom sendMTFValuesAtomId 0, addend := 0 }, { offset := 0x154, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 }, { offset := 0x160, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 }, { offset := 0x16c, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 }, { offset := 0x178, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 }, { offset := 0x184, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 }, { offset := 0x190, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 }, { offset := 0x19c, kind := .call26, target := .atom bsPutUInt32AtomId 0, addend := 0 }, { offset := 0x1b8, kind := .jump26, target := .atom bsFinishWriteAtomId 0, addend := 0 }, { offset := 0x1c8, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 }, { offset := 0x1cc, kind := .adrpHi21, target := .atom str1_1_off0AtomId 0, addend := 0 }, { offset := 0x1d0, kind := .addLo12, target := .atom str1_1_off0AtomId 0, addend := 0 }, { offset := 0x1d4, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 }, { offset := 0x1d8, kind := .call26, target := .sym "fprintf" false, addend := 0 }, { offset := 0x1e0, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 }, { offset := 0x1e8, kind := .adrpHi21, target := .atom str1_1_off3eAtomId 0, addend := 0 }, { offset := 0x1ec, kind := .addLo12, target := .atom str1_1_off3eAtomId 0, addend := 0 }, { offset := 0x1f0, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 }, { offset := 0x1f4, kind := .call26, target := .sym "fprintf" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .atom bsFinishWriteAtomId 0 => [0x1b8]
--   .atom bsPutUCharAtomId 0 => [0x88, 0x94, 0xa0, 0xb0, 0xc8, 0xd4, 0xe0, 0xec, 0xf8, 0x104, 0x154, 0x160, 0x16c, 0x178, 0x184, 0x190]
--   .atom bsPutUInt32AtomId 0 => [0x110, 0x19c]
--   .atom bsWAtomId 0 => [0x120, 0x130]
--   .atom generateMTFValuesAtomId 0 => [0x138]
--   .atom sendMTFValuesAtomId 0 => [0x140]
--   .sym "BZ2_blockSort" false => [0x58]
--   .sym "BZ2_bsInitWrite" false => [0x7c]
--   .sym "fprintf" false => [0x1d8, 0x1f4]
theorem compressBlock_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x58, 0x7c, 0x88, 0x94, 0xa0, 0xb0, 0xc8, 0xd4, 0xe0, 0xec, 0xf8, 0x104, 0x110, 0x120, 0x130, 0x138, 0x140, 0x154, 0x160, 0x16c, 0x178, 0x184, 0x190, 0x19c, 0x1b8, 0x1d8, 0x1f4], pl.veneerAt bZ2_compressBlockAtom.id off = none) :
    ∀ r ∈ bZ2_compressBlockAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_compressBlockAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (bZ2_compressBlockAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x58, 0x7c, 0x88, 0x94, 0xa0, 0xb0, 0xc8, 0xd4, 0xe0, 0xec, 0xf8, 0x104, 0x110, 0x120, 0x130, 0x138, 0x140, 0x154, 0x160, 0x16c, 0x178, 0x184, 0x190, 0x19c, 0x1b8, 0x1d8, 0x1f4].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem compressBlock_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt bZ2_compressBlockAtom.id off = none)
    (hoffs : (bZ2_compressBlockAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ bZ2_compressBlockAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_compressBlockAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.BZ2_compressBlock
