/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnSound
public import ProofLib.VDec.Lift.FnCert
public import GeneratedLean.BugInjectionMutantAtoms
public import BugInjection.Proofs.Computational.SynSkipKey.MutantVDecCompact

/-!
# Compact VDec Decompilation for `natBug16MkgGen`

Kernel-checked `checkFnDecompiled` certificate via `SynSkipKey.MutantVDecCompact`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16Decomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift CryptoVerification.BugInjection.MutantAtoms
open BugInjection.Proofs.Computational.Tier1a.VDecCompact
open BugInjection.Proofs.Computational.SynSkipKey.MutantVDecCompact

def savedSlots_0 : List (Loc × SymVal) :=
  savedCalleeSlots 0 [.x29, .x30, .x28, .x25, .x24, .x23, .x22, .x21, .x20, .x19]
def symLocs_0 : List (Loc × SymVal) :=
  ([(.gpr 26#5, .savedCallee .x26),
    (.gpr 27#5, .savedCallee .x27)]
    ++ savedSlots_0)

def natBug16MkgGenHints : FnHints :=
  { layout := {
      frameSize := 480, maxCalleeStack := 0,
      regions := [
        .alloca 0 0 400, .slot 0 400 8, .slot 1 408 8, .slot 2 416 8, .slot 3 424 8,
        .slot 4 432 8, .slot 5 440 8, .slot 6 448 8, .slot 7 456 8, .slot 8 464 8,
        .slot 9 472 8
      ] },
    blockIns := [
      mkBIn 0 allEntryCalleeGprs (g64 [8, 0, 1, 2]),
      mkBIn (-480)
        ([(.gpr 26#5, .savedCallee .x26),
        (.gpr 27#5, .savedCallee .x27),
        (.gpr 29#5, .entrySp (-80))]
        ++ savedSlots_0)
        (g64 [0, 2, 20, 19]),
      mkBIn (-480) symLocs_0 (g64 [22, 21, 19]),
      mkBIn (-480) symLocs_0 (g64 [19]),
      mkBIn (-480) symLocs_0 (g64 [19, 1]),
      mkBIn (-480) symLocs_0 (g64 [0, 19, 20]),
      mkBIn (-480) symLocs_0 [],
      mkBIn (-480) [] []
    ],
    retRegs := [] }

def natBug16MkgGenBlocks : List MutantBlock := [
  mb 48, mb 232, mbFall 16, mb 12, mb 16, mb 52, mb 28,
  mbUnreach
]

abbrev natBug16MkgGenAtomRef : CodeAtom :=
  rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom

abbrev natBug16MkgGenSymSigs : List (TargetRef × Nat × Nat) := [
  (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
    3, 0), (.atom rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId 0, 4, 1), (.atom rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId 0, 5, 1), (.atom lanon_c518ed943afc4d1f65a73b0e5cb56628_175AtomId 0, 0, 0)
]

def natBug16MkgGenCompact : MutantCompactFn :=
  { atom := natBug16MkgGenAtomRef
    symSigs := natBug16MkgGenSymSigs
    blocks := natBug16MkgGenBlocks
    hints := natBug16MkgGenHints }

def natBug16MkgGen_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .load .W32 false false 2,  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 3],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .sub32 [5, 0],  -- %10
      .pure .subFlags32 [6, 1]  -- %11
    ],
    term := .condBr (.flags .NE 0) 5 [10, 5, 3] 1 [10, 8, 3, 5] }

def natBug16MkgGen_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const128 0x0#128) [],  -- %4
      .pure (.const64 0x8#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .loadPair64 0,  -- %7..%8
      .pure (.const64 0x18#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const64 0x20#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .load .W32 false false 0,  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [1, 0],  -- %17
      .pure (.const64 0x0#64) [],  -- %18
      .pure .or64 [0, 10],  -- %19
      .pure (.allocaAddr 0 0) [],  -- %20
      .pure (.const64 0x10#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .storePairQ 0 18 18,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %23
      .pure (.const64 0x30#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .storePairQ 0 21 21,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %26
      .storeQ 0 22,  -- effect
      .pure (.allocaAddr 0 224) [],  -- %27
      .call 2 [0, 10, 26, 8, 16] 1,  -- %28
      .pure (.allocaAddr 0 400) [],  -- %29
      .pure (.const64 0xffffffffffffffd0#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .loadPairQ 0,  -- %32..%33
      .pure (.symAddr 3 0) [],  -- %34
      .pure (.allocaAddr 0 400) [],  -- %35
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %36
      .pure .add64 [1, 0],  -- %37
      .loadQ 0,  -- %38
      .pure (.allocaAddr 0 400) [],  -- %39
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %40
      .pure .add64 [1, 0],  -- %41
      .loadQ 0,  -- %42
      .pure (.const32 0x12#32) [],  -- %43
      .pure (.allocaAddr 0 0) [],  -- %44
      .pure (.const64 0xb0#64) [],  -- %45
      .pure .add64 [1, 0],  -- %46
      .storePairQ 0 14 13,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %47
      .pure (.const64 0xffffffffffffff80#64) [],  -- %48
      .pure .add64 [1, 0],  -- %49
      .loadPairQ 0,  -- %50..%51
      .pure (.allocaAddr 0 0) [],  -- %52
      .pure (.const64 0xd0#64) [],  -- %53
      .pure .add64 [1, 0],  -- %54
      .storeQ 0 16,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %55
      .pure (.const64 0xffffffffffffff70#64) [],  -- %56
      .pure .add64 [1, 0],  -- %57
      .loadQ 0,  -- %58
      .pure (.const32 0x50#32) [],  -- %59
      .pure (.allocaAddr 0 0) [],  -- %60
      .pure (.const64 0xa0#64) [],  -- %61
      .pure .add64 [1, 0],  -- %62
      .storeQ 0 20,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %63
      .pure (.const64 0x60#64) [],  -- %64
      .pure .add64 [1, 0],  -- %65
      .storePairQ 0 15 14,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %66
      .pure (.const64 0xffffffffffffffa0#64) [],  -- %67
      .pure .add64 [1, 0],  -- %68
      .loadPairQ 0,  -- %69..%70
      .pure (.allocaAddr 0 0) [],  -- %71
      .pure (.const64 0x50#64) [],  -- %72
      .pure .add64 [1, 0],  -- %73
      .storeQ 0 15,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %74
      .pure (.const64 0xffffffffffffff50#64) [],  -- %75
      .pure .add64 [1, 0],  -- %76
      .pure .zext32to64 [33],  -- %77
      .storePair64 1 43 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %78
      .pure (.const64 0x80#64) [],  -- %79
      .pure .add64 [1, 0],  -- %80
      .storePairQ 0 11 10,  -- effect
      .pure (.allocaAddr 0 80) [],  -- %81
      .pure (.allocaAddr 0 224) [],  -- %82
      .pure (.allocaAddr 0 0) [],  -- %83
      .pure .zext32to64 [24],  -- %84
      .call 1 [3, 2, 1, 0] 1,  -- %85
      .pure (.const128 0x0#128) [],  -- %86
      .pure (.allocaAddr 0 400) [],  -- %87
      .pure (.const64 0xffffffffffffff50#64) [],  -- %88
      .pure .add64 [1, 0],  -- %89
      .storePairQ 0 3 3,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %90
      .pure (.const64 0xffffffffffffff70#64) [],  -- %91
      .pure .add64 [1, 0],  -- %92
      .storePairQ 0 6 6,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %93
      .pure (.const64 0xffffffffffffff50#64) [],  -- %94
      .pure .add64 [1, 0],  -- %95
      .loadQ 0,  -- %96
      .pure (.allocaAddr 0 400) [],  -- %97
      .pure (.const64 0xffffffffffffff60#64) [],  -- %98
      .pure .add64 [1, 0],  -- %99
      .loadQ 0,  -- %100
      .pure (.allocaAddr 0 400) [],  -- %101
      .pure (.const64 0xffffffffffffff70#64) [],  -- %102
      .pure .add64 [1, 0],  -- %103
      .loadQ 0,  -- %104
      .pure (.allocaAddr 0 400) [],  -- %105
      .pure (.const64 0xffffffffffffff80#64) [],  -- %106
      .pure .add64 [1, 0],  -- %107
      .loadQ 0,  -- %108
      .pure (.allocaAddr 0 0) [],  -- %109
      .pure (.const64 0x80#64) [],  -- %110
      .pure .add64 [1, 0],  -- %111
      .storeQ 0 3,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %112
      .pure (.const64 0x70#64) [],  -- %113
      .pure .add64 [1, 0],  -- %114
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %115
      .pure (.const64 0x60#64) [],  -- %116
      .pure .add64 [1, 0],  -- %117
      .storeQ 0 17,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %118
      .pure (.const64 0x50#64) [],  -- %119
      .pure .add64 [1, 0],  -- %120
      .storeQ 0 24,  -- effect
      .pure (.const64 0x50#64) [],  -- %121
      .pure .add64 [119, 0],  -- %122
      .store .W32 0 108,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %123
      .pure (.const64 0x20#64) [],  -- %124
      .pure .add64 [1, 0],  -- %125
      .loadPairQ 0,  -- %126..%127
      .pure (.allocaAddr 0 0) [],  -- %128
      .pure (.const64 0x40#64) [],  -- %129
      .pure .add64 [1, 0],  -- %130
      .loadQ 0,  -- %131
      .pure (.allocaAddr 0 0) [],  -- %132
      .loadPairQ 0,  -- %133..%134
      .pure (.allocaAddr 0 400) [],  -- %135
      .pure (.const64 0xffffffffffffff90#64) [],  -- %136
      .pure .add64 [1, 0],  -- %137
      .storeQ 0 6,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %138
      .pure (.const64 0xffffffffffffff70#64) [],  -- %139
      .pure .add64 [1, 0],  -- %140
      .storePairQ 0 14 13,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %141
      .pure (.const64 0xffffffffffffff50#64) [],  -- %142
      .pure .add64 [1, 0],  -- %143
      .storePairQ 0 10 9,  -- effect
      .storePairQ 141 10 9,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %144
      .pure (.const64 0xffffffffffffff70#64) [],  -- %145
      .pure .add64 [1, 0],  -- %146
      .loadPairQ 0,  -- %147..%148
      .pure (.allocaAddr 0 400) [],  -- %149
      .pure (.const64 0xffffffffffffff90#64) [],  -- %150
      .pure .add64 [1, 0],  -- %151
      .loadQ 0,  -- %152
      .pure (.const64 0x20#64) [],  -- %153
      .pure .add64 [151, 0],  -- %154
      .storePairQ 0 7 6,  -- effect
      .pure (.const64 0x40#64) [],  -- %155
      .pure .add64 [153, 0],  -- %156
      .storeQ 0 4  -- effect
    ],
    term := .condBr (.eqZero64 149) 3 [153] 2 [148, 149, 153] }

def natBug16MkgGen_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %3
      .pure .or64 [0, 3],  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 4],  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure .zext32to64 [0],  -- %8
      .call 0 [4, 2, 0] 0  -- call (void)
    ],
    term := .jump 3 [6] }

def natBug16MkgGen_ir_3 : BasicBlock :=
  { params := [.i64],
    ops := [
      .load .X64 false true 0,  -- %1
      .pure (.const64 0x1#64) [],  -- %2
      .pure .sub64 [1, 0],  -- %3
      .pure .subFlags64 [2, 1]  -- %4
    ],
    term := .condBr (.flags .LT 0) 6 [] 4 [4, 3] }

def natBug16MkgGen_ir_4 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .X64 false true 0,  -- %4
      .pure (.const32 0x1#32) [],  -- %5
      .pure .zext32to64 [0],  -- %6
      .call 0 [2, 5, 0] 0  -- call (void)
    ],
    term := .jump 6 [] }

def natBug16MkgGen_ir_6 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

def natBug16MkgGenIrOverrides : List (Nat × BasicBlock) := [
  (0, natBug16MkgGen_ir_0), (1, natBug16MkgGen_ir_1),
  (2, natBug16MkgGen_ir_2), (3, natBug16MkgGen_ir_3),
  (4, natBug16MkgGen_ir_4), (6, natBug16MkgGen_ir_6)
]

def natBug16MkgGenMachCFG : FnMachCFG :=
  { entry := 0
    symSigs := natBug16MkgGenSymSigs
    blocks := natBug16MkgGenCompact.machBlocks }

def natBug16MkgGenIR : IRFn :=
  { name := "", entry := 0
    params := [.i64, .i64, .i64, .i64]
    retTys := [], allocas := [400]
    blocks := natBug16MkgGenCompact.irBlocks natBug16MkgGenIrOverrides }

private theorem natBug16MkgGen_meta_ok :
    checkFnCertMeta natBug16MkgGenAtomRef natBug16MkgGenMachCFG natBug16MkgGenHints natBug16MkgGenIR
      natBug16MkgGenCompact.chunks natBug16MkgGenCompact.tailBytes natBug16MkgGenCompact.blockOffs = true := by
  decide +kernel

private theorem natBug16MkgGen_mach_ok :
    (natBug16MkgGenCompact.blockOffs.zip natBug16MkgGenCompact.blocks).all natBug16MkgGenCompact.checkMachEntry = true := by
  decide +kernel

private theorem natBug16MkgGen_lift_ok :
    ((natBug16MkgGenCompact.blockOffs.zip natBug16MkgGenCompact.blocks).zipIdx 0).all
      (natBug16MkgGenCompact.checkLiftEntryDirect natBug16MkgGenCompact.blockOffs natBug16MkgGenIrOverrides) = true := by
  decide +kernel

theorem natBug16MkgGen_decompiled :
    checkFnDecompiled natBug16MkgGenAtomRef
      natBug16MkgGenMachCFG natBug16MkgGenHints natBug16MkgGenIR = true :=
  natBug16MkgGenCompact.checkFnDecompiled_ok_direct natBug16MkgGenIR natBug16MkgGenIrOverrides rfl natBug16MkgGen_meta_ok
    (by decide) natBug16MkgGen_mach_ok natBug16MkgGen_lift_ok (by decide +kernel)

theorem natBug16MkgGen_all64 : natBug16MkgGenHints.allBlockIn64 = true := by
  decide +kernel

end BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16Decomp
