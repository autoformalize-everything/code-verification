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
# Compact VDec Decompilation for `bug15MkClone`

Kernel-checked `checkFnDecompiled` certificate via `SynSkipKey.MutantVDecCompact`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.SynSkipKey.Bug15MkCloneDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift CryptoVerification.BugInjection.MutantAtoms
open BugInjection.Proofs.Computational.Tier1a.VDecCompact
open BugInjection.Proofs.Computational.SynSkipKey.MutantVDecCompact

def savedSlots_0 : List (Loc × SymVal) :=
  savedCalleeSlots 1 [.x29, .x30, .x28, .x27, .x26, .x25, .x24, .x23, .x22, .x21, .x20, .x19]

def bug15MkCloneHints : FnHints :=
  { layout := {
      frameSize := 112, maxCalleeStack := 0,
      regions := [
        .pad 0 8, .slot 0 8 8, .slot 1 16 8, .slot 2 24 8, .slot 3 32 8, .slot 4 40 8,
        .slot 5 48 8, .slot 6 56 8, .slot 7 64 8, .slot 8 72 8, .slot 9 80 8,
        .slot 10 88 8, .slot 11 96 8, .slot 12 104 8
      ] },
    blockIns := [
      mkBIn 0 allEntryCalleeGprs (g64 [0, 1]),
      mkBIn (-112) [] [],
      mkBIn (-112) [] [],
      mkBIn (-112) [] [],
      mkBIn (-112) savedSlots_0
        (g64 [21, 28, 23, 27, 19, 20, 22, 24, 25, 26]),
      mkBIn (-112) savedSlots_0
        [(.gpr 28#5, .i64), (.gpr 27#5, .i64), (.gpr 0#5, .i64), (.gpr 21#5, .i64), (.slot 0, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64)],
      mkBIn (-112) savedSlots_0 (g64 [23, 28, 19, 20]),
      mkBIn (-112) savedSlots_0 (g64 [23, 21, 28, 19, 20, 22]),
      mkBIn (-112) savedSlots_0
        (g64 [23, 21, 28, 19, 20, 22, 24, 25]),
      mkBIn (-112) [] [],
      mkBIn (-112) savedSlots_0
        (g64 [19, 28, 20, 21, 22, 24, 25, 26, 27, 23]),
      mkBIn (-112) [] []
    ],
    retRegs := [] }

def bug15MkCloneBlocks : List MutantBlock := [
  mb 52, mbUnreach, mbUnreach 48, mbUnreach 48, mbGap 48 32,
  mb 28, mb 12, mb 12, mb 12, mbUnreach, mbGap 4 60,
  mbUnreach 36
]

abbrev bug15MkCloneAtomRef : CodeAtom :=
  rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom

abbrev bug15MkCloneSymSigs : List (TargetRef × Nat × Nat) := [
  (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
    2, 1), (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, 0, 0), (.sym "memcpy" false, 3, 1)
]

def bug15MkCloneCompact : MutantCompactFn :=
  { atom := bug15MkCloneAtomRef
    symSigs := bug15MkCloneSymSigs
    blocks := bug15MkCloneBlocks
    hints := bug15MkCloneHints }

def bug15MkClone_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %2
      .pure .add64 [1, 0],  -- %3
      .load .X64 false true 0,  -- %4
      .pure (.const64 0x60#64) [],  -- %5
      .pure .add64 [4, 0],  -- %6
      .load .W32 false false 0,  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 7],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 10],  -- %11
      .pure .zext32to64 [4]  -- %12
    ],
    term := .condBr (.eqZero64 8) 6 [3, 0, 1, 8] 1 [] }

def bug15MkClone_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %10
      .pure .trunc64to32 [9],  -- %11
      .pure .or32 [1, 0],  -- %12
      .pure (.const64 0x50#64) [],  -- %13
      .pure .add64 [11, 0],  -- %14
      .load .X64 false true 0,  -- %15
      .call 1 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 13],  -- %17
      .pure (.const32 0x1#32) [],  -- %18
      .pure .zext32to64 [0],  -- %19
      .call 0 [2, 0] 1,  -- %20
      .pure .zext32to64 [8]  -- %21
    ],
    term := .condBr (.eqZero64 1) 11 [] 5 [6, 18, 1, 0, 21, 17, 16, 15, 14, 13, 12] }

def bug15MkClone_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 11],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 12],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 13],  -- %16
      .call 2 [14, 4, 2] 1,  -- %17
      .pure (.const32 0x0#32) [],  -- %18
      .pure .trunc64to32 [15],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure .zext32to64 [0]  -- %21
    ],
    term := .jump 10 [16, 0, 15, 17, 14, 13, 12, 11, 20, 5] }

def bug15MkClone_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %4
      .pure (.const64 0x28#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .X64 false true 0,  -- %7
      .pure .zext32to64 [3]  -- %8
    ],
    term := .condBr (.neZero64 1) 2 [] 7 [8, 0, 7, 6, 5, 1] }

def bug15MkClone_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %6
      .pure (.const64 0x40#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .load .X64 false true 0,  -- %9
      .pure .zext32to64 [3]  -- %10
    ],
    term := .condBr (.neZero64 1) 3 [] 8 [10, 9, 8, 7, 6, 5, 0, 1] }

def bug15MkClone_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %8
      .pure (.const64 0x58#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .pure .zext32to64 [3]  -- %12
    ],
    term := .condBr (.neZero64 1) 4 [11, 10, 12, 1, 9, 8, 7, 6, 5, 0] 9 [] }

def bug15MkClone_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x60#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .pure .trunc64to32 [10],  -- %12
      .store .W32 1 0,  -- effect
      .storePair64 12 10 9,  -- effect
      .pure (.const64 0x10#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .storePair64 0 12 10,  -- effect
      .pure (.const64 0x20#64) [],  -- %15
      .pure .add64 [15, 0],  -- %16
      .storePair64 0 11 12,  -- effect
      .pure (.const64 0x30#64) [],  -- %17
      .pure .add64 [17, 0],  -- %18
      .storePair64 0 12 11,  -- effect
      .pure (.const64 0x40#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .storePair64 0 14 12,  -- effect
      .pure (.const64 0x50#64) [],  -- %21
      .pure .add64 [21, 0],  -- %22
      .storePair64 0 13 14  -- effect
    ],
    term := .ret [] }

def bug15MkCloneIrOverrides : List (Nat × BasicBlock) := [
  (0, bug15MkClone_ir_0), (4, bug15MkClone_ir_4),
  (5, bug15MkClone_ir_5), (6, bug15MkClone_ir_6),
  (7, bug15MkClone_ir_7), (8, bug15MkClone_ir_8),
  (10, bug15MkClone_ir_10)
]

def bug15MkCloneMachCFG : FnMachCFG :=
  { entry := 0
    symSigs := bug15MkCloneSymSigs
    blocks := bug15MkCloneCompact.machBlocks }

def bug15MkCloneIR : IRFn :=
  { name := "", entry := 0
    params := [.i64, .i64]
    retTys := [], allocas := []
    blocks := bug15MkCloneCompact.irBlocks bug15MkCloneIrOverrides }

private theorem bug15MkClone_meta_ok :
    checkFnCertMeta bug15MkCloneAtomRef bug15MkCloneMachCFG bug15MkCloneHints bug15MkCloneIR
      bug15MkCloneCompact.chunks bug15MkCloneCompact.tailBytes bug15MkCloneCompact.blockOffs = true := by
  decide +kernel

private theorem bug15MkClone_mach_ok :
    (bug15MkCloneCompact.blockOffs.zip bug15MkCloneCompact.blocks).all bug15MkCloneCompact.checkMachEntry = true := by
  decide +kernel

private theorem bug15MkClone_lift_ok :
    ((bug15MkCloneCompact.blockOffs.zip bug15MkCloneCompact.blocks).zipIdx 0).all
      (bug15MkCloneCompact.checkLiftEntryDirect bug15MkCloneCompact.blockOffs bug15MkCloneIrOverrides) = true := by
  decide +kernel

theorem bug15MkClone_decompiled :
    checkFnDecompiled bug15MkCloneAtomRef
      bug15MkCloneMachCFG bug15MkCloneHints bug15MkCloneIR = true :=
  bug15MkCloneCompact.checkFnDecompiled_ok_direct bug15MkCloneIR bug15MkCloneIrOverrides rfl bug15MkClone_meta_ok
    (by decide) bug15MkClone_mach_ok bug15MkClone_lift_ok (by decide +kernel)

theorem bug15MkClone_all64 : bug15MkCloneHints.allBlockIn64 = true := by
  decide +kernel

end BugInjection.Proofs.Computational.SynSkipKey.Bug15MkCloneDecomp
