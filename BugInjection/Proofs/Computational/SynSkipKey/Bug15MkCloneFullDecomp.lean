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
# Compact VDec Decompilation for `bug15MkCloneFull`

Kernel-checked `checkFnDecompiled` certificate via `SynSkipKey.MutantVDecCompact`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.SynSkipKey.Bug15MkCloneFullDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift CryptoVerification.BugInjection.MutantAtoms
open BugInjection.Proofs.Computational.Tier1a.VDecCompact
open BugInjection.Proofs.Computational.SynSkipKey.MutantVDecCompact

def savedSlots_0 : List (Loc × SymVal) :=
  savedCalleeSlots 1 [.x29, .x30, .x28, .x27, .x26, .x25, .x24, .x23, .x22, .x21, .x20, .x19]

def bug15MkCloneFullHints : FnHints :=
  { layout := {
      frameSize := 112, maxCalleeStack := 0,
      regions := [
        .pad 0 8, .slot 0 8 8, .slot 1 16 8, .slot 2 24 8, .slot 3 32 8, .slot 4 40 8,
        .slot 5 48 8, .slot 6 56 8, .slot 7 64 8, .slot 8 72 8, .slot 9 80 8,
        .slot 10 88 8, .slot 11 96 8, .slot 12 104 8
      ] },
    blockIns := [
      mkBIn 0 allEntryCalleeGprs (g64 [0, 1]),
      mkBIn (-112) savedSlots_0 (g64 [23, 20, 28, 19]),
      mkBIn (-112) savedSlots_0 (g64 [22, 20, 0, 23, 28, 19]),
      mkBIn (-112) savedSlots_0 (g64 [23, 22, 21, 28, 19, 20]),
      mkBIn (-112) savedSlots_0 (g64 [25, 22, 0, 23, 21, 28, 19, 20]),
      mkBIn (-112) savedSlots_0
        (g64 [23, 25, 21, 28, 19, 20, 22, 24]),
      mkBIn (-112) savedSlots_0
        (g64 [27, 25, 0, 23, 21, 28, 19, 20, 22, 24]),
      mkBIn (-112) savedSlots_0
        (g64 [21, 28, 23, 27, 19, 20, 22, 24, 25, 26]),
      mkBIn (-112) savedSlots_0
        [(.gpr 28#5, .i64), (.gpr 27#5, .i64), (.gpr 0#5, .i64), (.gpr 21#5, .i64), (.slot 0, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64)],
      mkBIn (-112) savedSlots_0 (g64 [23, 28, 19, 20, 0]),
      mkBIn (-112) savedSlots_0 (g64 [23, 21, 28, 19, 20, 22, 0]),
      mkBIn (-112) savedSlots_0
        (g64 [23, 21, 28, 19, 20, 22, 24, 25, 0]),
      mkBIn (-112) savedSlots_0
        (g64 [19, 28, 20, 21, 22, 24, 25, 26, 27, 0]),
      mkBIn (-112) savedSlots_0
        (g64 [19, 28, 20, 21, 22, 24, 25, 26, 27, 23, 0]),
      mkBIn (-112) [] [],
      mkBIn (-112) [] [],
      mkBIn (-112) [] [],
      mkBIn (-112) [] []
    ],
    retRegs := [(.gpr 0#5, .i64)] }

def bug15MkCloneFullBlocks : List MutantBlock := [
  mb 52, mb 24, mb 24, mb 24, mb 24, mb 24, mb 24, mb 32, mb 28,
  mb 12, mb 12, mb 12, mbFall 4, mb 60, mbUnreach, mbUnreach 12,
  mbUnreach 12, mbUnreach 12
]

abbrev bug15MkCloneFullAtomRef : CodeAtom :=
  rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom

abbrev bug15MkCloneFullSymSigs : List (TargetRef × Nat × Nat) := [
  (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
    2, 1), (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, 0, 0), (.sym "memcpy" false, 3, 1)
]

def bug15MkCloneFullCompact : MutantCompactFn :=
  { atom := bug15MkCloneFullAtomRef
    symSigs := bug15MkCloneFullSymSigs
    blocks := bug15MkCloneFullBlocks
    hints := bug15MkCloneFullHints }

def bug15MkCloneFull_ir_0 : BasicBlock :=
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
      .pure .zext32to64 [4],  -- %12
      .pure .zext32to64 [5]  -- %13
    ],
    term := .condBr (.eqZero64 9) 9 [4, 1, 2, 9, 13] 1 [4, 9, 0, 2] }

def bug15MkCloneFull_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .X64 false true 0,  -- %6
      .call 1 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 6],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .zext32to64 [0],  -- %10
      .call 0 [2, 0] 1  -- %11
    ],
    term := .condBr (.eqZero64 0) 14 [] 2 [5, 10, 0, 11, 9, 8] }

def bug15MkCloneFull_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 7],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 8],  -- %11
      .call 2 [9, 4, 2] 1,  -- %12
      .pure (.const64 0x28#64) [],  -- %13
      .pure .add64 [10, 0],  -- %14
      .load .X64 false true 0  -- %15
    ],
    term := .condBr (.eqZero64 0) 10 [12, 4, 11, 10, 14, 0, 3] 3 [12, 0, 4, 11, 10, 14] }

def bug15MkCloneFull_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .X64 false true 0,  -- %8
      .call 1 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .pure .zext32to64 [0],  -- %12
      .call 0 [2, 0] 1  -- %13
    ],
    term := .condBr (.eqZero64 0) 15 [] 4 [5, 12, 0, 13, 11, 10, 9, 8] }

def bug15MkCloneFull_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 9],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 10],  -- %13
      .call 2 [11, 4, 2] 1,  -- %14
      .pure (.const64 0x40#64) [],  -- %15
      .pure .add64 [12, 0],  -- %16
      .load .X64 false true 0  -- %17
    ],
    term := .condBr (.eqZero64 0) 11 [14, 13, 12, 11, 10, 16, 4, 0, 3] 5 [14, 0, 13, 12, 11, 10, 16, 4] }

def bug15MkCloneFull_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x38#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .X64 false true 0,  -- %10
      .call 1 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 10],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .zext32to64 [0],  -- %14
      .call 0 [2, 0] 1  -- %15
    ],
    term := .condBr (.eqZero64 0) 16 [] 6 [5, 14, 0, 15, 13, 12, 11, 10, 9, 8] }

def bug15MkCloneFull_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 10],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 11],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 12],  -- %15
      .call 2 [13, 4, 2] 1,  -- %16
      .pure (.const64 0x58#64) [],  -- %17
      .pure .add64 [14, 0],  -- %18
      .load .X64 false true 0  -- %19
    ],
    term := .condBr (.eqZero64 0) 12 [13, 14, 12, 15, 11, 10, 18, 4, 0, 3] 7 [15, 14, 16, 0, 13, 12, 11, 10, 18, 4] }

def bug15MkCloneFull_ir_7 : BasicBlock :=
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
    term := .condBr (.eqZero64 1) 17 [] 8 [6, 18, 1, 0, 21, 17, 16, 15, 14, 13, 12] }

def bug15MkCloneFull_ir_8 : BasicBlock :=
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
    term := .jump 13 [16, 0, 15, 17, 14, 13, 12, 11, 20, 5, 4] }

def bug15MkCloneFull_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %5
      .pure (.const64 0x28#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .X64 false true 0,  -- %8
      .pure .zext32to64 [3],  -- %9
      .pure .zext32to64 [4]  -- %10
    ],
    term := .condBr (.neZero64 2) 3 [10, 2, 1, 9, 8, 7] 10 [10, 0, 9, 8, 7, 2, 6] }

def bug15MkCloneFull_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %7
      .pure (.const64 0x40#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .X64 false true 0,  -- %10
      .pure .zext32to64 [3],  -- %11
      .pure .zext32to64 [4]  -- %12
    ],
    term := .condBr (.neZero64 2) 5 [12, 2, 11, 10, 9, 8, 7, 1] 11 [12, 11, 10, 9, 8, 7, 0, 2, 6] }

def bug15MkCloneFull_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %9
      .pure (.const64 0x58#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .load .X64 false true 0,  -- %12
      .pure .zext32to64 [3],  -- %13
      .pure .zext32to64 [4]  -- %14
    ],
    term := .condBr (.neZero64 2) 7 [13, 12, 14, 2, 11, 10, 9, 8, 7, 1] 12 [11, 12, 10, 13, 9, 8, 7, 0, 2, 6] }

def bug15MkCloneFull_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %10
      .pure .zext32to64 [0]  -- %11
    ],
    term := .jump 13 [11, 10, 9, 8, 7, 6, 5, 4, 3, 0, 2] }

def bug15MkCloneFull_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x60#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .pure .trunc64to32 [11],  -- %13
      .store .W32 1 0,  -- effect
      .storePair64 13 11 10,  -- effect
      .pure (.const64 0x10#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .storePair64 0 13 11,  -- effect
      .pure (.const64 0x20#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .storePair64 0 12 13,  -- effect
      .pure (.const64 0x30#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .storePair64 0 13 12,  -- effect
      .pure (.const64 0x40#64) [],  -- %20
      .pure .add64 [20, 0],  -- %21
      .storePair64 0 15 13,  -- effect
      .pure (.const64 0x50#64) [],  -- %22
      .pure .add64 [22, 0],  -- %23
      .storePair64 0 14 15  -- effect
    ],
    term := .ret [13] }

def bug15MkCloneFullIrOverrides : List (Nat × BasicBlock) := [
  (0, bug15MkCloneFull_ir_0), (1, bug15MkCloneFull_ir_1),
  (2, bug15MkCloneFull_ir_2), (3, bug15MkCloneFull_ir_3),
  (4, bug15MkCloneFull_ir_4), (5, bug15MkCloneFull_ir_5),
  (6, bug15MkCloneFull_ir_6), (7, bug15MkCloneFull_ir_7),
  (8, bug15MkCloneFull_ir_8), (9, bug15MkCloneFull_ir_9),
  (10, bug15MkCloneFull_ir_10), (11, bug15MkCloneFull_ir_11),
  (12, bug15MkCloneFull_ir_12), (13, bug15MkCloneFull_ir_13)
]

def bug15MkCloneFullMachCFG : FnMachCFG :=
  { entry := 0
    symSigs := bug15MkCloneFullSymSigs
    blocks := bug15MkCloneFullCompact.machBlocks }

def bug15MkCloneFullIR : IRFn :=
  { name := "", entry := 0
    params := [.i64, .i64]
    retTys := [.i64], allocas := []
    blocks := bug15MkCloneFullCompact.irBlocks bug15MkCloneFullIrOverrides }

private theorem bug15MkCloneFull_meta_ok :
    checkFnCertMeta bug15MkCloneFullAtomRef bug15MkCloneFullMachCFG bug15MkCloneFullHints bug15MkCloneFullIR
      bug15MkCloneFullCompact.chunks bug15MkCloneFullCompact.tailBytes bug15MkCloneFullCompact.blockOffs = true := by
  decide +kernel

private theorem bug15MkCloneFull_mach_c0 :
    (((bug15MkCloneFullCompact.blockOffs.zip bug15MkCloneFullCompact.blocks).drop 0).take 16).all
      bug15MkCloneFullCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug15MkCloneFull_lift_c0 :
    ((((bug15MkCloneFullCompact.blockOffs.zip bug15MkCloneFullCompact.blocks).zipIdx 0).drop 0).take 16).all
      (bug15MkCloneFullCompact.checkLiftEntryDirect bug15MkCloneFullCompact.blockOffs bug15MkCloneFullIrOverrides) = true := by
  decide +kernel
private theorem bug15MkCloneFull_mach_c1 :
    (((bug15MkCloneFullCompact.blockOffs.zip bug15MkCloneFullCompact.blocks).drop 16).take 16).all
      bug15MkCloneFullCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug15MkCloneFull_lift_c1 :
    ((((bug15MkCloneFullCompact.blockOffs.zip bug15MkCloneFullCompact.blocks).zipIdx 0).drop 16).take 16).all
      (bug15MkCloneFullCompact.checkLiftEntryDirect bug15MkCloneFullCompact.blockOffs bug15MkCloneFullIrOverrides) = true := by
  decide +kernel

theorem bug15MkCloneFull_decompiled :
    checkFnDecompiled bug15MkCloneFullAtomRef
      bug15MkCloneFullMachCFG bug15MkCloneFullHints bug15MkCloneFullIR = true := by
  refine bug15MkCloneFullCompact.checkFnDecompiled_ok_direct bug15MkCloneFullIR bug15MkCloneFullIrOverrides rfl bug15MkCloneFull_meta_ok
    (by decide) ?_ ?_ (by decide +kernel)
  · refine list_all_of_chunks _ _ 16 (by decide) fun k => ?_
    match k with
    | 0 => exact bug15MkCloneFull_mach_c0
    | 1 => exact bug15MkCloneFull_mach_c1
    | _ + 2 =>
      have hlen : (bug15MkCloneFullCompact.blockOffs.zip bug15MkCloneFullCompact.blocks).length ≤ 32 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  · refine list_all_of_chunks _ _ 16 (by decide) fun k => ?_
    match k with
    | 0 => exact bug15MkCloneFull_lift_c0
    | 1 => exact bug15MkCloneFull_lift_c1
    | _ + 2 =>
      have hlen : ((bug15MkCloneFullCompact.blockOffs.zip bug15MkCloneFullCompact.blocks).zipIdx 0).length ≤ 32 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl

theorem bug15MkCloneFull_all64 : bug15MkCloneFullHints.allBlockIn64 = true := by
  decide +kernel

end BugInjection.Proofs.Computational.SynSkipKey.Bug15MkCloneFullDecomp
