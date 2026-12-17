/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.Syntax
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Arm64.V4.Arm64Loc

/-!
# AArch64 Calling Conventions & Multi-SP-Adjust Prologues (`ProofLib.Arm64.V4.Arm64CallConv`)

`[OUTSIDE TCB]` Data-driven `CallConv Arm64Loc` profiles, canonical `CallConvTable Arm64Loc`
entries, and multi-SP-adjust `PrologueShape` scanning and validation for AArch64:

- Standard AAPCS64 (`x0..x7`, optional hidden `x8` `sret` pointer, `v0..v7`, callee-saved
  `Arm64Loc.aapcs64Preserved`, 16-byte stack alignment, link-register returns).
- Preserve-almost-everything compiler outline-atomic helper conventions (`__aarch64_cas*`,
  `__aarch64_ldadd*`, `__aarch64_swp*`).
- Custom assembly kernel calling conventions (including non-AAPCS vector/pointer register
  interfaces).
- Multi-SP-adjust prologue scanning over `List Arm64.Instr` (chained negative pre-index
  `stp`/`str` pushes and `sub sp, sp, #imm` adjustments) with decidable AArch64 validation and
  soundness proofs.
-/

open _root_.Arm64
open ProofLib.V4

namespace ProofLib.Arm64.V4

public section

/-! ## 1. Calling Convention Constructors & Standard Profiles -/

/-- Ordered list of AAPCS64 GPR argument/return locations `[x0, ..., x_{k-1}]` (clamped to 8). -/
@[expose] def aapcs64GprLocs (count : Nat) : List Arm64Loc :=
  [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3,
   Arm64Loc.x4, Arm64Loc.x5, Arm64Loc.x6, Arm64Loc.x7].take count

/-- Ordered list of AAPCS64 SIMD/FP argument/return locations `[v0, ..., v_{k-1}]` (clamped to 8). -/
@[expose] def aapcs64VecLocs (count : Nat) : List Arm64Loc :=
  [Arm64Loc.v0, Arm64Loc.v1, Arm64Loc.v2, Arm64Loc.v3,
   Arm64Loc.v4, Arm64Loc.v5, Arm64Loc.v6, Arm64Loc.v7].take count

/-- Construct a `CallConv Arm64Loc` whose `argTys` and `retTys` are derived directly from
    `Arm64Loc.ty`. -/
@[expose] def mkArm64CallConv (argLocs retLocs preservedLocs : List Arm64Loc)
    (stackAlign : Nat := 16) (callerReturnSlot : Bool := false) : CallConv Arm64Loc :=
  { argLocs := argLocs
    retLocs := retLocs
    preservedLocs := preservedLocs
    argTys := argLocs.map Arm64Loc.ty
    retTys := retLocs.map Arm64Loc.ty
    stackAlign := stackAlign
    callerReturnSlot := callerReturnSlot }

/-- `mkArm64CallConv` is well-formed whenever `stackAlign` is strictly positive. -/
theorem mkArm64CallConv_wf (argLocs retLocs preservedLocs : List Arm64Loc)
    (stackAlign : Nat := 16) (callerReturnSlot : Bool := false)
    (hAlign : 0 < stackAlign := by decide) :
    (mkArm64CallConv argLocs retLocs preservedLocs stackAlign callerReturnSlot).wf :=
  ⟨by simp [mkArm64CallConv], by simp [mkArm64CallConv], hAlign⟩

/-- Construct an AAPCS64 `CallConv Arm64Loc` with `gprArgs` GPR arguments (`x0..x7`),
    optional hidden `sret` pointer in `x8`, `vArgs` SIMD/FP arguments (`v0..v7`),
    `gprRets` GPR return values (`x0..x7`), and `vRets` SIMD/FP return values (`v0..v7`).
    Matches `tools/vdec/vdec-arm64/src/call_conv.rs` (`aapcs64_call_conv`). -/
@[expose] def aapcs64CallConv (gprArgs gprRets vArgs vRets : Nat) (usesSret : Bool := false) :
    CallConv Arm64Loc :=
  let argLocs :=
    aapcs64GprLocs gprArgs ++
      (if usesSret then [Arm64Loc.x8] else []) ++
      aapcs64VecLocs vArgs
  let retLocs := aapcs64GprLocs gprRets ++ aapcs64VecLocs vRets
  mkArm64CallConv argLocs retLocs Arm64Loc.aapcs64Preserved 16 false

/-- Every `aapcs64CallConv` descriptor is well-formed. -/
theorem aapcs64CallConv_wf (gprArgs gprRets vArgs vRets : Nat) (usesSret : Bool := false) :
    (aapcs64CallConv gprArgs gprRets vArgs vRets usesSret).wf :=
  mkArm64CallConv_wf _ _ _ 16 false

/-- Default AAPCS64 calling convention (`(x0, x1) -> [x0]`, standard callee-saved set). -/
@[expose] def aapcs64Default : CallConv Arm64Loc :=
  aapcs64CallConv 2 1 0 0 false

/-- `aapcs64Default` is well-formed. -/
theorem aapcs64Default_wf : aapcs64Default.wf :=
  aapcs64CallConv_wf 2 1 0 0 false

/-- AAPCS64 indirect-struct-return (`sret`) calling convention passing `gprArgs` GPR arguments,
    the hidden `x8` output-buffer pointer, and `vArgs` SIMD/FP arguments, returning `[]`. -/
@[expose] def aapcs64Sret (gprArgs : Nat) (vArgs : Nat := 0) : CallConv Arm64Loc :=
  aapcs64CallConv gprArgs 0 vArgs 0 true

/-- Every `aapcs64Sret` descriptor is well-formed. -/
theorem aapcs64Sret_wf (gprArgs : Nat) (vArgs : Nat := 0) :
    (aapcs64Sret gprArgs vArgs).wf :=
  aapcs64CallConv_wf gprArgs 0 vArgs 0 true

/-- Preserve-almost-everything compiler outline-atomic helper convention (e.g. `__aarch64_cas*`,
    `__aarch64_ldadd*`, `__aarch64_swp*`): takes `argCount` clamped to `1..3` GPR arguments
    (`x0..`), returns `x0`, and preserves all remaining GPRs `x_{args}..x29`, all vector
    registers `v0..v31`, and `sp`. Matches `outline_atomic_call_conv` in Rust. -/
@[expose] def outlineAtomicCallConv (argCount : Nat) : CallConv Arm64Loc :=
  let args := max 1 (min argCount 3)
  let gprs0To29 := ((List.finRange 31).take 30).map Arm64Loc.x
  let argLocs := gprs0To29.take args
  let retLocs := [Arm64Loc.x0]
  let preservedLocs :=
    gprs0To29.drop args ++ (List.finRange 32).map Arm64Loc.v ++ [.sp]
  mkArm64CallConv argLocs retLocs preservedLocs 16 false

/-- Every `outlineAtomicCallConv` descriptor is well-formed. -/
theorem outlineAtomicCallConv_wf (argCount : Nat) :
    (outlineAtomicCallConv argCount).wf :=
  mkArm64CallConv_wf _ _ _ 16 false

/-! ## 2. Custom Assembly Kernel Calling Conventions -/

/-- 2-pointer in-place/out-of-place assembly kernel convention (`(x0, x1) -> []`, standard
    callee-saved set `x19..x29`, `v8..v15`, `sp`). -/
@[expose] def customKernel2PtrCallConv : CallConv Arm64Loc :=
  mkArm64CallConv [Arm64Loc.x0, Arm64Loc.x1] [] Arm64Loc.aapcs64Preserved 16 false

/-- `customKernel2PtrCallConv` is well-formed. -/
theorem customKernel2PtrCallConv_wf : customKernel2PtrCallConv.wf :=
  mkArm64CallConv_wf _ _ _ 16 false

/-- 3-pointer arithmetic assembly kernel convention (`(x0, x1, x2) -> []`, standard
    callee-saved set `x19..x29`, `v8..v15`, `sp`). -/
@[expose] def customKernel3PtrCallConv : CallConv Arm64Loc :=
  mkArm64CallConv [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2] [] Arm64Loc.aapcs64Preserved 16 false

/-- `customKernel3PtrCallConv` is well-formed. -/
theorem customKernel3PtrCallConv_wf : customKernel3PtrCallConv.wf :=
  mkArm64CallConv_wf _ _ _ 16 false

/-- Public C-ABI entry convention for vectorized block kernels (`(x0, x1, x2) -> []`,
    preserving `x19..x29`, `v8..v15`, `sp`). -/
@[expose] def customSimd3PtrCallConv : CallConv Arm64Loc :=
  mkArm64CallConv [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2] [] Arm64Loc.aapcs64Preserved 16 false

/-- `customSimd3PtrCallConv` is well-formed. -/
theorem customSimd3PtrCallConv_wf : customSimd3PtrCallConv.wf :=
  mkArm64CallConv_wf _ _ _ 16 false

/-- Non-AAPCS internal assembly kernel convention passing a 128-bit vector input in `v0` and
    a context pointer in `x2`, returning the 128-bit result in `v0` while preserving
    `x19..x29`, `v8..v15`, and `sp`. -/
@[expose] def customSimdCoreCallConv : CallConv Arm64Loc :=
  mkArm64CallConv [Arm64Loc.v0, Arm64Loc.x2] [Arm64Loc.v0] Arm64Loc.aapcs64Preserved 16 false

/-- `customSimdCoreCallConv` is well-formed. -/
theorem customSimdCoreCallConv_wf : customSimdCoreCallConv.wf :=
  mkArm64CallConv_wf _ _ _ 16 false

/-! ## 3. Canonical `CallConvId` Constants & `CallConvTable Arm64Loc` -/

/-- Canonical `CallConvId` for `aapcs64Default`. -/
@[expose] def ccIdAapcs64Default : CallConvId := 0

/-- Canonical `CallConvId` for `aapcs64Sret 2`. -/
@[expose] def ccIdAapcs64Sret : CallConvId := 1

/-- Canonical `CallConvId` for 1-argument `outlineAtomicCallConv 1`. -/
@[expose] def ccIdOutlineAtomic1 : CallConvId := 2

/-- Canonical `CallConvId` for 2-argument `outlineAtomicCallConv 2`. -/
@[expose] def ccIdOutlineAtomic2 : CallConvId := 3

/-- Canonical `CallConvId` for 3-argument `outlineAtomicCallConv 3`. -/
@[expose] def ccIdOutlineAtomic3 : CallConvId := 4

/-- Canonical `CallConvId` for `customKernel2PtrCallConv`. -/
@[expose] def ccIdCustomKernel2Ptr : CallConvId := 5

/-- Canonical `CallConvId` for `customKernel3PtrCallConv`. -/
@[expose] def ccIdCustomKernel3Ptr : CallConvId := 6

/-- Canonical `CallConvId` for `customSimd3PtrCallConv`. -/
@[expose] def ccIdCustomSimd3Ptr : CallConvId := 7

/-- Canonical `CallConvId` for `customSimdCoreCallConv`. -/
@[expose] def ccIdCustomSimdCore : CallConvId := 8

/-- Build a `CallConvTable Arm64Loc` from an association list of `(CallConvId, CallConv Arm64Loc)`
    entries (first matching key wins). -/
@[expose] def arm64CallConvTableOf (entries : List (CallConvId × CallConv Arm64Loc)) :
    CallConvTable Arm64Loc :=
  { lookup := fun id => (entries.find? fun p => p.1 == id).map Prod.snd }

/-- `arm64CallConvTableOf entries` is well-formed whenever every registered entry is well-formed. -/
theorem arm64CallConvTableOf_wf (entries : List (CallConvId × CallConv Arm64Loc))
    (hwf : ∀ p ∈ entries, p.2.wf) :
    (arm64CallConvTableOf entries).wf := by
  intro id cc hLookup
  simp only [arm64CallConvTableOf, Option.map_eq_some_iff] at hLookup
  rcases hLookup with ⟨p, hFind, rfl⟩
  exact hwf p (List.mem_of_find?_eq_some hFind)

/-- Default AArch64 calling-convention table entries. -/
@[expose] def arm64DefaultCallConvEntries : List (CallConvId × CallConv Arm64Loc) :=
  [ (ccIdAapcs64Default, aapcs64Default)
  , (ccIdAapcs64Sret, aapcs64Sret 2)
  , (ccIdOutlineAtomic1, outlineAtomicCallConv 1)
  , (ccIdOutlineAtomic2, outlineAtomicCallConv 2)
  , (ccIdOutlineAtomic3, outlineAtomicCallConv 3)
  , (ccIdCustomKernel2Ptr, customKernel2PtrCallConv)
  , (ccIdCustomKernel3Ptr, customKernel3PtrCallConv)
  , (ccIdCustomSimd3Ptr, customSimd3PtrCallConv)
  , (ccIdCustomSimdCore, customSimdCoreCallConv)
  ]

/-- Canonical AArch64 `CallConvTable Arm64Loc` containing standard AAPCS64, `sret`, outline-atomic,
    and custom assembly kernel conventions. -/
@[expose] def arm64DefaultCallConvTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf arm64DefaultCallConvEntries

/-- Every entry in `arm64DefaultCallConvTable` is well-formed. -/
theorem arm64DefaultCallConvTable_wf : arm64DefaultCallConvTable.wf := by
  apply arm64CallConvTableOf_wf
  intro p hp
  simp only [arm64DefaultCallConvEntries, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact aapcs64Default_wf
  · exact aapcs64Sret_wf 2
  · exact outlineAtomicCallConv_wf 1
  · exact outlineAtomicCallConv_wf 2
  · exact outlineAtomicCallConv_wf 3
  · exact customKernel2PtrCallConv_wf
  · exact customKernel3PtrCallConv_wf
  · exact customSimd3PtrCallConv_wf
  · exact customSimdCoreCallConv_wf

theorem arm64DefaultCallConvTable_lookup_default :
    arm64DefaultCallConvTable.lookup ccIdAapcs64Default = some aapcs64Default := rfl

theorem arm64DefaultCallConvTable_lookup_sret :
    arm64DefaultCallConvTable.lookup ccIdAapcs64Sret = some (aapcs64Sret 2) := rfl

theorem arm64DefaultCallConvTable_lookup_outlineAtomic2 :
    arm64DefaultCallConvTable.lookup ccIdOutlineAtomic2 = some (outlineAtomicCallConv 2) := rfl

theorem arm64DefaultCallConvTable_lookup_outlineAtomic3 :
    arm64DefaultCallConvTable.lookup ccIdOutlineAtomic3 = some (outlineAtomicCallConv 3) := rfl

theorem arm64DefaultCallConvTable_lookup_customKernel2Ptr :
    arm64DefaultCallConvTable.lookup ccIdCustomKernel2Ptr = some customKernel2PtrCallConv := rfl

theorem arm64DefaultCallConvTable_lookup_customSimdCore :
    arm64DefaultCallConvTable.lookup ccIdCustomSimdCore = some customSimdCoreCallConv := rfl

/-! ## 4. Multi-SP-Adjust Prologue Scanning & Validation -/

/-- Classification of a single decoded `Arm64.Instr` during a multi-SP-adjust prologue scan. -/
inductive PrologueScanAction where
  /-- Strictly negative SP allocation of `bytes` (`bytes > 0`, delta = `-(bytes : Int)`). -/
  | adjust (bytes : Nat)
  /-- Non-SP-modifying prologue instruction (`add x29, sp, #imm`, post-alloc `stp [sp, #off]`,
      `sub sp, sp, #0`, `nop`, `hint`). -/
  | skip
  /-- First non-prologue instruction: terminate scanning. -/
  | stop
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for PrologueScanAction
end

/-- Classify one 64-bit AArch64 instruction for multi-SP-adjust prologue scanning, rejecting
    32-bit `WSP`/`W*` register and sub-64-bit store forms. -/
@[expose] def classifyPrologueInsn (hasAlloc : Bool) : Instr → PrologueScanAction
  | .stp .W64 _ _ (.PreIndex .sp imm) =>
      let delta := imm.toInt
      if delta < 0 then .adjust delta.natAbs else .stop
  | .str .X64 _ (.PreIndex .sp imm) =>
      let delta := imm.toInt
      if delta < 0 then .adjust delta.natAbs else .stop
  | .addSubImm .W64 .SUB .sp .sp imm12 shift12 =>
      let amt := if shift12 then imm12.toNat * 4096 else imm12.toNat
      if amt > 0 then .adjust amt else .skip
  | .addSubImm .W64 .ADD (.gpr 29#5) .sp _ _ =>
      .skip
  | .stp .W64 _ _ (.Offset .sp _) =>
      if hasAlloc then .skip else .stop
  | .nop => .skip
  | .hint _ => .skip
  | _ => .stop

/-- Any `.adjust bytes` produced by `classifyPrologueInsn` has strictly positive `bytes`. -/
theorem classifyPrologueInsn_adjust_pos {hasAlloc : Bool} {insn : Instr} {bytes : Nat}
    (h : classifyPrologueInsn hasAlloc insn = .adjust bytes) :
    0 < bytes := by
  unfold classifyPrologueInsn at h
  split at h
  · dsimp only at h
    split at h
    · cases h; omega
    · cases h
  · dsimp only at h
    split at h
    · cases h; omega
    · cases h
  · dsimp only at h
    split at h <;> (split at h <;> cases h <;> omega)
  · cases h
  · split at h <;> cases h
  · cases h
  · cases h
  · cases h

/-- Recursive helper for `scanMultiSpPrologue` tracking the current instruction index `idx` and
    whether a prior SP allocation has occurred (`hasAlloc`). -/
@[expose] def scanMultiSpPrologueAux (idx : Nat) (hasAlloc : Bool) :
    List Instr → PrologueShape
  | [] => { spAdjusts := [], totalFrameBytes := 0 }
  | insn :: rest =>
      match classifyPrologueInsn hasAlloc insn with
      | .adjust bytes =>
          let tail := scanMultiSpPrologueAux (idx + 1) true rest
          { spAdjusts := { insnOffset := idx, delta := -(bytes : Int) } :: tail.spAdjusts
            totalFrameBytes := bytes + tail.totalFrameBytes }
      | .skip =>
          scanMultiSpPrologueAux (idx + 1) hasAlloc rest
      | .stop =>
          { spAdjusts := [], totalFrameBytes := 0 }

/-- Scan leading AArch64 instructions of an entry block for single- or multi-SP-adjust prologues
    (chains of negative pre-index `stp`/`str` pushes and `sub sp, sp, #imm` allocations). -/
@[expose] def scanMultiSpPrologue (insns : List Instr) : PrologueShape :=
  scanMultiSpPrologueAux 0 false insns

/-- Helper emitting saved `(Arm64Loc, offsetFromEntrySp)` pairs for an optional location. -/
@[expose] def savedLocEntryAux (off : Int) : Option Arm64Loc → List (Arm64Loc × Int)
  | some loc => [(loc, off)]
  | none => []

/-- Helper emitting saved `(Arm64Loc, offsetFromEntrySp)` pairs for one register if representable. -/
@[expose] def savedLocEntry (r : Reg) (off : Int) : List (Arm64Loc × Int) :=
  savedLocEntryAux off (Arm64Loc.ofReg? r)

/-- Recursive helper collecting saved 64-bit callee-register `(loc, offsetFromEntrySp)` records
    during a multi-SP-adjust prologue scan (restricted to 64-bit `.W64` / `.X64` forms). -/
@[expose] def scanMultiSpSavedLocsAux (curSpOff : Int) : List Instr → List (Arm64Loc × Int)
  | [] => []
  | .stp .W64 rt1 rt2 (.PreIndex .sp imm) :: rest =>
      let delta := imm.toInt
      if delta < 0 then
        let nextOff := curSpOff + delta
        savedLocEntry rt1 nextOff ++ savedLocEntry rt2 (nextOff + 8) ++
          scanMultiSpSavedLocsAux nextOff rest
      else []
  | .str .X64 rt (.PreIndex .sp imm) :: rest =>
      let delta := imm.toInt
      if delta < 0 then
        let nextOff := curSpOff + delta
        savedLocEntry rt nextOff ++ scanMultiSpSavedLocsAux nextOff rest
      else []
  | .addSubImm .W64 .SUB .sp .sp imm12 shift12 :: rest =>
      let amt := if shift12 then imm12.toNat * 4096 else imm12.toNat
      scanMultiSpSavedLocsAux (curSpOff - (amt : Int)) rest
  | .addSubImm .W64 .ADD (.gpr 29#5) .sp _ _ :: rest =>
      scanMultiSpSavedLocsAux curSpOff rest
  | .stp .W64 rt1 rt2 (.Offset .sp off) :: rest =>
      if curSpOff < 0 then
        let slotOff := curSpOff + off.toInt
        savedLocEntry rt1 slotOff ++ savedLocEntry rt2 (slotOff + 8) ++
          scanMultiSpSavedLocsAux curSpOff rest
      else []
  | .nop :: rest =>
      scanMultiSpSavedLocsAux curSpOff rest
  | .hint _ :: rest =>
      scanMultiSpSavedLocsAux curSpOff rest
  | _ :: _ => []

/-- Collect `(loc, offsetFromEntrySp)` records for registers saved during a multi-SP-adjust
    AArch64 prologue, matching `PrologueAdjust.saved_locs` in Rust. -/
@[expose] def scanMultiSpSavedLocs (insns : List Instr) : List (Arm64Loc × Int) :=
  scanMultiSpSavedLocsAux 0 insns

/-- True when every `SpAdjustStep` in `steps` has strictly negative `delta`. -/
@[expose] def spAdjustAllNeg (steps : List SpAdjustStep) : Bool :=
  steps.all fun s => decide (s.delta < 0)

/-- True when `steps` have strictly increasing `insnOffset` indices starting at or above `minIdx`. -/
@[expose] def spAdjustOffsetsIncreasingFrom (minIdx : Nat) : List SpAdjustStep → Bool
  | [] => true
  | s :: rest =>
      decide (minIdx ≤ s.insnOffset) && spAdjustOffsetsIncreasingFrom (s.insnOffset + 1) rest

private theorem foldl_delta_shift (steps : List SpAdjustStep) (init : Int) :
    steps.foldl (fun acc s => acc + s.delta) init =
      init + steps.foldl (fun acc s => acc + s.delta) 0 := by
  induction steps generalizing init with
  | nil => simp
  | cons s rest ih =>
      simp only [List.foldl_cons, Int.zero_add]
      rw [ih (init + s.delta), ih s.delta]
      omega

private theorem spAdjustOffsetsIncreasingFrom_mono {m n : Nat} {steps : List SpAdjustStep}
    (hmn : m ≤ n) (h : spAdjustOffsetsIncreasingFrom n steps = true) :
    spAdjustOffsetsIncreasingFrom m steps = true := by
  cases steps with
  | nil => rfl
  | cons s rest =>
      simp only [spAdjustOffsetsIncreasingFrom, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨Nat.le_trans hmn h.1, h.2⟩

private theorem scanMultiSpPrologueAux_netDelta (idx : Nat) (hasAlloc : Bool) (insns : List Instr) :
    (scanMultiSpPrologueAux idx hasAlloc insns).netDelta =
      -((scanMultiSpPrologueAux idx hasAlloc insns).totalFrameBytes : Int) := by
  induction insns generalizing idx hasAlloc with
  | nil => rfl
  | cons insn rest ih =>
      simp only [scanMultiSpPrologueAux]
      cases hCls : classifyPrologueInsn hasAlloc insn with
      | adjust bytes =>
          simp only [PrologueShape.netDelta, List.foldl_cons, Int.zero_add]
          rw [foldl_delta_shift]
          have hTail := ih (idx + 1) true
          simp only [PrologueShape.netDelta] at hTail
          omega
      | skip =>
          exact ih (idx + 1) hasAlloc
      | stop =>
          rfl

private theorem scanMultiSpPrologueAux_allNeg (idx : Nat) (hasAlloc : Bool) (insns : List Instr) :
    spAdjustAllNeg (scanMultiSpPrologueAux idx hasAlloc insns).spAdjusts = true := by
  induction insns generalizing idx hasAlloc with
  | nil => rfl
  | cons insn rest ih =>
      simp only [scanMultiSpPrologueAux]
      cases hCls : classifyPrologueInsn hasAlloc insn with
      | adjust bytes =>
          have hPos : 0 < bytes := classifyPrologueInsn_adjust_pos hCls
          simp only [spAdjustAllNeg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨by omega, ?_⟩
          exact ih (idx + 1) true
      | skip =>
          exact ih (idx + 1) hasAlloc
      | stop =>
          rfl

private theorem scanMultiSpPrologueAux_offsetsIncreasing (idx : Nat) (hasAlloc : Bool)
    (insns : List Instr) :
    spAdjustOffsetsIncreasingFrom idx (scanMultiSpPrologueAux idx hasAlloc insns).spAdjusts = true := by
  induction insns generalizing idx hasAlloc with
  | nil => rfl
  | cons insn rest ih =>
      simp only [scanMultiSpPrologueAux]
      cases hCls : classifyPrologueInsn hasAlloc insn with
      | adjust bytes =>
          simp only [spAdjustOffsetsIncreasingFrom, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨Nat.le_refl idx, ih (idx + 1) true⟩
      | skip =>
          exact spAdjustOffsetsIncreasingFrom_mono (Nat.le_succ idx) (ih (idx + 1) hasAlloc)
      | stop =>
          rfl

/-- For every instruction list `insns`, the summed `netDelta` of `scanMultiSpPrologue insns`
    equals the negation of its `totalFrameBytes`. -/
theorem scanMultiSpPrologue_netDelta_eq_neg_totalFrameBytes (insns : List Instr) :
    (scanMultiSpPrologue insns).netDelta = -((scanMultiSpPrologue insns).totalFrameBytes : Int) :=
  scanMultiSpPrologueAux_netDelta 0 false insns

/-- Every step emitted by `scanMultiSpPrologue insns` has strictly negative delta. -/
theorem scanMultiSpPrologue_allNeg (insns : List Instr) :
    spAdjustAllNeg (scanMultiSpPrologue insns).spAdjusts = true :=
  scanMultiSpPrologueAux_allNeg 0 false insns

/-- Steps emitted by `scanMultiSpPrologue insns` have strictly increasing instruction offsets. -/
theorem scanMultiSpPrologue_offsetsIncreasing (insns : List Instr) :
    spAdjustOffsetsIncreasingFrom 0 (scanMultiSpPrologue insns).spAdjusts = true :=
  scanMultiSpPrologueAux_offsetsIncreasing 0 false insns

end

end ProofLib.Arm64.V4

namespace ProofLib.V4.PrologueShape

open ProofLib.Arm64.V4

public section

/-- Decidable AArch64 validator for a multi-SP-adjust `PrologueShape`, checking:
    1. every SP-adjustment step has strictly negative delta (`s.delta < 0`),
    2. step `insnOffset` indices are strictly increasing,
    3. `p.netDelta = -(p.totalFrameBytes : Int)`, and
    4. `p.totalFrameBytes % 16 = 0` (16-byte AArch64 stack-pointer alignment). -/
@[expose] def isValidArm64 (p : PrologueShape) : Bool :=
  spAdjustAllNeg p.spAdjusts &&
    spAdjustOffsetsIncreasingFrom 0 p.spAdjusts &&
    decide (p.netDelta = -(p.totalFrameBytes : Int)) &&
    decide (p.totalFrameBytes % 16 = 0)

/-- A valid AArch64 `PrologueShape` has `netDelta = -(totalFrameBytes : Int)`. -/
theorem netDelta_eq_neg_totalFrameBytes_of_isValidArm64 {p : PrologueShape}
    (h : p.isValidArm64 = true) :
    p.netDelta = -(p.totalFrameBytes : Int) := by
  simp only [isValidArm64, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

/-- A valid AArch64 `PrologueShape` allocates a 16-byte-aligned total stack frame. -/
theorem totalFrameBytes_aligned_of_isValidArm64 {p : PrologueShape}
    (h : p.isValidArm64 = true) :
    p.totalFrameBytes % 16 = 0 := by
  simp only [isValidArm64, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- Every adjustment step in a valid AArch64 `PrologueShape` has strictly negative delta. -/
theorem step_delta_neg_of_isValidArm64 {p : PrologueShape} (h : p.isValidArm64 = true)
    {s : SpAdjustStep} (hs : s ∈ p.spAdjusts) :
    s.delta < 0 := by
  simp only [isValidArm64, spAdjustAllNeg, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  exact h.1.1.1 s hs

/-- The empty prologue (`spAdjusts := []`, `totalFrameBytes := 0`) is valid on AArch64. -/
theorem isValidArm64_empty :
    PrologueShape.isValidArm64 { spAdjusts := [], totalFrameBytes := 0 } = true := rfl

end

end ProofLib.V4.PrologueShape

namespace ProofLib.Arm64.V4

public section

/-- Any scanned multi-SP-adjust prologue whose total frame size is 16-byte aligned passes
    `PrologueShape.isValidArm64`. -/
theorem scanMultiSpPrologue_isValidArm64_of_aligned (insns : List Instr)
    (hAligned : (scanMultiSpPrologue insns).totalFrameBytes % 16 = 0) :
    (scanMultiSpPrologue insns).isValidArm64 = true := by
  simp only [PrologueShape.isValidArm64, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨scanMultiSpPrologue_allNeg insns, scanMultiSpPrologue_offsetsIncreasing insns⟩,
    scanMultiSpPrologue_netDelta_eq_neg_totalFrameBytes insns⟩, hAligned⟩

end

end ProofLib.Arm64.V4
