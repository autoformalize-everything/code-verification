/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Logic.Core
import ProofLib.Arm64.V4.Arm64AtomBridge
import ProofLib.Arm64.V4.Arm64AtomSynth
meta import ProofLib.Arm64.V4.Arm64AtomBridge
meta import ProofLib.Arm64.V4.Arm64AtomSynth

/-!
# ProofLib V4 Atom-Bridge & `SepNoTpidr` Unit Tests (`Arm64AtomBridgeTests`)

Focused regression tests for ProofLib V4 atom-bridge infrastructure:
1. `SepNoTpidr` typeclass instances in `ProofLib.Logic.Core` for process/I/O/memory resources
   (`stdinStream`, `stdoutStream`, `stderrStream`, `fdOwn`, `fdCredit`, `fsEntries`, `brkOwn`,
   `physMem`) and their composition with `reaches_elim_tpidr_discarded`.
2. `ProofLib.Arm64.V4.checkArm64Atom_mapCalleeStacks`: lifting a kernel-checked `.call26`
   certificate from concrete `stackNeed = 0, maxCalleeStack = 16` to arbitrary symbolic
   `n : Nat` with `maxCallee' := Nat.max 16 n`, plus bridge instantiation.
3. Fused `.adrpHi21` + `.addLo12` relocation synthesis (`synthArm64AtomL2`), positive/negative
   `checkArm64Atom` verification, and `arm64AtomBridge_abiLowerSoundTermTpidr` lowering with
   explicit `hDataRefs`.
4. Non-zero SIMD modified-immediate `MOVI` (`movi v1.2d, #0xffffffffffffffff`, `movi v0.8b, #0x80`)
   synthesis and positive/negative `checkArm64Atom` checks.
5. Per-block demonic untracked reads (`blockUndefLocs` / `undefLocs`) across a multi-block CFG
   (including entry-parameter `VarId` shifting in `pruneEntryLocsByLiveness`), positive/negative
   checks, and `arm64AtomBridge_abiLowerSoundTermTpidr` lowering.
6. Non-adjacent standalone `.adrGotPage` + `.ld64GotLo12Nc` GOT relocations (`gotRefs`),
   positive/negative checks, and `arm64AtomBridge_abiLowerSoundTermTpidr` lowering with `hGotRefs`.
7. Standalone `.adrpHi21`, `.addLo12` (`rd ≠ rn`), `.ldst64Lo12` (`LDR`/`STR`), `.ldst32Lo12`
   (`LDR`/`STR`), and direct branches into the second word of a relaxable `ADRP + ADD` pair.
8. Store-exclusive `.stxr` (`.W32` and `.X64`) synthesis and Cert 1 / Cert 2 checking.
9. Unrelocated self-recursive `BL 0x0` synthesis, Cert 1 / Cert 2 checking, `mapCalleeStacks`,
   and bridge soundness.
10. Non-exiting `SVC #0` synthesis, Cert 1 / Cert 2 checking, and bridge soundness.

- **Layer / Role**: AArch64 V4 atom-bridge unit tests (`prooflib-arm64`, `Role::Test`, `0 TCB`).
-/

set_option autoImplicit false

open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.V4.L1
open ProofLib.V4.L2
open ProofLib.Arm64.V4

namespace ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests

/-! ## 1. `SepNoTpidr` Instances for Process / I/O / Memory Resources -/

section SepNoTpidrTests

private example (bs : List (BitVec 8)) : SepNoTpidr (stdinStream bs) := inferInstance
private example (bs : List (BitVec 8)) : SepNoTpidr (stdoutStream bs) := inferInstance
private example (bs : List (BitVec 8)) : SepNoTpidr (stderrStream bs) := inferInstance
private example (fd : BitVec 64) (dq : Dfrac) (entry : AsmCore.FdEntry) :
    SepNoTpidr (fdOwn fd dq entry) := inferInstance
private example (k : Nat) : SepNoTpidr (fdCredit k) := inferInstance
private example (dq : Dfrac) (entries : AsmCore.FsPath → Option AsmCore.FsEntry) :
    SepNoTpidr (fsEntries dq entries) := inferInstance
private example (brkStart brk : BitVec 64) : SepNoTpidr (brkOwn brkStart brk) := inferInstance
private example (bytes : Nat) : SepNoTpidr (physMem bytes) := inferInstance

private example (inBs outBs errBs : List (BitVec 8)) (fd brkStart brk : BitVec 64)
    (dq1 dq2 : Dfrac) (entry : AsmCore.FdEntry) (k bytes : Nat)
    (entries : AsmCore.FsPath → Option AsmCore.FsEntry) :
    SepNoTpidr
      (stdinStream inBs ∗ stdoutStream outBs ∗ stderrStream errBs ∗
       fdOwn fd dq1 entry ∗ fdCredit k ∗ fsEntries dq2 entries ∗
       brkOwn brkStart brk ∗ physMem bytes) :=
  inferInstance

private example (inBs outBs errBs : List (BitVec 8)) (fd brkStart brk : BitVec 64)
    (dq1 dq2 : Dfrac) (entry : AsmCore.FdEntry) (k bytes : Nat)
    (entries : AsmCore.FsPath → Option AsmCore.FsEntry) :
    SepNoTpidrOwn
      (stdinStream inBs ∗ stdoutStream outBs ∗ stderrStream errBs ∗
       fdOwn fd dq1 entry ∗ fdCredit k ∗ fsEntries dq2 entries ∗
       brkOwn brkStart brk ∗ physMem bytes) :=
  inferInstance

private example (onExit : AsmCore.Process.ProcessOutcome → Prop) (pc : BitVec 64)
    (inBs outBs errBs : List (BitVec 8)) (fd brkStart brk : BitVec 64)
    (dq1 dq2 : Dfrac) (entry : AsmCore.FdEntry) (k bytes : Nat)
    (entries : AsmCore.FsPath → Option AsmCore.FsEntry)
    (h : ∀ tp : BitVec 64,
      Reaches onExit pc
        ((stdinStream inBs ∗ stdoutStream outBs ∗ stderrStream errBs ∗
          fdOwn fd dq1 entry ∗ fdCredit k ∗ fsEntries dq2 entries ∗
          brkOwn brkStart brk ∗ physMem bytes) ∗ tpidrOwn .discarded tp)
        (fun _ =>
          (stdinStream inBs ∗ stdoutStream outBs ∗ stderrStream errBs ∗
           fdOwn fd dq1 entry ∗ fdCredit k ∗ fsEntries dq2 entries ∗
           brkOwn brkStart brk ∗ physMem bytes) ∗ tpidrOwn .discarded tp)) :
    Reaches onExit pc
      (stdinStream inBs ∗ stdoutStream outBs ∗ stderrStream errBs ∗
       fdOwn fd dq1 entry ∗ fdCredit k ∗ fsEntries dq2 entries ∗
       brkOwn brkStart brk ∗ physMem bytes)
      (fun _ =>
        stdinStream inBs ∗ stdoutStream outBs ∗ stderrStream errBs ∗
        fdOwn fd dq1 entry ∗ fdCredit k ∗ fsEntries dq2 entries ∗
        brkOwn brkStart brk ∗ physMem bytes) :=
  reaches_elim_tpidr_discarded h

end SepNoTpidrTests

/-! ## Shared Synthetic Fixture Helpers -/

private def wordsToBytesLE (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap AsmCore.leBytes32

private def cc1In1Out : CallConv Arm64Loc := aapcs64CallConv 1 1 0 0 false
private def cc0In1Out : CallConv Arm64Loc := aapcs64CallConv 0 1 0 0 false
private def cc2In1Out : CallConv Arm64Loc := aapcs64CallConv 2 1 0 0 false
private def cc0In2VOut : CallConv Arm64Loc := aapcs64CallConv 0 0 0 2 false
private def cc0In1VOut : CallConv Arm64Loc := aapcs64CallConv 0 0 0 1 false
private def cc3In1Out : CallConv Arm64Loc := aapcs64CallConv 3 1 0 0 false

private def testCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf [(0, cc1In1Out), (1, cc0In1Out), (2, cc2In1Out), (3, cc0In2VOut), (4, cc0In1VOut), (5, cc3In1Out)]

/-! ## 2. `checkArm64Atom_mapCalleeStacks` on a Synthetic `.call26` `CodeAtom` -/

/-- Minimal synthetic `CodeAtom` saving `x29, x30`, calling `widget_callee` via `.call26`,
    restoring `x29, x30`, and returning. -/
private def callAtom : CodeAtom :=
  { id := ⟨"widget_call", 0⟩
    debugName := "widget_caller"
    align := 4
    bytes := wordsToBytesLE
      [ 0xa9bf7bfd#32, -- stp x29, x30, [sp, #-16]!
        0x94000000#32, -- bl widget_callee (.call26 at offset 4)
        0xa8c17bfd#32, -- ldp x29, x30, [sp], #16
        0xd65f03c0#32  -- ret
      ]
    relocs :=
      [ { offset := 4
          kind := .call26
          target := .sym "widget_callee" false
          addend := 0 } ] }

private def callSynthCfg : Arm64AtomSynthConfig :=
  { fnCc := 0
    frameSize := 16
    maxCalleeStack := 16
    chunks := [.saved, .saved]
    callees :=
      [ { sym := 0
          target := .sym "widget_callee" false
          addend := 0
          ccId := 0
          stackNeed := 0
          flavor := .sysv } ] }

private def callHints : Arm64AtomHints :=
  { frameSize := 16
    maxCalleeStack := 16
    chunks := [.saved, .saved]
    spills := []
    callees :=
      [ { sym := 0
          target := .sym "widget_callee" false
          addend := 0
          ccId := 0
          stackNeed := 0
          flavor := .sysv } ]
    blocks :=
      [ { off := 0
          insnsLen := 4
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc1In1Out.argLocs
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc1In1Out
          retState := .inReg
          freeSlots := [-16, -8]
          dead := false } ]
    dataRefs := [] }

private def callFn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64]
          ops := [.call 0 0 [0]]
          term := .ret [0] } ] }

#guard match synthArm64Atom callAtom testCcTable callSynthCfg with
  | .ok (h, fn) => h == callHints && fn == callFn
  | .error _ => false

/-- Concrete Cert 1 check at `stackNeed = 0`, `maxCalleeStack = 16`. -/
theorem callAtom_check_concrete :
    checkArm64Atom callAtom testCcTable callHints callFn = true := by
  decide +kernel

/-- Lifting the kernel-checked `.call26` certificate from concrete `stackNeed = 0`,
    `maxCalleeStack = 16` to arbitrary symbolic callee stack need `n : Nat` with
    `maxCallee' := Nat.max 16 n`. -/
theorem callAtom_check_lifted (n : Nat) :
    checkArm64Atom callAtom testCcTable
      { callHints with
        maxCalleeStack := Nat.max 16 n
        callees := callHints.callees.map fun d => { d with stackNeed := n } }
      callFn = true :=
  checkArm64Atom_mapCalleeStacks callAtom testCcTable callHints callFn
    (Nat.max 16 n) (fun _ => n) callAtom_check_concrete
    (fun _ _ => Nat.le_max_right 16 n)

/-- End-to-end bridge instantiation using the symbolically lifted `.call26` certificate. -/
theorem callAtom_abiLowerSound_lifted
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (n : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded callAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded callAtom pl)
    (hCallee : ∀ (sig : CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc1In1Out n .sysv = some sig →
      envCtx.calls 0 0 spec →
      pl.isUndefWeakTarget (.sym "widget_callee" false) = false ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym "widget_callee" false) 0)
          (V4CallSpec.toCallSpec sig spec))) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr callAtom.id) ctx envCtx
      cc1In1Out (16 + Nat.max 16 n) .sysv callFn := by
  have hCc : testCcTable.lookup callFn.cc = some cc1In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc1In1Out.preservedLocs := fun _ hl => hl
  refine arm64AtomBridge_abiLowerSoundTermTpidr onExit callAtom pl ctx testCcTable cc1In1Out
    { callHints with
      maxCalleeStack := Nat.max 16 n
      callees := callHints.callees.map fun d => { d with stackNeed := n } }
    callFn envCtx hCc hPres hCode hVen (callAtom_check_lifted n) ?_
  intro desc calleeCc sig spec hMem hCalleeCc hSig hCall
  simp only [callHints, List.map_cons, List.map_nil, List.mem_singleton] at hMem
  subst hMem
  have hCcEq : calleeCc = cc1In1Out := by
    have hLk : testCcTable.lookup 0 = some cc1In1Out := rfl
    rw [hLk] at hCalleeCc
    exact Option.some.inj hCalleeCc.symm
  subst hCcEq
  exact hCallee sig spec hSig hCall

/-! ## 3. Fused `.adrpHi21` + `.addLo12` Relocation Synthesis & Bridge Soundness -/

/-- Minimal synthetic `CodeAtom` executing `adrp x0, kTable; add x0, x0, #0; ret` with fused
    `.adrpHi21` (offset 0) and `.addLo12` (offset 4) relocations. -/
private def adrpAtom : CodeAtom :=
  { id := ⟨"widget_adrp", 0⟩
    debugName := "widget_addr_of_table"
    align := 4
    bytes := wordsToBytesLE
      [ 0x90000000#32, -- adrp x0, kTable (.adrpHi21 at offset 0)
        0x91000000#32, -- add x0, x0, #0  (.addLo12 at offset 4)
        0xd65f03c0#32  -- ret
      ]
    relocs :=
      [ { offset := 0
          kind := .adrpHi21
          target := .sym "kTable" false
          addend := 0 },
        { offset := 4
          kind := .addLo12
          target := .sym "kTable" false
          addend := 0 } ] }

private def adrpSynthCfg : Arm64AtomSynthConfig :=
  { fnCc := 1
    frameSize := 0
    maxCalleeStack := 0
    chunks := []
    dataRefs :=
      [ { sym := 0
          target := .sym "kTable" false
          addend := 0 } ] }

private def adrpHints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 3
          entryLocs := []
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc0In1Out
          retState := .inReg
          freeSlots := []
          dead := false } ]
    dataRefs :=
      [ { sym := 0
          target := .sym "kTable" false
          addend := 0 } ] }

private def adrpL1Fn : V4Fn :=
  { cc := 1
    entry := 0
    allocas := []
    blocks :=
      [ { params := []
          ops := [.pure (.symAddr 0 0) []]
          term := .ret [0] } ] }

private def adrpL2Fn : V4Fn := adrpL1Fn

#guard match synthArm64AtomL2 adrpAtom testCcTable adrpSynthCfg with
  | .ok (h, l1, l2) => h == adrpHints && l1 == adrpL1Fn && l2 == adrpL2Fn
  | .error _ => false

/-- Positive Cert 1 check for fused `.adrpHi21` + `.addLo12` lowering. -/
theorem adrpAtom_check_ok :
    checkArm64Atom adrpAtom testCcTable adrpHints adrpL1Fn = true := by
  decide +kernel

/-- Positive Cert 2 check for the synthesized L2 function. -/
theorem adrpAtom_checkRaise_ok :
    checkRaise .erased adrpL1Fn L2Hints.default adrpL2Fn = true := by
  decide +kernel

/-- Negative Cert 1 check: missing `dataRefs` rejects the fused `ADRP+ADD` atom. -/
theorem adrpAtom_check_missing_dataRefs_fails :
    checkArm64Atom adrpAtom testCcTable { adrpHints with dataRefs := [] } adrpL1Fn = false := by
  decide +kernel

/-- Negative Cert 1 check: wrong symbol target in `dataRefs` returns `false`. -/
theorem adrpAtom_check_wrong_target_dataRefs_fails :
    checkArm64Atom adrpAtom testCcTable
      { adrpHints with
        dataRefs := [{ sym := 0, target := .sym "otherTable" false, addend := 0 }] }
      adrpL1Fn = false := by
  decide +kernel

/-- Negative Cert 1 check: wrong addend in `dataRefs` returns `false`. -/
theorem adrpAtom_check_wrong_addend_dataRefs_fails :
    checkArm64Atom adrpAtom testCcTable
      { adrpHints with
        dataRefs := [{ sym := 0, target := .sym "kTable" false, addend := 4 }] }
      adrpL1Fn = false := by
  decide +kernel

-- Negative synthesis checks: missing or mismatched `dataRefs` fail `synthArm64AtomL2`.
#guard !(synthArm64AtomL2 adrpAtom testCcTable { adrpSynthCfg with dataRefs := [] }).isOk

#guard !(synthArm64AtomL2 adrpAtom testCcTable
  { adrpSynthCfg with
    dataRefs := [{ sym := 0, target := .sym "otherTable" false, addend := 0 }] }).isOk

/-- End-to-end `arm64AtomBridge_abiLowerSoundTermTpidr` lowering with explicit `hDataRefs`. -/
theorem adrpAtom_abiLowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded adrpAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded adrpAtom pl)
    (hTable : envCtx.symAddr 0 = pl.resolveTarget (.sym "kTable" false) 0) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr adrpAtom.id) ctx envCtx
      cc0In1Out 0 .sysv adrpL1Fn := by
  have hCc : testCcTable.lookup adrpL1Fn.cc = some cc0In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc0In1Out.preservedLocs := fun _ hl => hl
  refine arm64AtomBridge_abiLowerSoundTermTpidr onExit adrpAtom pl ctx testCcTable cc0In1Out
    adrpHints adrpL1Fn envCtx hCc hPres hCode hVen adrpAtom_check_ok ?_ ?_
  · intro _ _ _ _ hMem
    cases hMem
  · intro desc hMem
    simp only [adrpHints, List.mem_singleton] at hMem
    subst hMem
    simpa using hTable

/-! ## 4. Non-Zero SIMD Modified-Immediate `MOVI` Synthesis & Checking -/

/-- Synthetic `CodeAtom` executing `movi v1.2d, #0xffffffffffffffff; movi v0.8b, #0x80; ret`. -/
private def moviAtom : CodeAtom :=
  { id := ⟨"widget_movi", 0⟩
    debugName := "widget_movi_consts"
    align := 4
    bytes := wordsToBytesLE
      [ 0x6f07e7e1#32, -- movi v1.2d, #0xffffffffffffffff
        0x0f04e400#32, -- movi v0.8b, #0x80
        0xd65f03c0#32  -- ret
      ]
    relocs := [] }

private def moviSynthCfg : Arm64AtomSynthConfig :=
  { fnCc := 3
    frameSize := 0
    maxCalleeStack := 0
    chunks := [] }

private def moviHints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 3
          entryLocs := []
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc0In2VOut
          retState := .inReg
          freeSlots := []
          dead := false } ] }

private def moviL1Fn : V4Fn :=
  { cc := 3
    entry := 0
    allocas := []
    blocks :=
      [ { params := []
          ops :=
            [ .pure (.const128 0xffffffffffffffffffffffffffffffff#128) [],
              .pure (.const128 0x00000000000000008080808080808080#128) [] ]
          term := .ret [0, 1] } ] }

-- Positive synthesis check: both non-zero `MOVI` forms lower to exact 128-bit constants.
#guard match synthArm64AtomL2 moviAtom testCcTable moviSynthCfg with
  | .ok (h, l1, l2) => h == moviHints && l1 == moviL1Fn && l2 == moviL1Fn
  | .error _ => false

/-- Positive Cert 1 check for non-zero `MOVI` constants. -/
theorem moviAtom_check_ok :
    checkArm64Atom moviAtom testCcTable moviHints moviL1Fn = true := by
  decide +kernel

-- Negative Cert 1 checks: corrupted 128-bit constant (wrong all-ones or wrong upper 64 bits of `.8b`).
#guard !checkArm64Atom moviAtom testCcTable moviHints
  { moviL1Fn with
    blocks :=
      [ { params := []
          ops :=
            [ .pure (.const128 0#128) [],
              .pure (.const128 0x00000000000000008080808080808080#128) [] ]
          term := .ret [0, 1] } ] }

#guard !checkArm64Atom moviAtom testCcTable moviHints
  { moviL1Fn with
    blocks :=
      [ { params := []
          ops :=
            [ .pure (.const128 0xffffffffffffffffffffffffffffffff#128) [],
              .pure (.const128 0x80808080808080808080808080808080#128) [] ]
          term := .ret [0, 1] } ] }

-- Negative synthesis check: clobbering unsaved callee-saved `v8` via `movi v8.2d, #0xffffffffffffffff`.
private def moviBadCalleeSavedAtom : CodeAtom :=
  { id := ⟨"widget_movi_bad", 0⟩
    debugName := "widget_movi_bad"
    align := 4
    bytes := wordsToBytesLE
      [ 0x6f07e7e8#32, -- movi v8.2d, #0xffffffffffffffff
        0x0f04e400#32, -- movi v0.8b, #0x80
        0xd65f03c0#32  -- ret
      ]
    relocs := [] }

#guard !(synthArm64Atom moviBadCalleeSavedAtom testCcTable moviSynthCfg).isOk

/-! ## 5. Per-Block Demonic Untracked Reads (`blockUndefLocs` / `undefLocs`) -/

/-- Multi-block `CodeAtom` whose branch target at offset 12 reads both entry parameter `x0`
    and untracked register `x2` (`cbz x0, +12; add x0, x0, #1; ret; add x0, x0, x2; ret`). -/
private def undefAtom : CodeAtom :=
  { id := ⟨"widget_undef", 0⟩
    debugName := "widget_undef_read"
    align := 4
    bytes := wordsToBytesLE
      [ 0xb4000060#32, -- offset 0:  cbz x0, #12
        0x91000400#32, -- offset 4:  add x0, x0, #1
        0xd65f03c0#32, -- offset 8:  ret
        0x8b020000#32, -- offset 12: add x0, x0, x2
        0xd65f03c0#32  -- offset 16: ret
      ]
    relocs := [] }

private def undefSynthCfg : Arm64AtomSynthConfig :=
  { fnCc := 0
    frameSize := 0
    maxCalleeStack := 0
    chunks := []
    blockUndefLocs := [(12, [.x 2])] }

private def undefHints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 1
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc1In1Out.argLocs
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc1In1Out
          retState := .inReg
          freeSlots := []
          dead := false },
        { off := 4
          insnsLen := 2
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [.x 0]
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc1In1Out
          retState := .inReg
          freeSlots := []
          dead := false },
        { off := 12
          insnsLen := 2
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [.x 0]
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc1In1Out
          retState := .inReg
          freeSlots := []
          dead := false
          undefLocs := [.x 2] } ] }

private def undefL1Fn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64]
          ops := [.pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0]]
          term := .condBr 0 2 [2] 1 [2] },
        { params := [.int .w64]
          ops := [.pure (.const .w64 1#64) [], .pure (.bin .add .w64) [1, 0]]
          term := .ret [0] },
        { params := [.int .w64]
          ops := [.undef (.int .w64), .pure (.bin .add .w64) [1, 0]]
          term := .ret [0] } ] }

-- Positive synthesis check: block at offset 12 records `undefLocs = [.x 2]` and prepends
-- `.undef (.int .w64)` while keeping `x0` live across liveness pruning.
#guard match synthArm64AtomL2 undefAtom testCcTable undefSynthCfg with
  | .ok (h, l1, _l2) => h == undefHints && l1 == undefL1Fn
  | .error _ => false

/-- Positive Cert 1 check for per-block `undefLocs`. -/
theorem undefAtom_check_ok :
    checkArm64Atom undefAtom testCcTable undefHints undefL1Fn = true := by
  decide +kernel

-- Negative synthesis checks: omitting `blockUndefLocs` or attempting to seed callee-saved `x19` fails.
#guard !(synthArm64Atom undefAtom testCcTable { undefSynthCfg with blockUndefLocs := [] }).isOk
#guard !(synthArm64Atom undefAtom testCcTable { undefSynthCfg with blockUndefLocs := [(12, [.x 19])] }).isOk

-- Negative Cert 1 checks: dropping `undefLocs` from hints or mismatching `.undef` type rejects the certificate.
#guard !checkArm64Atom undefAtom testCcTable
  { undefHints with blocks := undefHints.blocks.map fun b => { b with undefLocs := [] } }
  undefL1Fn

#guard !checkArm64Atom undefAtom testCcTable undefHints
  { undefL1Fn with
    blocks := undefL1Fn.blocks.map fun b =>
      match b.ops with
      | .undef _ :: rest => { b with ops := .undef .v128 :: rest }
      | _ => b }

#guard !checkArm64Atom undefAtom testCcTable
  { undefHints with
    blocks := undefHints.blocks.map fun b =>
      if b.off == 12 then { b with undefLocs := [.x 19] } else b }
  undefL1Fn

/-- End-to-end `arm64AtomBridge_abiLowerSoundTermTpidr` lowering for a multi-block atom with `undefLocs`. -/
theorem undefAtom_abiLowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded undefAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded undefAtom pl) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr undefAtom.id) ctx envCtx
      cc1In1Out 0 .sysv undefL1Fn := by
  have hCc : testCcTable.lookup undefL1Fn.cc = some cc1In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc1In1Out.preservedLocs := fun _ hl => hl
  refine arm64AtomBridge_abiLowerSoundTermTpidr onExit undefAtom pl ctx testCcTable cc1In1Out
    undefHints undefL1Fn envCtx hCc hPres hCode hVen undefAtom_check_ok ?_
  intro _ _ _ _ hMem
  cases hMem

/-! ## 6. Non-Adjacent Standalone GOT Relocations (`.adrGotPage` + `.ld64GotLo12Nc`) -/

/-- Synthetic `CodeAtom` with non-adjacent `.adrGotPage` (offset 0) and `.ld64GotLo12Nc` (offset 8)
    separated by `add x1, x0, #1` so both relocations are standalone. -/
private def gotAtom : CodeAtom :=
  { id := ⟨"widget_got", 0⟩
    debugName := "widget_got_load"
    align := 4
    bytes := wordsToBytesLE
      [ 0x90000008#32, -- offset 0:  adrp x8, :got:kGlobal      (.adrGotPage)
        0x91000401#32, -- offset 4:  add x1, x0, #1             (separator)
        0xf9400100#32, -- offset 8:  ldr x0, [x8, :got_lo12:kGlobal] (.ld64GotLo12Nc)
        0x8b010000#32, -- offset 12: add x0, x0, x1
        0xd65f03c0#32  -- offset 16: ret
      ]
    relocs :=
      [ { offset := 0
          kind := .adrGotPage
          target := .sym "kGlobal" false
          addend := 0 },
        { offset := 8
          kind := .ld64GotLo12Nc
          target := .sym "kGlobal" false
          addend := 0 } ] }

private def gotSynthCfg : Arm64AtomSynthConfig :=
  { fnCc := 0
    frameSize := 0
    maxCalleeStack := 0
    chunks := []
    gotRefs :=
      [ { pageSym := 0
          targetSym := 1
          target := .sym "kGlobal" false } ] }

private def gotHints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 5
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc1In1Out.argLocs
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc1In1Out
          retState := .inReg
          freeSlots := []
          dead := false } ]
    gotRefs :=
      [ { pageSym := 0
          targetSym := 1
          target := .sym "kGlobal" false } ] }

private def gotL1Fn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64]
          ops :=
            [ .pure (.symAddr 0 0) [],
              .pure (.const .w64 1#64) [],
              .pure (.bin .add .w64) [2, 0],
              .pure (.symAddr 0 0) [],
              .pure (.cmp .eq .w64) [3, 0],
              .assert 0,
              .pure (.symAddr 1 0) [],
              .pure (.bin .add .w64) [0, 3] ]
          term := .ret [0] } ] }

-- Positive synthesis check: both standalone GOT relocations synthesize and raise cleanly.
#guard match synthArm64AtomL2 gotAtom testCcTable gotSynthCfg with
  | .ok (h, l1, _l2) => h == gotHints && l1 == gotL1Fn
  | .error _ => false

/-- Positive Cert 1 check for non-adjacent `.adrGotPage` + `.ld64GotLo12Nc`. -/
theorem gotAtom_check_ok :
    checkArm64Atom gotAtom testCcTable gotHints gotL1Fn = true := by
  decide +kernel

-- Negative Cert 1 checks: missing `gotRefs`, wrong target, wrong `pageSym`, wrong `targetSym`.
#guard !checkArm64Atom gotAtom testCcTable { gotHints with gotRefs := [] } gotL1Fn

#guard !checkArm64Atom gotAtom testCcTable
  { gotHints with gotRefs := [{ pageSym := 0, targetSym := 1, target := .sym "otherGlobal" false }] }
  gotL1Fn

#guard !checkArm64Atom gotAtom testCcTable
  { gotHints with gotRefs := [{ pageSym := 9, targetSym := 1, target := .sym "kGlobal" false }] }
  gotL1Fn

#guard !checkArm64Atom gotAtom testCcTable
  { gotHints with gotRefs := [{ pageSym := 0, targetSym := 9, target := .sym "kGlobal" false }] }
  gotL1Fn

-- Negative synthesis checks: missing `gotRefs`, wrong target, and adjacent (non-standalone) GOT pair.
#guard !(synthArm64AtomL2 gotAtom testCcTable { gotSynthCfg with gotRefs := [] }).isOk

#guard !(synthArm64AtomL2 gotAtom testCcTable
  { gotSynthCfg with
    gotRefs := [{ pageSym := 0, targetSym := 1, target := .sym "otherGlobal" false }] }).isOk

private def gotAdjacentPairAtom : CodeAtom :=
  { id := ⟨"widget_got_adj", 0⟩
    debugName := "widget_got_adj"
    align := 4
    bytes := wordsToBytesLE
      [ 0x90000000#32, -- offset 0: adrp x0, :got:kGlobal
        0xf9400000#32, -- offset 4: ldr x0, [x0, :got_lo12:kGlobal] (adjacent relaxable pair)
        0xd65f03c0#32  -- offset 8: ret
      ]
    relocs :=
      [ { offset := 0
          kind := .adrGotPage
          target := .sym "kGlobal" false
          addend := 0 },
        { offset := 4
          kind := .ld64GotLo12Nc
          target := .sym "kGlobal" false
          addend := 0 } ] }

#guard !(synthArm64AtomL2 gotAdjacentPairAtom testCcTable gotSynthCfg).isOk

/-- End-to-end `arm64AtomBridge_abiLowerSoundTermTpidr` lowering with explicit `hGotRefs`. -/
theorem gotAtom_abiLowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded gotAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded gotAtom pl)
    (hPage : envCtx.symAddr 0 = Arm64.Obj.pageOf (pl.gotSlot (.sym "kGlobal" false)))
    (hTarget : envCtx.symAddr 1 = pl.targetBase (.sym "kGlobal" false))
    (hFrozen : ctx ⊢ GotSlotFrozen pl (.sym "kGlobal" false)) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr gotAtom.id) ctx envCtx
      cc1In1Out 0 .sysv gotL1Fn := by
  have hCc : testCcTable.lookup gotL1Fn.cc = some cc1In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc1In1Out.preservedLocs := fun _ hl => hl
  refine arm64AtomBridge_abiLowerSoundTermTpidr onExit gotAtom pl ctx testCcTable cc1In1Out
    gotHints gotL1Fn envCtx hCc hPres hCode hVen gotAtom_check_ok ?_
    (hGotRefs := ?_)
  · intro _ _ _ _ hMem
    cases hMem
  · intro desc hMem
    simp only [gotHints, List.mem_singleton] at hMem
    subst hMem
    exact ⟨hPage, hTarget, hFrozen⟩

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.0.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.callAtom_check_lifted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms callAtom_check_lifted

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.0.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.callAtom_abiLowerSound_lifted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms callAtom_abiLowerSound_lifted

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.0.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.adrpAtom_abiLowerSound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms adrpAtom_abiLowerSound

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.0.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.undefAtom_abiLowerSound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms undefAtom_abiLowerSound

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.0.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.gotAtom_abiLowerSound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms gotAtom_abiLowerSound

/-! ## 4. `NoTpidr` Lowering with Arbitrary Unconstrained `P : SepProp` -/

/-- Minimal leaf `CodeAtom`: `add x0, x0, #1; ret` (no `MRS TPIDR_EL0`, no `SVC #0`). -/
private def incAtom : CodeAtom :=
  { id := ⟨"widget_inc", 0⟩
    debugName := "widget_inc"
    align := 4
    bytes := wordsToBytesLE
      [ 0x91000400#32, -- add x0, x0, #1
        0xd65f03c0#32  -- ret
      ]
    relocs := [] }

private def incHints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 2
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc1In1Out.argLocs
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc1In1Out
          retState := .inReg
          freeSlots := []
          dead := false } ]
    dataRefs := [] }

private def incFn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64]
          ops := [.pure (.const .w64 1#64) [], .pure (.bin .add .w64) [1, 0]]
          term := .ret [0] } ] }

theorem incAtom_checkNoTpidr_ok :
    checkArm64AtomNoTpidr incAtom testCcTable incHints incFn = true := by
  decide +kernel

/-- Negative `checkAtomNoTpidr`: an atom containing `MRS x0, TPIDR_EL0` is rejected. -/
private def mrsTpidrAtom : CodeAtom :=
  { id := ⟨"widget_mrs_tpidr", 0⟩
    debugName := "widget_mrs_tpidr"
    align := 4
    bytes := wordsToBytesLE [0xd53bd040#32, 0xd65f03c0#32] -- mrs x0, tpidr_el0; ret
    relocs := [] }

theorem mrsTpidrAtom_noTpidr_fails :
    checkAtomNoTpidr mrsTpidrAtom incHints = false := by
  decide +kernel

/-- Negative `checkAtomNoTpidr`: an atom containing `SVC #0` is rejected. -/
private def svcAtom : CodeAtom :=
  { id := ⟨"widget_svc", 0⟩
    debugName := "widget_svc"
    align := 4
    bytes := wordsToBytesLE [0xd4000001#32, 0xd65f03c0#32] -- svc #0; ret
    relocs := [] }

theorem svcAtom_noTpidr_fails :
    checkAtomNoTpidr svcAtom incHints = false := by
  decide +kernel

/-- End-to-end `abiCallOk_of_abiLowerSoundTermNoTpidr` smoke test quantifying over an
    arbitrary unconstrained `(P : SepProp)` with ZERO `SepNoTpidr P` or `tpidrOwn` obligations. -/
theorem incAtom_abiCallOk_unconstrained_sepProp
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (P : SepProp)
    (hCode : ctx ⊢ CodeAtomLoaded incAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded incAtom pl) :
    let spec : V4CallSpec SepProp :=
      { cc := 0
        pre := fun args => ⌜∃ x : BitVec 64, args = [.int .w64 x]⌝ ∗ P
        post := fun args rets =>
          ⌜∃ x : BitVec 64, args = [.int .w64 x] ∧ rets = [.int .w64 (x + 1#64)]⌝ ∗ P }
    AbiCallOk onExit (pl.atomAddr incAtom.id) ctx
      (V4CallSpec.toAbiSpec cc1In1Out 0 spec) .sysv := by
  intro spec
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False }
  have hCc : testCcTable.lookup incFn.cc = some cc1In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc1In1Out.preservedLocs := fun _ hl => hl
  have hChk : checkArm64Atom incAtom testCcTable incHints incFn = true := by decide +kernel
  have hNoTp : checkAtomNoTpidr incAtom incHints = true := by decide +kernel
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr incAtom.id) ctx envCtx
      cc1In1Out 0 .sysv incFn :=
    arm64AtomBridge_abiLowerSoundTermNoTpidr onExit incAtom pl ctx testCcTable cc1In1Out
      incHints incFn envCtx hCc hPres hCode hVen hChk hNoTp (by intro _ _ _ _ h; cases h)
  refine abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => ?_
  dsimp only [spec, allocaRes, allocaResAux, incFn]
  rw [sepConj_emp]
  refine pure_sepConj_elim_left fun ⟨x, hArgs⟩ => ?_
  subst hArgs
  dsimp only [wpFnTerm]
  refine Entails.trans ?_ (wpBlockTerm_unfold arm64V4Arch .erased envCtx { tlsBase := 0#64 } incFn ab _ _ _ 0 _)
  simp only [wpBlockStep, incFn, List.getElem?_cons_zero, wpOps, wpOp, wpTerm,
    evalCorePureOp, evalBinOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
    envGetList, argAt, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.map_cons, List.map_nil, envGet, List.getD_cons_zero, List.getD_cons_succ,
    Val.asInt_int, arm64V4Arch_emitLeak_erased]
  change P ⊢ (emp ∗ |==> (emp ∗ ⌜∃ x_1, [Val.int W.w64 x] = [Val.int W.w64 x_1] ∧
    [Val.int W.w64 (x + 1#64)] = [Val.int W.w64 (x_1 + 1#64)]⌝ ∗ P))
  rw [emp_sepConj, emp_sepConj]
  refine Entails.trans ?_ (bupd_intro _)
  exact pure_sepConj_intro_left ⟨x, rfl, rfl⟩ Entails.rfl

/-! ## 5. Indirect Call (`BLR` / `Op.callInd`) Synthesis & Bridge Soundness -/

/-- Synthetic `CodeAtom` executing `stp x29, x30, [sp, #-16]!; blr x1; ldp x29, x30, [sp], #16; ret`. -/
private def blrAtom : CodeAtom :=
  { id := ⟨"widget_blr", 0⟩
    debugName := "widget_indirect_call"
    align := 4
    bytes := wordsToBytesLE
      [ 0xa9bf7bfd#32, -- stp x29, x30, [sp, #-16]!
        0xd63f0020#32, -- blr x1
        0xa8c17bfd#32, -- ldp x29, x30, [sp], #16
        0xd65f03c0#32  -- ret
      ]
    relocs := [] }

private def blrSynthCfg : Arm64AtomSynthConfig :=
  { fnCc := 2
    frameSize := 16
    maxCalleeStack := 32
    chunks := [.saved, .saved]
    indCalls := [{ offset := 4, ccId := 0, flavor := .sysv }] }

private def blrHints : Arm64AtomHints :=
  { frameSize := 16
    maxCalleeStack := 32
    chunks := [.saved, .saved]
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 4
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc2In1Out.argLocs
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc2In1Out
          retState := .inReg
          freeSlots := [-16, -8]
          dead := false } ]
    dataRefs := []
    indCalls := [{ offset := 4, ccId := 0, flavor := .sysv }] }

private def blrL1Fn : V4Fn :=
  { cc := 2
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops := [.callInd 0 0 [1]]
          term := .ret [0] } ] }

#guard match synthArm64AtomL2 blrAtom testCcTable blrSynthCfg with
  | .ok (h, l1, l2) => h == blrHints && l1 == blrL1Fn && l2 == blrL1Fn
  | .error _ => false

-- Negative synthesis check: missing `indCalls` rejects `BLR`.
#guard !(synthArm64AtomL2 blrAtom testCcTable { blrSynthCfg with indCalls := [] }).isOk

theorem blrAtom_check_ok :
    checkArm64Atom blrAtom testCcTable blrHints blrL1Fn = true := by
  decide +kernel

theorem blrAtom_checkNoTpidr_ok :
    checkAtomNoTpidr blrAtom blrHints = true := by
  decide +kernel

theorem blrAtom_checkRaise_ok :
    checkRaise .erased blrL1Fn L2Hints.default blrL1Fn = true := by
  decide +kernel

theorem blrAtom_check_missing_indCalls_fails :
    checkArm64Atom blrAtom testCcTable { blrHints with indCalls := [] } blrL1Fn = false := by
  decide +kernel

theorem blrAtom_abiLowerSoundNoTpidr
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded blrAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded blrAtom pl)
    (hInd : ∀ (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      envCtx.callsInd targetPc 0 spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ 32 ∧
        callConvToCallSig? cc1In1Out indStack .sysv = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr blrAtom.id) ctx envCtx
      cc2In1Out 48 .sysv blrL1Fn := by
  have hCc : testCcTable.lookup blrL1Fn.cc = some cc2In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc2In1Out.preservedLocs := fun _ hl => hl
  refine arm64AtomBridge_abiLowerSoundTermNoTpidr onExit blrAtom pl ctx testCcTable cc2In1Out
    blrHints blrL1Fn envCtx hCc hPres hCode hVen blrAtom_check_ok blrAtom_checkNoTpidr_ok
    (by intro _ _ _ _ h; cases h) (by intro _ h; cases h) ?_
  intro desc calleeCc targetPc spec hMem hCalleeCc hCall
  simp only [blrHints, List.mem_singleton] at hMem
  subst hMem
  have hCcEq : calleeCc = cc1In1Out := by
    have hLk : testCcTable.lookup 0 = some cc1In1Out := rfl
    rw [hLk] at hCalleeCc; exact Option.some.inj hCalleeCc.symm
  subst hCcEq
  obtain ⟨indStack, sig, hLe, hSig, hSpec⟩ := hInd targetPc spec hCall
  exact ⟨indStack, sig, hLe, hSig, hSpec⟩

/-! ## 6. Indirect Tail Call (`BR` / `Term.tailCallInd`) Synthesis & Bridge Soundness -/

/-- Synthetic `CodeAtom` executing `br x1` (indirect tail call). -/
private def brTailAtom : CodeAtom :=
  { id := ⟨"widget_br_tail", 0⟩
    debugName := "widget_indirect_tail_call"
    align := 4
    bytes := wordsToBytesLE [0xd61f0020#32] -- br x1
    relocs := [] }

private def brTailSynthCfg : Arm64AtomSynthConfig :=
  { fnCc := 2
    frameSize := 0
    maxCalleeStack := 32
    chunks := []
    indCalls := [{ offset := 0, ccId := 0, flavor := .sysv, isTail := true }] }

private def brTailHints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 32
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 1
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc2In1Out.argLocs
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc2In1Out
          retState := .inReg
          freeSlots := []
          dead := false } ]
    dataRefs := []
    indCalls := [{ offset := 0, ccId := 0, flavor := .sysv, isTail := true }] }

private def brTailL1Fn : V4Fn :=
  { cc := 2
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops := []
          term := .tailCallInd 0 0 [1] } ] }

#guard match synthArm64AtomL2 brTailAtom testCcTable brTailSynthCfg with
  | .ok (h, l1, l2) => h == brTailHints && l1 == brTailL1Fn && l2 == brTailL1Fn
  | .error _ => false

#guard !(synthArm64AtomL2 brTailAtom testCcTable { brTailSynthCfg with indCalls := [] }).isOk

theorem brTailAtom_check_ok :
    checkArm64Atom brTailAtom testCcTable brTailHints brTailL1Fn = true := by
  decide +kernel

theorem brTailAtom_checkNoTpidr_ok :
    checkAtomNoTpidr brTailAtom brTailHints = true := by
  decide +kernel

theorem brTailAtom_checkRaise_ok :
    checkRaise .erased brTailL1Fn L2Hints.default brTailL1Fn = true := by
  decide +kernel

theorem brTailAtom_check_missing_indCalls_fails :
    checkArm64Atom brTailAtom testCcTable { brTailHints with indCalls := [] } brTailL1Fn = false := by
  decide +kernel

theorem brTailAtom_check_wrong_isTail_fails :
    checkArm64Atom brTailAtom testCcTable
      { brTailHints with indCalls := [{ offset := 0, ccId := 0, flavor := .sysv, isTail := false }] }
      brTailL1Fn = false := by
  decide +kernel

theorem blrAtom_check_wrong_isTail_fails :
    checkArm64Atom blrAtom testCcTable
      { blrHints with indCalls := [{ offset := 4, ccId := 0, flavor := .sysv, isTail := true }] }
      blrL1Fn = false := by
  decide +kernel

theorem brTailAtom_abiLowerSoundNoTpidr
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded brTailAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded brTailAtom pl)
    (hInd : ∀ (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      envCtx.callsInd targetPc 0 spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ 32 ∧
        callConvToCallSig? cc1In1Out indStack .sysv = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr brTailAtom.id) ctx envCtx
      cc2In1Out 32 .sysv brTailL1Fn := by
  have hCc : testCcTable.lookup brTailL1Fn.cc = some cc2In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc2In1Out.preservedLocs := fun _ hl => hl
  refine arm64AtomBridge_abiLowerSoundTermNoTpidr onExit brTailAtom pl ctx testCcTable cc2In1Out
    brTailHints brTailL1Fn envCtx hCc hPres hCode hVen brTailAtom_check_ok brTailAtom_checkNoTpidr_ok
    (by intro _ _ _ _ h; cases h) (by intro _ h; cases h) ?_
  intro desc calleeCc targetPc spec hMem hCalleeCc hCall
  simp only [brTailHints, List.mem_singleton] at hMem
  subst hMem
  have hCcEq : calleeCc = cc1In1Out := by
    have hLk : testCcTable.lookup 0 = some cc1In1Out := rfl
    rw [hLk] at hCalleeCc; exact Option.some.inj hCalleeCc.symm
  subst hCcEq
  obtain ⟨indStack, sig, hLe, hSig, hSpec⟩ := hInd targetPc spec hCall
  exact ⟨indStack, sig, hLe, hSig, hSpec⟩

/-! ## 7. Trap (`BRK #1` → `Term.unreachable`) Synthesis & Checking -/

/-- Synthetic `CodeAtom` branching to a cold `brk #1` trap on `x0 == 0`. -/
private def brkAtom : CodeAtom :=
  { id := ⟨"widget_brk", 0⟩
    debugName := "widget_nonnull_trap"
    align := 4
    bytes := wordsToBytesLE
      [ 0xb4000040#32, -- cbz x0, +8 (offset 8)
        0xd65f03c0#32, -- ret
        0xd4200020#32  -- brk #1
      ]
    relocs := [] }

private def brkSynthCfg : Arm64AtomSynthConfig :=
  { fnCc := 0
    frameSize := 0
    maxCalleeStack := 0
    chunks := [] }

#guard match synthArm64AtomL2 brkAtom testCcTable brkSynthCfg with
  | .ok (h, l1, l2) =>
      checkArm64AtomNoTpidr brkAtom testCcTable h l1 &&
      checkRaise .erased l1 L2Hints.default l2 &&
      (match l1.blocks[2]? with
       | some b => match b.term with | .unreachable => true | _ => false
       | none => false)
  | .error _ => false

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.0.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.incAtom_abiCallOk_unconstrained_sepProp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms incAtom_abiCallOk_unconstrained_sepProp

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.0.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.blrAtom_abiLowerSoundNoTpidr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms blrAtom_abiLowerSoundNoTpidr

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.0.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.brTailAtom_abiLowerSoundNoTpidr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms brTailAtom_abiLowerSoundNoTpidr

/-! ## 8. `LDAR`, `FMOV d,d`, `d8..d9` `.D64` Spill / `preserveLow64`, & Sharded Cert 1+2 -/

/-- Minimal synthetic `CodeAtom` executing `ldar x0, [x0]; ret`. -/
private def ldarAtom : CodeAtom :=
  { id := ⟨"widget_ldar", 0⟩
    debugName := "widget_ldar"
    align := 4
    bytes := wordsToBytesLE
      [ 0xc8dffc00#32, -- ldar x0, [x0]
        0xd65f03c0#32  -- ret
      ]
    relocs := [] }

private def ldarSynthCfg : Arm64AtomSynthConfig :=
  { fnCc := 0, frameSize := 0, maxCalleeStack := 0, chunks := [] }

private def ldarSynthRes := synthArm64AtomL2 ldarAtom testCcTable ldarSynthCfg

#guard ldarSynthRes.isOk

private def ldarHints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 2
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc1In1Out.argLocs
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc1In1Out
          retState := .inReg
          freeSlots := []
          dead := false } ] }

private def ldarFn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64]
          ops :=
            [ .pure (.const .w64 7#64) [],
              .pure (.bin .and .w64) [1, 0],
              .pure (.const .w64 0#64) [],
              .pure (.cmp .eq .w64) [1, 0],
              .assert 0,
              .loadAtm .w64 .acquire 4 ]
          term := .ret [0] } ] }

#guard match ldarSynthRes with
  | .ok (h, l1, l2) => h == ldarHints && l1 == ldarFn && l2 == ldarFn
  | .error _ => false

private theorem ldarAtom_check_ok :
    checkArm64Atom ldarAtom testCcTable ldarHints ldarFn = true ∧
    checkRaise .erased ldarFn L2Hints.default ldarFn = true := by
  decide +kernel

/-- Synthetic `CodeAtom` exercising `d8, d9` `.stpSimd`/`.ldpSimd .D64` spill/reload,
    non-zero `MOVI v0.8b, #0x80`, `FMOV d8, d0` (`0x117`), `preserveLow64` (`0x118`,
    `preserveDRegs := [8]`) across a direct `.call26`, and `blockUndefLocs` on an untracked GPR. -/
private def simdPreserveAtom : CodeAtom :=
  { id := ⟨"widget_simd_preserve", 0⟩
    debugName := "widget_simd_preserve"
    align := 4
    bytes := wordsToBytesLE
      [ 0xa9be7bfd#32, -- stp x29, x30, [sp, #-32]!
        0x6d0127e8#32, -- stp d8, d9, [sp, #16]
        0x8b090000#32, -- add x0, x0, x9 (uses blockUndefLocs x9)
        0x0f04e400#32, -- movi v0.8b, #0x80
        0x1e604008#32, -- fmov d8, d0
        0x94000000#32, -- bl widget_callee (.call26 at offset 20)
        0x9e660100#32, -- fmov x0, d8
        0x6d4127e8#32, -- ldp d8, d9, [sp, #16]
        0xa8c27bfd#32, -- ldp x29, x30, [sp], #32
        0xd65f03c0#32  -- ret
      ]
    relocs :=
      [ { offset := 20
          kind := .call26
          target := .sym "widget_callee" false
          addend := 0 } ] }

private def simdPreserveSynthCfg : Arm64AtomSynthConfig :=
  { fnCc := 0
    frameSize := 32
    maxCalleeStack := 0
    chunks := [.saved, .saved, .saved, .saved]
    callees :=
      [ { sym := 0
          target := .sym "widget_callee" false
          addend := 0
          ccId := 0
          stackNeed := 0
          flavor := .sysv
          preserveDRegs := [8] } ]
    blockUndefLocs := [(0, [.x 9])] }

private def simdPreserveHints : Arm64AtomHints :=
  { frameSize := 32
    maxCalleeStack := 0
    chunks := [.saved, .saved, .saved, .saved]
    spills := []
    callees :=
      [ { sym := 0
          target := .sym "widget_callee" false
          addend := 0
          ccId := 0
          stackNeed := 0
          flavor := .sysv
          preserveDRegs := [8] } ]
    blocks :=
      [ { off := 0
          insnsLen := 10
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc1In1Out.argLocs
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc1In1Out
          retState := .inReg
          freeSlots := [-32, -24, -16, -8]
          dead := false
          undefLocs := [.x 9] } ] }

private def simdPreserveFn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64]
          ops :=
            [ .undef (.int .w64),
              .pure (.bin .add .w64) [1, 0],
              .pure (.const128 0x00000000000000008080808080808080#128) [],
              .isaRaw 0x117 [0],
              .call 0 0 [2],
              .isaRaw 0x118 [1],
              .isaRaw 0x111 [0] ]
          term := .ret [0] } ] }

private def simdPreserveSynthRes :=
  synthArm64AtomL2 simdPreserveAtom testCcTable simdPreserveSynthCfg

#guard match simdPreserveSynthRes with
  | .ok (h, l1, l2) => h == simdPreserveHints && l1 == simdPreserveFn && l2 == simdPreserveFn
  | .error _ => false

-- Negative check: omitting `blockUndefLocs` rejects reading untracked `x9`.
#guard !(synthArm64AtomL2 simdPreserveAtom testCcTable
  { simdPreserveSynthCfg with blockUndefLocs := [] }).isOk

-- Negative check: omitting `preserveDRegs` rejects reading `d8` after `.call26`.
#guard !(synthArm64AtomL2 simdPreserveAtom testCcTable
  { simdPreserveSynthCfg with
    callees :=
      [ { sym := 0
          target := .sym "widget_callee" false
          addend := 0
          ccId := 0
          stackNeed := 0
          flavor := .sysv
          preserveDRegs := [] } ] }).isOk

/-- Sharded Cert 1 + Cert 2 verification via `checkArm64Atom_of_header_and_blocks` and
    `checkRaise_of_block_eq`. -/
private theorem simdPreserveAtom_check_sharded_ok :
    checkArm64Atom simdPreserveAtom testCcTable simdPreserveHints simdPreserveFn = true ∧
    checkRaise .erased simdPreserveFn L2Hints.default simdPreserveFn = true := by
  refine ⟨?_, ?_⟩
  · exact checkArm64Atom_of_header_and_blocks simdPreserveAtom testCcTable cc1In1Out
      simdPreserveHints simdPreserveFn rfl (by decide +kernel) (by decide +kernel)
  · exact checkRaise_of_block_eq .erased simdPreserveFn L2Hints.default simdPreserveFn
      (Or.inl rfl) rfl (by decide +kernel)

/-- Negative Cert 1 check: removing `undefLocs` makes `checkArm64Atom` return `false`. -/
private theorem simdPreserveAtom_check_missing_undef_fails :
    checkArm64Atom simdPreserveAtom testCcTable
      { simdPreserveHints with
        blocks := simdPreserveHints.blocks.map fun b => { b with undefLocs := [] } }
      simdPreserveFn = false := by
  decide +kernel

/-- Negative Cert 1 check: removing `preserveDRegs` makes `checkArm64Atom` reject the `0x118` op. -/
private theorem simdPreserveAtom_check_missing_preserveDRegs_fails :
    checkArm64Atom simdPreserveAtom testCcTable
      { simdPreserveHints with
        callees := simdPreserveHints.callees.map fun c => { c with preserveDRegs := [] } }
      simdPreserveFn = false := by
  decide +kernel

/-! ## `MOVI Vd.16B, #imm8` (`rep16Byte`) Synthesis & Bridge Soundness -/

private def movi16BAtom : CodeAtom :=
  { id := ⟨"widget_movi16b", 0⟩
    debugName := "widget_movi16b"
    align := 4
    bytes := wordsToBytesLE
      [ 0x4f02e740#32, -- movi v0.16b, #0x5a
        0xd65f03c0#32  -- ret
      ]
    relocs := [] }

private def movi16BSynthCfg : Arm64AtomSynthConfig :=
  { fnCc := 4
    frameSize := 0
    maxCalleeStack := 0
    chunks := [] }

private def movi16BHints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 2
          entryLocs := []
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc0In1VOut
          retState := .inReg
          freeSlots := []
          dead := false } ] }

private def movi16BFn : V4Fn :=
  { cc := 4
    entry := 0
    allocas := []
    blocks :=
      [ { params := []
          ops := [.pure (.const128 (rep16Byte 0x5a#8)) []]
          term := .ret [0] } ] }

#guard match synthArm64Atom movi16BAtom testCcTable movi16BSynthCfg with
  | .ok (h, fn) => h == movi16BHints && fn == movi16BFn
  | .error _ => false

theorem movi16BAtom_check_ok :
    checkArm64Atom movi16BAtom testCcTable movi16BHints movi16BFn = true := by
  decide +kernel

theorem movi16BAtom_abiLowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded movi16BAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded movi16BAtom pl) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr movi16BAtom.id) ctx envCtx
      cc0In1VOut 0 .sysv movi16BFn := by
  have hCc : testCcTable.lookup movi16BFn.cc = some cc0In1VOut := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc0In1VOut.preservedLocs := fun _ hl => hl
  exact arm64AtomBridge_abiLowerSoundTermTpidr onExit movi16BAtom pl ctx testCcTable cc0In1VOut
    movi16BHints movi16BFn envCtx hCc hPres hCode hVen movi16BAtom_check_ok
    (fun _ _ _ _ h => nomatch h)

/-! ## `STP Wt1, Wt2, [SP, #imm]` SP-Alloca Synthesis & Bridge Soundness (Compact & Interleaved) -/

private def stpW32Atom : CodeAtom :=
  { id := ⟨"widget_stpw32", 0⟩
    debugName := "widget_stpw32"
    align := 4
    bytes := wordsToBytesLE
      [ 0xd10043ff#32, -- sub sp, sp, #16
        0x290007e0#32, -- stp w0, w1, [sp]
        0xf94003e0#32, -- ldr x0, [sp]
        0x910043ff#32, -- add sp, sp, #16
        0xd65f03c0#32  -- ret
      ]
    relocs := [] }

private def stpW32SynthCfg : Arm64AtomSynthConfig :=
  { fnCc := 2
    frameSize := 16
    maxCalleeStack := 0
    chunks := [.localAlloca 0 16] }

private def stpW32Hints : Arm64AtomHints :=
  { frameSize := 16
    maxCalleeStack := 0
    chunks := [.localAlloca 0 16]
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 5
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc2In1Out.argLocs
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc2In1Out
          retState := .inReg
          freeSlots := []
          dead := false } ] }

private def stpW32Fn : V4Fn :=
  { cc := 2
    entry := 0
    allocas := [{ size := 16, align := 8 }]
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops :=
            [ .pure (.allocaAddr 0 0) [],
              .pure (.trunc .w64 .w32) [2],
              .pure (.trunc .w64 .w32) [2],
              .store .w32 2 1,
              .pure (.const .w64 4#64) [],
              .pure (.bin .add .w64) [3, 0],
              .store .w32 0 2,
              .pure (.allocaAddr 0 0) [],
              .load .w64 0 ]
          term := .ret [0] } ] }

private def stpW32InterleavedFn : V4Fn :=
  { cc := 2
    entry := 0
    allocas := [{ size := 16, align := 8 }]
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops :=
            [ .pure (.allocaAddr 0 0) [],
              .pure (.trunc .w64 .w32) [2],
              .store .w32 1 0,
              .pure (.const .w64 4#64) [],
              .pure (.bin .add .w64) [2, 0],
              .pure (.trunc .w64 .w32) [4],
              .store .w32 1 0,
              .pure (.allocaAddr 0 0) [],
              .load .w64 0 ]
          term := .ret [0] } ] }

#guard match synthArm64Atom stpW32Atom testCcTable stpW32SynthCfg with
  | .ok (h, fn) => h == stpW32Hints && fn == stpW32Fn
  | .error _ => false

theorem stpW32Atom_check_ok :
    checkArm64Atom stpW32Atom testCcTable stpW32Hints stpW32Fn = true := by
  decide +kernel

theorem stpW32Atom_interleaved_check_ok :
    checkArm64Atom stpW32Atom testCcTable stpW32Hints stpW32InterleavedFn = true := by
  decide +kernel

theorem stpW32Atom_abiLowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded stpW32Atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded stpW32Atom pl) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr stpW32Atom.id) ctx envCtx
      cc2In1Out 16 .sysv stpW32Fn := by
  have hCc : testCcTable.lookup stpW32Fn.cc = some cc2In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc2In1Out.preservedLocs := fun _ hl => hl
  exact arm64AtomBridge_abiLowerSoundTermTpidr onExit stpW32Atom pl ctx testCcTable cc2In1Out
    stpW32Hints stpW32Fn envCtx hCc hPres hCode hVen stpW32Atom_check_ok
    (fun _ _ _ _ h => nomatch h)

theorem stpW32Atom_interleaved_abiLowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded stpW32Atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded stpW32Atom pl) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr stpW32Atom.id) ctx envCtx
      cc2In1Out 16 .sysv stpW32InterleavedFn := by
  have hCc : testCcTable.lookup stpW32InterleavedFn.cc = some cc2In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc2In1Out.preservedLocs := fun _ hl => hl
  exact arm64AtomBridge_abiLowerSoundTermTpidr onExit stpW32Atom pl ctx testCcTable cc2In1Out
    stpW32Hints stpW32InterleavedFn envCtx hCc hPres hCode hVen stpW32Atom_interleaved_check_ok
    (fun _ _ _ _ h => nomatch h)

/-! ## Pre-Index `STR X21, [SP, #-0x20]!` + Post-Index `LDR X21, [SP], #0x20` -/

private def prePostStrAtom : CodeAtom :=
  { id := ⟨"widget_prepost_str", 0⟩
    debugName := "widget_prepost_str"
    align := 4
    bytes := wordsToBytesLE
      [ 0xf81e0ff5#32, -- str x21, [sp, #-0x20]!
        0xaa0003f5#32, -- mov x21, x0
        0xaa1503e0#32, -- mov x0, x21
        0xf84207f5#32, -- ldr x21, [sp], #0x20
        0xd65f03c0#32  -- ret
      ]
    relocs := [] }

private def prePostStrSynthCfg : Arm64AtomSynthConfig :=
  { fnCc := 0
    frameSize := 32
    maxCalleeStack := 0
    chunks := [.saved, .pad 24] }

private def prePostStrHints : Arm64AtomHints :=
  { frameSize := 32
    maxCalleeStack := 0
    chunks := [.saved, .pad 24]
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 5
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc1In1Out.argLocs
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc1In1Out
          retState := .inReg
          freeSlots := [-32]
          dead := false } ] }

private def prePostStrFn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64]
          ops :=
            [ .pure (.const .w64 0#64) [],
              .pure (.bin .or .w64) [0, 1],
              .pure (.const .w64 0#64) [],
              .pure (.bin .or .w64) [0, 1] ]
          term := .ret [0] } ] }

#guard match synthArm64Atom prePostStrAtom testCcTable prePostStrSynthCfg with
  | .ok (h, fn) => h == prePostStrHints && fn == prePostStrFn
  | .error _ => false

theorem prePostStrAtom_check_ok :
    checkArm64Atom prePostStrAtom testCcTable prePostStrHints prePostStrFn = true := by
  decide +kernel

theorem prePostStrAtom_abiLowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded prePostStrAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded prePostStrAtom pl) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr prePostStrAtom.id) ctx envCtx
      cc1In1Out 32 .sysv prePostStrFn := by
  have hCc : testCcTable.lookup prePostStrFn.cc = some cc1In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc1In1Out.preservedLocs := fun _ hl => hl
  exact arm64AtomBridge_abiLowerSoundTermTpidr onExit prePostStrAtom pl ctx testCcTable cc1In1Out
    prePostStrHints prePostStrFn envCtx hCc hPres hCode hVen prePostStrAtom_check_ok
    (fun _ _ _ _ h => nomatch h)

/-! ## Sharded Cert 1 (`checkArm64AtomHeaderFor` + `checkArm64AtomBlocksAux_append_true`) & Symbolic `BLR` -/

private def blrShardedAtom : CodeAtom :=
  { id := ⟨"widget_blr_sharded", 0⟩
    debugName := "widget_blr_sharded"
    align := 4
    bytes := wordsToBytesLE
      [ 0xa9bf7bfd#32, -- stp x29, x30, [sp, #-16]!
        0xaa0103e8#32, -- mov x8, x1
        0xd63f0100#32, -- blr x8 (offset 8)
        0xa8c17bfd#32, -- ldp x29, x30, [sp], #16
        0xd65f03c0#32  -- ret
      ]
    relocs := [] }

private def blrShardedSynthCfg : Arm64AtomSynthConfig :=
  { fnCc := 2
    frameSize := 16
    maxCalleeStack := 0
    chunks := [.saved, .saved]
    indCalls := [{ offset := 8, ccId := 0, flavor := .sysv }] }

private def blrShardedHints : Arm64AtomHints :=
  { frameSize := 16
    maxCalleeStack := 0
    chunks := [.saved, .saved]
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 5
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc2In1Out.argLocs
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc2In1Out
          retState := .inReg
          freeSlots := [-16, -8]
          dead := false } ]
    indCalls := [{ offset := 8, ccId := 0, flavor := .sysv }] }

private def blrShardedFn : V4Fn :=
  { cc := 2
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops :=
            [ .pure (.const .w64 0#64) [],
              .pure (.bin .or .w64) [0, 1],
              .callInd 0 0 [3] ]
          term := .ret [0] } ] }

#guard match synthArm64Atom blrShardedAtom testCcTable blrShardedSynthCfg with
  | .ok (h, fn) => h == blrShardedHints && fn == blrShardedFn
  | .error _ => false

theorem blrShardedAtom_check_sharded :
    checkArm64Atom blrShardedAtom testCcTable blrShardedHints blrShardedFn = true := by
  have hHdr : checkArm64AtomHeaderFor blrShardedAtom cc2In1Out blrShardedHints blrShardedFn = true := by
    decide +kernel
  have hBlk0 : checkArm64AtomBlocksAux blrShardedAtom testCcTable cc2In1Out blrShardedHints
      (mcfgOfBase 0#64 blrShardedFn.entry blrShardedHints.blocks)
      (frameChunksInitSlots (-(blrShardedHints.frameSize : Int)) blrShardedHints.chunks)
      (blrShardedHints.blocks.take 1) (blrShardedFn.blocks.take 1) = true := by decide +kernel
  have hBlk1 : checkArm64AtomBlocksAux blrShardedAtom testCcTable cc2In1Out blrShardedHints
      (mcfgOfBase 0#64 blrShardedFn.entry blrShardedHints.blocks)
      (frameChunksInitSlots (-(blrShardedHints.frameSize : Int)) blrShardedHints.chunks)
      (blrShardedHints.blocks.drop 1) (blrShardedFn.blocks.drop 1) = true := by decide +kernel
  have hBlks : checkArm64AtomBlocksAux blrShardedAtom testCcTable cc2In1Out blrShardedHints
      (mcfgOfBase 0#64 blrShardedFn.entry blrShardedHints.blocks)
      (frameChunksInitSlots (-(blrShardedHints.frameSize : Int)) blrShardedHints.chunks)
      blrShardedHints.blocks blrShardedFn.blocks = true := by
    rw [← List.take_append_drop 1 blrShardedHints.blocks,
        ← List.take_append_drop 1 blrShardedFn.blocks]
    exact checkArm64AtomBlocksAux_append_true blrShardedAtom testCcTable cc2In1Out blrShardedHints _ _ hBlk0 hBlk1
  exact checkArm64Atom_of_headerFor_and_blocksAux blrShardedAtom testCcTable cc2In1Out
    blrShardedHints blrShardedFn rfl hHdr hBlks

theorem blrShardedAtom_abiLowerSound_symbolic
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (n : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded blrShardedAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded blrShardedAtom pl)
    (hInd : ∀ (sig : CallSig) (target : BitVec 64) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc1In1Out (64 + n) .sysv = some sig →
      envCtx.callsInd target 0 spec →
      (ctx ⊢ FnSpecAt onExit target (V4CallSpec.toCallSpec sig spec))) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr blrShardedAtom.id) ctx envCtx
      cc2In1Out (16 + (64 + n)) .sysv
      (FrameChunksAbLayout 16 [.saved, .saved]) blrShardedFn := by
  have hCc : testCcTable.lookup blrShardedFn.cc = some cc2In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc2In1Out.preservedLocs := fun _ hl => hl
  refine arm64AtomBridge_abiLowerSoundTermTpidrWith onExit blrShardedAtom pl ctx testCcTable cc2In1Out
    blrShardedHints blrShardedFn envCtx (64 + n) (fun d => d.stackNeed) hCc hPres hCode hVen
    blrShardedAtom_check_sharded (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
    (hIndCalls := ?_)
  intro desc calleeCc target spec hMem hCalleeCc hCallInd
  simp only [blrShardedHints, List.mem_singleton] at hMem
  subst hMem
  have hCcEq : calleeCc = cc1In1Out := by
    have hLk : testCcTable.lookup 0 = some cc1In1Out := rfl
    rw [hLk] at hCalleeCc
    exact Option.some.inj hCalleeCc.symm
  subst hCcEq
  refine ⟨64 + n, CallSig.c 1 1 (64 + n) .sysv, Nat.le_refl _, rfl, ?_⟩
  exact hInd (CallSig.c 1 1 (64 + n) .sysv) target spec rfl hCallInd

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.0.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.movi16BAtom_abiLowerSound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms movi16BAtom_abiLowerSound

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.0.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.stpW32Atom_abiLowerSound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms stpW32Atom_abiLowerSound

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.0.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.stpW32Atom_interleaved_abiLowerSound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms stpW32Atom_interleaved_abiLowerSound

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.0.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.prePostStrAtom_abiLowerSound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms prePostStrAtom_abiLowerSound

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.0.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.blrShardedAtom_abiLowerSound_symbolic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms blrShardedAtom_abiLowerSound_symbolic

/-! ## 9. Standalone `.adrpHi21` / `.addLo12` / `.ldst32Lo12` / `.ldst64Lo12` & 2nd-Word Relaxable `ADD` -/

/-- Synthetic `CodeAtom` exercising standalone `.adrpHi21`, `.ldst64Lo12` (`LDR` & `STR`),
    `.ldst32Lo12` (`LDR` & `STR`), and `.addLo12` (`rd ≠ rn`) with a hoisted page base in `x1`. -/
private def standaloneRelocAtom : CodeAtom :=
  { id := ⟨"widget_standalone_reloc", 0⟩
    debugName := "widget_standalone_reloc"
    align := 4
    bytes := wordsToBytesLE
      [ 0x90000001#32, -- adrp x1, kBuf
        0xf9400022#32, -- ldr  x2, [x1, #:lo12:kBuf]
        0xf9000022#32, -- str  x2, [x1, #:lo12:kBuf]
        0xb9400023#32, -- ldr  w3, [x1, #:lo12:kBuf]
        0xb9000023#32, -- str  w3, [x1, #:lo12:kBuf]
        0x91000020#32, -- add  x0, x1, #:lo12:kBuf  (rd = x0 ≠ rn = x1)
        0xd65f03c0#32  -- ret
      ]
    relocs :=
      [ { offset := 0,  kind := .adrpHi21,   target := .sym "kBuf" false, addend := 0 },
        { offset := 4,  kind := .ldst64Lo12, target := .sym "kBuf" false, addend := 0 },
        { offset := 8,  kind := .ldst64Lo12, target := .sym "kBuf" false, addend := 0 },
        { offset := 12, kind := .ldst32Lo12, target := .sym "kBuf" false, addend := 0 },
        { offset := 16, kind := .ldst32Lo12, target := .sym "kBuf" false, addend := 0 },
        { offset := 20, kind := .addLo12,    target := .sym "kBuf" false, addend := 0 } ] }

private def standaloneRelocSynthCfg : Arm64AtomSynthConfig :=
  { fnCc := 1
    frameSize := 0
    maxCalleeStack := 0
    chunks := []
    dataRefs := [{ sym := 0, target := .sym "kBuf" false, addend := 0 }] }

private def standaloneRelocHints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 7
          entryLocs := []
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc0In1Out
          retState := .inReg
          freeSlots := []
          dead := false } ]
    dataRefs := [{ sym := 0, target := .sym "kBuf" false, addend := 0 }] }

private def standaloneRelocL1Fn : V4Fn :=
  { cc := 1
    entry := 0
    allocas := []
    blocks :=
      [ { params := []
          ops :=
            [ .pure (.symAddr 0 0) [],
              .pure (.const .w64 (~~~0xfff#64)) [],
              .pure (.bin .and .w64) [1, 0],
              .pure (.symAddr 0 0) [],
              .pure (.const .w64 0xfff#64) [],
              .pure (.bin .and .w64) [1, 0],
              .pure (.bin .add .w64) [3, 0],
              .load .w64 0,
              .pure (.symAddr 0 0) [],
              .pure (.const .w64 0xfff#64) [],
              .pure (.bin .and .w64) [1, 0],
              .pure (.bin .add .w64) [8, 0],
              .store .w64 0 4,
              .pure (.symAddr 0 0) [],
              .pure (.const .w64 0xfff#64) [],
              .pure (.bin .and .w64) [1, 0],
              .pure (.bin .add .w64) [12, 0],
              .load .w32 0,
              .pure (.zext .w32 .w64) [0],
              .pure (.symAddr 0 0) [],
              .pure (.const .w64 0xfff#64) [],
              .pure (.bin .and .w64) [1, 0],
              .pure (.bin .add .w64) [18, 0],
              .pure (.trunc .w64 .w32) [4],
              .store .w32 1 0,
              .pure (.symAddr 0 0) [],
              .pure (.const .w64 0xfff#64) [],
              .pure (.bin .and .w64) [1, 0],
              .pure (.bin .add .w64) [23, 0] ]
          term := .ret [0] } ] }

private def standaloneRelocL2Fn : V4Fn := raiseFn .erased standaloneRelocL1Fn L2Hints.default

#guard match synthArm64AtomL2 standaloneRelocAtom testCcTable standaloneRelocSynthCfg with
  | .ok (h, l1, l2) => h == standaloneRelocHints && l1 == standaloneRelocL1Fn && l2 == standaloneRelocL2Fn
  | .error _ => false

theorem standaloneReloc_check_ok :
    checkArm64Atom standaloneRelocAtom testCcTable standaloneRelocHints standaloneRelocL1Fn = true := by
  decide +kernel

theorem standaloneReloc_checkRaise_ok :
    checkRaise .erased standaloneRelocL1Fn L2Hints.default standaloneRelocL2Fn = true := by
  decide +kernel

theorem standaloneReloc_abiLowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded standaloneRelocAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded standaloneRelocAtom pl)
    (hBuf : envCtx.symAddr 0 = pl.resolveTarget (.sym "kBuf" false) 0) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr standaloneRelocAtom.id) ctx envCtx
      cc0In1Out 0 .sysv standaloneRelocL1Fn := by
  have hCc : testCcTable.lookup standaloneRelocL1Fn.cc = some cc0In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc0In1Out.preservedLocs := fun _ hl => hl
  refine arm64AtomBridge_abiLowerSoundTermTpidr onExit standaloneRelocAtom pl ctx testCcTable cc0In1Out
    standaloneRelocHints standaloneRelocL1Fn envCtx hCc hPres hCode hVen standaloneReloc_check_ok ?_ ?_
  · intro _ _ _ _ hMem; cases hMem
  · intro desc hMem
    simp only [standaloneRelocHints, List.mem_singleton] at hMem
    subst hMem
    simpa using hBuf

/-- Synthetic `CodeAtom` branching directly into the second word of a relaxable `ADRP + ADD` pair. -/
private def adrpSecondWordAtom : CodeAtom :=
  { id := ⟨"widget_adrp_second", 0⟩
    debugName := "widget_adrp_second"
    align := 4
    bytes := wordsToBytesLE
      [ 0x90000001#32, -- 0x00: adrp x1, kBuf        (standalone .adrpHi21)
        0xb5000040#32, -- 0x04: cbnz x0, +8 (-> 0x0c)
        0x90000001#32, -- 0x08: adrp x1, kBuf        (relaxable pair start)
        0x91000021#32, -- 0x0c: add  x1, x1, #:lo12:kBuf (relaxable 2nd word & branch target)
        0xaa0103e0#32, -- 0x10: mov  x0, x1
        0xd65f03c0#32  -- 0x14: ret
      ]
    relocs :=
      [ { offset := 0,  kind := .adrpHi21, target := .sym "kBuf" false, addend := 0 },
        { offset := 8,  kind := .adrpHi21, target := .sym "kBuf" false, addend := 0 },
        { offset := 12, kind := .addLo12,  target := .sym "kBuf" false, addend := 0 } ] }

private def adrpSecondWordCfg : Arm64AtomSynthConfig :=
  { fnCc := 0
    frameSize := 0
    maxCalleeStack := 0
    chunks := []
    dataRefs := [{ sym := 0, target := .sym "kBuf" false, addend := 0 }] }

private def adrpSecondWordHints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 2
          entryLocs := [(.x 0, 0)]
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc1In1Out
          retState := .inReg
          freeSlots := []
          dead := false },
        { off := 8
          insnsLen := 4
          entryLocs := []
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc1In1Out
          retState := .inReg
          freeSlots := []
          dead := false },
        { off := 12
          insnsLen := 3
          entryLocs := [(.x 1, 0)]
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc1In1Out
          retState := .inReg
          freeSlots := []
          dead := false } ]
    dataRefs := [{ sym := 0, target := .sym "kBuf" false, addend := 0 }] }

private def adrpSecondWordL1Fn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64]
          ops :=
            [ .pure (.symAddr 0 0) [],
              .pure (.const .w64 (~~~0xfff#64)) [],
              .pure (.bin .and .w64) [1, 0],
              .pure (.const .w64 0#64) [],
              .pure (.cmp .ne .w64) [4, 0] ]
          term := .condBr 0 2 [2] 1 [] },
        { params := []
          ops :=
            [ .pure (.symAddr 0 0) [],
              .pure (.const .w64 0#64) [],
              .pure (.bin .or .w64) [0, 1] ]
          term := .ret [0] },
        { params := [.int .w64]
          ops :=
            [ .pure (.symAddr 0 0) [],
              .pure (.const .w64 (~~~0xfff#64)) [],
              .pure (.bin .and .w64) [1, 0],
              .pure (.cmp .eq .w64) [3, 0],
              .assert 0,
              .pure (.const .w64 0#64) [],
              .pure (.bin .or .w64) [0, 4] ]
          term := .ret [0] } ] }

private def adrpSecondWordL2Fn : V4Fn := raiseFn .erased adrpSecondWordL1Fn L2Hints.default

#guard match synthArm64AtomL2 adrpSecondWordAtom testCcTable adrpSecondWordCfg with
  | .ok (h, l1, l2) => h == adrpSecondWordHints && l1 == adrpSecondWordL1Fn && l2 == adrpSecondWordL2Fn
  | .error _ => false

theorem adrpSecondWord_check_ok :
    checkArm64Atom adrpSecondWordAtom testCcTable adrpSecondWordHints adrpSecondWordL1Fn = true := by
  decide +kernel

theorem adrpSecondWord_checkRaise_ok :
    checkRaise .erased adrpSecondWordL1Fn L2Hints.default adrpSecondWordL2Fn = true := by
  decide +kernel

/-! ## 10. Store-Exclusive `.stxr` (`.W32` and `.X64`) Synthesis & Cert Checking -/

/-- Synthetic `CodeAtom` executing both 32-bit and 64-bit store-exclusive release instructions. -/
private def stxrAtom : CodeAtom :=
  { id := ⟨"widget_stxr", 0⟩
    debugName := "widget_stxr"
    align := 4
    bytes := wordsToBytesLE
      [ 0x8803fc02#32, -- stlxr w3, w2, [x0]  (.stxr .W32 true)
        0xc804fc01#32, -- stlxr w4, x1, [x0]  (.stxr .X64 true)
        0xaa040060#32, -- orr   x0, x3, x4
        0xd65f03c0#32  -- ret
      ]
    relocs := [] }

private def stxrSynthCfg : Arm64AtomSynthConfig :=
  { fnCc := 5
    frameSize := 0
    maxCalleeStack := 0
    chunks := [] }

private def stxrHints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 4
          entryLocs := [(.x 2, 0), (.x 1, 1), (.x 0, 2)]
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc3In1Out
          retState := .inReg
          freeSlots := []
          dead := false } ]
    dataRefs := [] }

private def stxrL1Fn : V4Fn :=
  { cc := 5
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64, .int .w64, .int .w64]
          ops :=
            [ .pure (.const .w64 3#64) [],
              .pure (.bin .and .w64) [3, 0],
              .pure (.const .w64 0#64) [],
              .pure (.cmp .eq .w64) [1, 0],
              .assert 0,
              .pure (.trunc .w64 .w32) [4],
              .storeExcl .w32 .release 7 0,
              .pure (.const .w64 0#64) [],
              .pure (.const .w64 1#64) [],
              .pure (.select (.int .w64)) [2, 1, 0],
              .pure (.const .w64 7#64) [],
              .pure (.bin .and .w64) [12, 0],
              .pure (.const .w64 0#64) [],
              .pure (.cmp .eq .w64) [1, 0],
              .assert 0,
              .storeExcl .w64 .release 15 14,
              .pure (.const .w64 0#64) [],
              .pure (.const .w64 1#64) [],
              .pure (.select (.int .w64)) [2, 1, 0],
              .pure (.bin .or .w64) [8, 0] ]
          term := .ret [0] } ] }

private def stxrL2Fn : V4Fn := raiseFn .erased stxrL1Fn L2Hints.default

#guard match synthArm64AtomL2 stxrAtom testCcTable stxrSynthCfg with
  | .ok (h, l1, l2) => h == stxrHints && l1 == stxrL1Fn && l2 == stxrL2Fn
  | .error _ => false

theorem stxrAtom_check_ok :
    checkArm64Atom stxrAtom testCcTable stxrHints stxrL1Fn = true := by
  decide +kernel

theorem stxrAtom_checkRaise_ok :
    checkRaise .erased stxrL1Fn L2Hints.default stxrL2Fn = true := by
  decide +kernel

/-! ## 11. Unrelocated Self-Recursive `BL 0x0` Synthesis, Lifting & Soundness -/

/-- Synthetic `CodeAtom` performing an unrelocated PC-relative self-recursive `bl 0x0`. -/
private def selfRecAtom : CodeAtom :=
  { id := ⟨"widget_self_rec", 0⟩
    debugName := "widget_self_rec"
    align := 4
    bytes := wordsToBytesLE
      [ 0xa9bf7bfd#32, -- 0x00: stp x29, x30, [sp, #-16]!
        0xb4000060#32, -- 0x04: cbz x0, +12 (-> 0x10)
        0xd1000400#32, -- 0x08: sub x0, x0, #1
        0x97fffffd#32, -- 0x0c: bl  -12 (-> 0x00, unrelocated self-call)
        0xa8c17bfd#32, -- 0x10: ldp x29, x30, [sp], #16
        0xd65f03c0#32  -- 0x14: ret
      ]
    relocs := [] }

private def selfRecSynthCfg : Arm64AtomSynthConfig :=
  { fnCc := 0
    frameSize := 16
    maxCalleeStack := 0
    chunks := [.saved, .saved]
    callees :=
      [ { sym := 0
          target := .atom ⟨"widget_self_rec", 0⟩ 0
          addend := 0
          ccId := 0
          stackNeed := 0
          flavor := .sysv } ] }

private def selfRecSavedSpilled : PreservedMap Arm64Loc :=
  (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc1In1Out).map fun (l, s) =>
    match l with
    | .x ⟨29, _⟩ => (l, .spilled (-16) .w64)
    | _ => (l, s)

private def selfRecHints : Arm64AtomHints :=
  { frameSize := 16
    maxCalleeStack := 0
    chunks := [.saved, .saved]
    spills := []
    callees :=
      [ { sym := 0
          target := .atom ⟨"widget_self_rec", 0⟩ 0
          addend := 0
          ccId := 0
          stackNeed := 0
          flavor := .sysv } ]
    blocks :=
      [ { off := 0
          insnsLen := 2
          entryLocs := [(.x 0, 0)]
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc1In1Out
          retState := .inReg
          freeSlots := [-16, -8]
          dead := false },
        { off := 8
          insnsLen := 2
          entryLocs := [(.x 0, 0)]
          spOff := -16
          saved := selfRecSavedSpilled
          retState := .spilled (-8) .w64
          freeSlots := []
          dead := false },
        { off := 16
          insnsLen := 2
          entryLocs := [(.x 0, 0)]
          spOff := -16
          saved := selfRecSavedSpilled
          retState := .spilled (-8) .w64
          freeSlots := []
          dead := false } ]
    dataRefs := [] }

private def selfRecL1Fn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64]
          ops :=
            [ .pure (.const .w64 0#64) [],
              .pure (.cmp .eq .w64) [1, 0] ]
          term := .condBr 0 2 [2] 1 [2] },
        { params := [.int .w64]
          ops :=
            [ .pure (.const .w64 1#64) [],
              .pure (.bin .sub .w64) [1, 0],
              .call 0 0 [0] ]
          term := .br 2 [0] },
        { params := [.int .w64]
          ops := []
          term := .ret [0] } ] }

private def selfRecL2Fn : V4Fn := raiseFn .erased selfRecL1Fn L2Hints.default

#guard match synthArm64AtomL2 selfRecAtom testCcTable selfRecSynthCfg with
  | .ok (h, l1, l2) => h == selfRecHints && l1 == selfRecL1Fn && l2 == selfRecL2Fn
  | .error _ => false

theorem selfRecAtom_check_ok :
    checkArm64Atom selfRecAtom testCcTable selfRecHints selfRecL1Fn = true := by
  decide +kernel

theorem selfRecAtom_checkRaise_ok :
    checkRaise .erased selfRecL1Fn L2Hints.default selfRecL2Fn = true := by
  decide +kernel

theorem selfRecAtom_check_lifted (n : Nat) :
    checkArm64Atom selfRecAtom testCcTable
      { selfRecHints with
        maxCalleeStack := n
        callees := selfRecHints.callees.map fun d => { d with stackNeed := n } }
      selfRecL1Fn = true :=
  checkArm64Atom_mapCalleeStacks selfRecAtom testCcTable selfRecHints selfRecL1Fn
    n (fun _ => n) selfRecAtom_check_ok (fun _ _ => Nat.le_refl n)

theorem selfRecAtom_abiLowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (n : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded selfRecAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded selfRecAtom pl)
    (hSelf : ∀ (sig : CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc1In1Out n .sysv = some sig →
      envCtx.calls 0 0 spec →
      pl.isUndefWeakTarget (.atom selfRecAtom.id 0) = false ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.atom selfRecAtom.id 0) 0)
          (V4CallSpec.toCallSpec sig spec))) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr selfRecAtom.id) ctx envCtx
      cc1In1Out (16 + n) .sysv selfRecL1Fn := by
  have hCc : testCcTable.lookup selfRecL1Fn.cc = some cc1In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc1In1Out.preservedLocs := fun _ hl => hl
  refine arm64AtomBridge_abiLowerSoundTermTpidr onExit selfRecAtom pl ctx testCcTable cc1In1Out
    { selfRecHints with
      maxCalleeStack := n
      callees := selfRecHints.callees.map fun d => { d with stackNeed := n } }
    selfRecL1Fn envCtx hCc hPres hCode hVen (selfRecAtom_check_lifted n) ?_
  intro desc calleeCc sig spec hMem hCalleeCc hSig hCall
  simp only [selfRecHints, List.map_cons, List.map_nil, List.mem_singleton] at hMem
  subst hMem
  have hCcEq : calleeCc = cc1In1Out := by
    have hLk : testCcTable.lookup 0 = some cc1In1Out := rfl
    rw [hLk] at hCalleeCc
    exact Option.some.inj hCalleeCc.symm
  subst hCcEq
  exact hSelf sig spec hSig hCall

/-! ## 12. Non-Exiting `SVC #0` Synthesis, Cert Checking & Bridge Soundness -/

/-- Synthetic `CodeAtom` executing a 1-argument non-exiting Linux `SVC #0` syscall. -/
private def svcNoExitAtom : CodeAtom :=
  { id := ⟨"widget_svc", 0⟩
    debugName := "widget_svc"
    align := 4
    bytes := wordsToBytesLE
      [ 0xd2801ac8#32, -- movz x8, #214
        0xd4000001#32, -- svc  #0
        0xd65f03c0#32  -- ret
      ]
    relocs := [] }

private def svcNoExitSynthCfg : Arm64AtomSynthConfig :=
  { fnCc := 0
    frameSize := 0
    maxCalleeStack := 0
    chunks := [] }

private def svcNoExitHints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 3
          entryLocs := [(.x 0, 0)]
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc1In1Out
          retState := .inReg
          freeSlots := []
          dead := false } ]
    dataRefs := [] }

private def svcNoExitL1Fn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64]
          ops :=
            [ .pure (.const .w64 214#64) [],
              .syscall 0 [1] ]
          term := .ret [0] } ] }

private def svcNoExitL2Fn : V4Fn := raiseFn .erased svcNoExitL1Fn L2Hints.default

#guard match synthArm64AtomL2 svcNoExitAtom testCcTable svcNoExitSynthCfg with
  | .ok (h, l1, l2) => h == svcNoExitHints && l1 == svcNoExitL1Fn && l2 == svcNoExitL2Fn
  | .error _ => false

theorem svcNoExitAtom_check_ok :
    checkArm64Atom svcNoExitAtom testCcTable svcNoExitHints svcNoExitL1Fn = true := by
  decide +kernel

theorem svcNoExitAtom_checkRaise_ok :
    checkRaise .erased svcNoExitL1Fn L2Hints.default svcNoExitL2Fn = true := by
  decide +kernel

theorem svcNoExitAtom_abiLowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded svcNoExitAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded svcNoExitAtom pl) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr svcNoExitAtom.id) ctx envCtx
      cc1In1Out 0 .sysv svcNoExitL1Fn := by
  have hCc : testCcTable.lookup svcNoExitL1Fn.cc = some cc1In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc1In1Out.preservedLocs := fun _ hl => hl
  refine arm64AtomBridge_abiLowerSoundTermTpidr onExit svcNoExitAtom pl ctx testCcTable cc1In1Out
    svcNoExitHints svcNoExitL1Fn envCtx hCc hPres hCode hVen svcNoExitAtom_check_ok ?_
  intro _ _ _ _ hMem; cases hMem

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.0.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.standaloneReloc_abiLowerSound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms standaloneReloc_abiLowerSound

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.0.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.selfRecAtom_abiLowerSound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms selfRecAtom_abiLowerSound

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.0.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.svcNoExitAtom_abiLowerSound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms svcNoExitAtom_abiLowerSound

/-! ## 10. `FrameChunksAbLayoutMin` Non-Null Stack Slot Guarantee -/

theorem frameChunksAbLayoutMin_ab_ne_zero_smoke
    (ab : AllocaId → BitVec 64)
    (hLay : FrameChunksAbLayoutMin 128 64 [.localAlloca 0 64] ab) :
    ab 0 ≠ 0#64 :=
  hLay.ab_ne_zero rfl (by decide) (by decide)

theorem incAtom_abiLowerSoundNoTpidrWithMin
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded incAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded incAtom pl) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr incAtom.id) ctx envCtx cc1In1Out
      (incHints.frameSize + 64) .sysv
      (FrameChunksAbLayoutMin (incHints.frameSize + 64)
        incHints.frameSize incHints.chunks) incFn := by
  have hCc : testCcTable.lookup incFn.cc = some cc1In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc1In1Out.preservedLocs := fun _ hl => hl
  exact arm64AtomBridge_abiLowerSoundTermNoTpidrWithMin onExit incAtom pl ctx testCcTable cc1In1Out
    incHints incFn envCtx 64 (fun _ => 0) hCc hPres hCode hVen
    (Bool.and_eq_true _ _ |>.mp incAtom_checkNoTpidr_ok).1
    (Bool.and_eq_true _ _ |>.mp incAtom_checkNoTpidr_ok).2
    (by intro _ h; cases h)
    (by intro _ _ _ _ h; cases h)

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.0.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.incAtom_abiLowerSoundNoTpidrWithMin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms incAtom_abiLowerSoundNoTpidrWithMin

/-! ## 11. Mixed `(saved/x30, local)` & `(local, saved/x30)` `STP`/`LDP` Synthesis, Checking, & Lowering -/

/-- Synthetic `CodeAtom` exercising `(saved/x30, local)` mixed `STP` and `LDP`:
    `sub sp, sp, #32; stp x30, x0, [sp, #16]; ldp x30, x0, [sp, #16]; add sp, sp, #32; ret`. -/
private def mixedStpLdpSlAtom : CodeAtom :=
  { id := ⟨"widget_mixed_sl", 0⟩
    debugName := "widget_mixed_sl"
    align := 4
    bytes := wordsToBytesLE
      [ 0xd10083ff#32, -- sub sp, sp, #32
        0xa90103fe#32, -- stp x30, x0, [sp, #16]
        0xa94103fe#32, -- ldp x30, x0, [sp, #16]
        0x910083ff#32, -- add sp, sp, #32
        0xd65f03c0#32  -- ret
      ]
    relocs := [] }

private def mixedSlSynthCfg : Arm64AtomSynthConfig :=
  { fnCc := 0
    frameSize := 32
    maxCalleeStack := 0
    chunks := [.pad 16, .saved, .localAlloca 0 8]
    spills := [{ slot := 0, offsetFromEntrySp := -8, size := 8 }] }

private def mixedSlHints : Arm64AtomHints :=
  { frameSize := 32
    maxCalleeStack := 0
    chunks := [.pad 16, .saved, .localAlloca 0 8]
    spills := [{ slot := 0, offsetFromEntrySp := -8, size := 8 }]
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 5
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc1In1Out.argLocs
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc1In1Out
          retState := .inReg
          freeSlots := [-16]
          dead := false } ]
    dataRefs := [] }

private def mixedSlL1Fn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := [{ size := 8, align := 8 }]
    blocks :=
      [ { params := [.int .w64]
          ops :=
            [ .pure (.allocaAddr 0 0) [],
              .store .w64 0 1,
              .pure (.allocaAddr 0 0) [],
              .load .w64 0 ]
          term := .ret [0] } ] }

#guard match synthArm64AtomL2 mixedStpLdpSlAtom testCcTable mixedSlSynthCfg with
  | .ok (h, l1, l2) =>
      h == mixedSlHints && l1 == mixedSlL1Fn && checkRaise .erased l1 L2Hints.default l2
  | .error _ => false

theorem mixedSlAtom_check_ok :
    checkArm64Atom mixedStpLdpSlAtom testCcTable mixedSlHints mixedSlL1Fn = true := by
  decide +kernel

theorem mixedSlAtom_checkNoTpidr_ok :
    checkAtomNoTpidr mixedStpLdpSlAtom mixedSlHints = true := by
  decide +kernel

theorem mixedSlAtom_abiLowerSoundNoTpidr
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded mixedStpLdpSlAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded mixedStpLdpSlAtom pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr mixedStpLdpSlAtom.id) ctx envCtx
      cc1In1Out 32 .sysv mixedSlL1Fn := by
  have hCc : testCcTable.lookup mixedSlL1Fn.cc = some cc1In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc1In1Out.preservedLocs := fun _ hl => hl
  exact arm64AtomBridge_abiLowerSoundTermNoTpidr onExit mixedStpLdpSlAtom pl ctx testCcTable cc1In1Out
    mixedSlHints mixedSlL1Fn envCtx hCc hPres hCode hVen mixedSlAtom_check_ok mixedSlAtom_checkNoTpidr_ok
    (by intro _ _ _ _ h; cases h) (by intro _ h; cases h) (by intro _ _ _ _ h; cases h)

/-- Synthetic `CodeAtom` exercising `(local, saved/x30)` mixed `STP` and `LDP`:
    `sub sp, sp, #32; stp x1, x30, [sp, #16]; ldp x0, x30, [sp, #16]; add sp, sp, #32; ret`. -/
private def mixedStpLdpLsAtom : CodeAtom :=
  { id := ⟨"widget_mixed_ls", 0⟩
    debugName := "widget_mixed_ls"
    align := 4
    bytes := wordsToBytesLE
      [ 0xd10083ff#32, -- sub sp, sp, #32
        0xa9017be1#32, -- stp x1, x30, [sp, #16]
        0xa9417be0#32, -- ldp x0, x30, [sp, #16]
        0x910083ff#32, -- add sp, sp, #32
        0xd65f03c0#32  -- ret
      ]
    relocs := [] }

private def mixedLsSynthCfg : Arm64AtomSynthConfig :=
  { fnCc := 2
    frameSize := 32
    maxCalleeStack := 0
    chunks := [.localAlloca 0 24, .saved]
    spills := [{ slot := 0, offsetFromEntrySp := -32, size := 24 }] }

private def mixedLsHints : Arm64AtomHints :=
  { frameSize := 32
    maxCalleeStack := 0
    chunks := [.localAlloca 0 24, .saved]
    spills := [{ slot := 0, offsetFromEntrySp := -32, size := 24 }]
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 5
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc2In1Out.argLocs
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc2In1Out
          retState := .inReg
          freeSlots := [-8]
          dead := false } ]
    dataRefs := [] }

private def mixedLsL1Fn : V4Fn :=
  { cc := 2
    entry := 0
    allocas := [{ size := 24, align := 8 }]
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops :=
            [ .pure (.allocaAddr 0 16) [],
              .store .w64 0 1,
              .pure (.allocaAddr 0 16) [],
              .load .w64 0 ]
          term := .ret [0] } ] }

#guard match synthArm64AtomL2 mixedStpLdpLsAtom testCcTable mixedLsSynthCfg with
  | .ok (h, l1, l2) =>
      h == mixedLsHints && l1 == mixedLsL1Fn && checkRaise .erased l1 L2Hints.default l2
  | .error _ => false

theorem mixedLsAtom_check_ok :
    checkArm64Atom mixedStpLdpLsAtom testCcTable mixedLsHints mixedLsL1Fn = true := by
  decide +kernel

theorem mixedLsAtom_checkNoTpidr_ok :
    checkAtomNoTpidr mixedStpLdpLsAtom mixedLsHints = true := by
  decide +kernel

theorem mixedLsAtom_abiLowerSoundNoTpidr
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded mixedStpLdpLsAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded mixedStpLdpLsAtom pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr mixedStpLdpLsAtom.id) ctx envCtx
      cc2In1Out 32 .sysv mixedLsL1Fn := by
  have hCc : testCcTable.lookup mixedLsL1Fn.cc = some cc2In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc2In1Out.preservedLocs := fun _ hl => hl
  exact arm64AtomBridge_abiLowerSoundTermNoTpidr onExit mixedStpLdpLsAtom pl ctx testCcTable cc2In1Out
    mixedLsHints mixedLsL1Fn envCtx hCc hPres hCode hVen mixedLsAtom_check_ok mixedLsAtom_checkNoTpidr_ok
    (by intro _ _ _ _ h; cases h) (by intro _ h; cases h) (by intro _ _ _ _ h; cases h)

/-- Synthetic `CodeAtom` exercising callee-saved `x19` paired with `xzr` store and GPR reload:
    `sub sp, sp, #16; stp x19, xzr, [sp, #0]; ldp x19, x0, [sp, #0]; add sp, sp, #16; ret`. -/
private def mixedX19XzrAtom : CodeAtom :=
  { id := ⟨"widget_mixed_x19_xzr", 0⟩
    debugName := "widget_mixed_x19_xzr"
    align := 4
    bytes := wordsToBytesLE
      [ 0xd10043ff#32, -- sub sp, sp, #16
        0xa9007ff3#32, -- stp x19, xzr, [sp, #0]
        0xa94003f3#32, -- ldp x19, x0, [sp, #0]
        0x910043ff#32, -- add sp, sp, #16
        0xd65f03c0#32  -- ret
      ]
    relocs := [] }

private def mixedX19XzrSynthCfg : Arm64AtomSynthConfig :=
  { fnCc := 1
    frameSize := 16
    maxCalleeStack := 0
    chunks := [.saved, .localAlloca 0 8] }

#guard match synthArm64AtomL2 mixedX19XzrAtom testCcTable mixedX19XzrSynthCfg with
  | .ok (h, l1, l2) =>
      checkArm64AtomNoTpidr mixedX19XzrAtom testCcTable h l1 &&
      checkRaise .erased l1 L2Hints.default l2
  | .error _ => false

/-- Negative test: wrong local-alloca offset in mixed `STP` fails `checkArm64Atom`. -/
theorem mixedSlAtom_wrong_alloca_off_fails :
    checkArm64Atom mixedStpLdpSlAtom testCcTable mixedSlHints
      { mixedSlL1Fn with
        blocks := mixedSlL1Fn.blocks.map fun b =>
          { b with
            ops := b.ops.map fun
              | .pure (.allocaAddr 0 0) [] => .pure (.allocaAddr 0 8) []
              | op => op } } = false := by
  decide +kernel

/-- Negative test: missing `.saved` slot in `chunks` fails `checkArm64Atom`. -/
theorem mixedSlAtom_missing_saved_slot_fails :
    checkArm64Atom mixedStpLdpSlAtom testCcTable
      { mixedSlHints with chunks := [.pad 24, .localAlloca 0 8] }
      mixedSlL1Fn = false := by
  decide +kernel

/-- Negative test: mixed `LDP` clobbering an `.inReg` callee-saved register (`x19`) is rejected. -/
theorem mixedLdp_clobber_inReg_saved_fails :
    checkArm64MixedLdpReload cc1In1Out (-8)
      (.ldp .W64 false (.gpr 30#5) (.gpr 19#5) (.Offset .sp 16#64))
      { locMap := []
        spOffset := -32
        savedMap := [(Arm64Loc.x ⟨19, by decide⟩, .inReg)]
        retState := .spilled (-16) .w64
        spills := [] }
      [.pure (.allocaAddr 0 0) [], .load .w64 0] = none := by
  decide +kernel

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.0.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.mixedSlAtom_abiLowerSoundNoTpidr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms mixedSlAtom_abiLowerSoundNoTpidr

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.0.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.mixedLsAtom_abiLowerSoundNoTpidr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms mixedLsAtom_abiLowerSoundNoTpidr

/-! ## 12. Standalone `.adrpHi21` + `.ldst128Lo12` (`LDR`/`STR Q128`) Tests -/

/-- Synthetic `CodeAtom` exercising non-adjacent standalone `.adrpHi21` + `.ldst128Lo12`
    128-bit SIMD load and store (`ldr q0, [x8, #:lo12:vecConst]; str q0, [x8, #:lo12:vecConst]`). -/
private def ldst128Lo12Atom : CodeAtom :=
  { id := ⟨"widget_ldst128_lo12", 0⟩
    debugName := "widget_ldst128_lo12"
    align := 4
    bytes := wordsToBytesLE
      [ 0x90000008#32, -- 0x00: adrp x8, vecConst
        0x91000400#32, -- 0x04: add  x0, x0, #1
        0x3dc00100#32, -- 0x08: ldr  q0, [x8, #:lo12:vecConst]
        0x3d800100#32, -- 0x0c: str  q0, [x8, #:lo12:vecConst]
        0xd65f03c0#32  -- 0x10: ret
      ]
    relocs :=
      [ { offset := 0x00, kind := .adrpHi21, target := .sym "vecConst" false, addend := 0 },
        { offset := 0x08, kind := .ldst128Lo12, target := .sym "vecConst" false, addend := 0 },
        { offset := 0x0c, kind := .ldst128Lo12, target := .sym "vecConst" false, addend := 0 } ] }

private def ldst128Lo12Hints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 5
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc1In1Out.argLocs
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc1In1Out
          retState := .inReg
          freeSlots := []
          dead := false } ]
    dataRefs := [{ sym := 0, target := .sym "vecConst" false, addend := 0, symAddend := 0 }] }

private def ldst128Lo12L1Fn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64]
          ops :=
            [ .pure (.symAddr 0 0) [],
              .pure (.const .w64 0xfffffffffffff000#64) [],
              .pure (.bin .and .w64) [1, 0],
              .pure (.const .w64 1#64) [],
              .pure (.bin .add .w64) [4, 0],
              .pure (.symAddr 0 0) [],
              .pure (.const .w64 0xfff#64) [],
              .pure (.bin .and .w64) [1, 0],
              .pure (.bin .add .w64) [5, 0],
              .load .w128 0,
              .pure (.symAddr 0 0) [],
              .pure (.const .w64 0xfff#64) [],
              .pure (.bin .and .w64) [1, 0],
              .pure (.bin .add .w64) [10, 0],
              .store .w128 0 4 ]
          term := .ret [9] } ] }

theorem ldst128Lo12Atom_check_dataRefs_ok :
    checkArm64Atom ldst128Lo12Atom testCcTable ldst128Lo12Hints ldst128Lo12L1Fn = true := by
  decide +kernel

theorem ldst128Lo12Atom_check_syms_ok :
    checkArm64Atom ldst128Lo12Atom testCcTable
      { ldst128Lo12Hints with
        dataRefs := [],
        syms := [{ sym := 0, target := .sym "vecConst" false, addend := 0 }] }
      ldst128Lo12L1Fn = true := by
  decide +kernel

theorem ldst128Lo12Atom_check_missing_refs_fails :
    checkArm64Atom ldst128Lo12Atom testCcTable
      { ldst128Lo12Hints with dataRefs := [], syms := [] }
      ldst128Lo12L1Fn = false := by
  decide +kernel

theorem ldst128Lo12Atom_checkNoTpidr_ok :
    checkAtomNoTpidr ldst128Lo12Atom ldst128Lo12Hints = true := by
  decide +kernel

theorem ldst128Lo12Atom_abiLowerSoundNoTpidr
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded ldst128Lo12Atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded ldst128Lo12Atom pl)
    (hDataRef : envCtx.symAddr 0 + BitVec.ofInt 64 0 = pl.resolveTarget (.sym "vecConst" false) 0) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr ldst128Lo12Atom.id) ctx envCtx
      cc1In1Out 0 .sysv ldst128Lo12L1Fn := by
  have hCc : testCcTable.lookup ldst128Lo12L1Fn.cc = some cc1In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc1In1Out.preservedLocs := fun _ hl => hl
  exact arm64AtomBridge_abiLowerSoundTermNoTpidr onExit ldst128Lo12Atom pl ctx testCcTable cc1In1Out
    ldst128Lo12Hints ldst128Lo12L1Fn envCtx hCc hPres hCode hVen
    ldst128Lo12Atom_check_dataRefs_ok ldst128Lo12Atom_checkNoTpidr_ok
    (by intro _ _ _ _ h; cases h)
    (by
      intro desc hMem
      simp only [ldst128Lo12Hints, List.mem_singleton] at hMem
      subst hMem
      exact hDataRef)
    (by intro _ _ _ _ h; cases h)

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.0.ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests.ldst128Lo12Atom_abiLowerSoundNoTpidr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ldst128Lo12Atom_abiLowerSoundNoTpidr

end ProofLib.Arm64.Testing.V4.Arm64AtomBridgeTests
