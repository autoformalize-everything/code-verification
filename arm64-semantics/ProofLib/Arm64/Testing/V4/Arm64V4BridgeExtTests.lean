/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.V4.Arm64AtomBridge
import ProofLib.Arm64.V4.Arm64AtomSynth
meta import ProofLib.Arm64.V4.Arm64AtomBridge
meta import ProofLib.Arm64.V4.Arm64AtomSynth

/-!
# ProofLib V4 Extended Atom-Bridge Regression Tests (`Arm64V4BridgeExtTests`)

Kernel-checked Cert 1 synthesis, `checkArm64Atom` (`decide +kernel`), negative checks, and
end-to-end `arm64AtomBridge_abiLowerSoundTermTpidr` soundness tests covering:
1. Acquire/release & LSE atomic instructions (`LDAR`, `STLR`, `STXR`, `CAS`, `SWP`, `LDADD`).
2. SIMD/FP extensions (`LD4`, non-zero `MOVI`, `XTN`/`XTN2`, `UCVTF`, `FMUL`, `FNEG`, `FCSEL`,
   `FMOV`).
3. Indirect control flow: `BLR` indirect calls (`Op.callInd`), `BR` indirect tail calls
   (`Term.tailCallInd`), explicit jump-table switches (`ADR` + `LDRB` + `ADD` + `BR`), and
   uniform-stride jump-table switches (`ADR` + `ADD` + `BR`).
4. Static-ELF 4-instruction TLSDESC local-exec relaxation (`.tlsdescAdrPage21` +
   `.tlsdescLd64Lo12` + `.tlsdescAddLo12` + `.tlsdescCall`).

- **Layer / Role**: AArch64 V4 extended atom-bridge unit tests (`prooflib-arm64`, `Role::Test`, `0 TCB`).
-/

set_option autoImplicit false

open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.V4.L1
open ProofLib.Arm64.V4

namespace ProofLib.Arm64.Testing.V4.Arm64V4BridgeExtTests

/-! ## Shared Synthetic Fixture Helpers -/

private def wordsToBytesLE (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap AsmCore.leBytes32

private def cc1In1Out : CallConv Arm64Loc := aapcs64CallConv 1 1 0 0 false
private def cc2In1Out : CallConv Arm64Loc := aapcs64CallConv 2 1 0 0 false

private def testCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf [(0, cc1In1Out), (1, cc2In1Out)]

private def allSaved1 : PreservedMap Arm64Loc :=
  @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc1In1Out

private def allSaved2 : PreservedMap Arm64Loc :=
  @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc2In1Out

/-! ## 1. Atomics (`LDAR`, `STLR`, `STXR`, `CAS`, `SWP`, `LDADD`) -/

private def atomicAtom : CodeAtom :=
  { id := ⟨"widget_atomic", 0⟩
    debugName := "widget_atomic_ops"
    align := 4
    bytes := wordsToBytesLE
      [ 0xc8dffc01#32, -- ldar x1, [x0]
        0xc89ffc01#32, -- stlr x1, [x0]
        0xc8027c01#32, -- stxr w2, x1, [x0]
        0xc8a17c02#32, -- cas x1, x2, [x0]
        0xf8218003#32, -- swp x1, x3, [x0]
        0xf8210000#32, -- ldadd x1, x0, [x0]
        0xd65f03c0#32  -- ret
      ]
    relocs := [] }

private def atomicCfg : Arm64AtomSynthConfig :=
  { fnCc := 0, frameSize := 0, maxCalleeStack := 0, chunks := [] }

private def atomicHints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 7
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc1In1Out.argLocs
          spOff := 0
          saved := allSaved1
          retState := .inReg
          freeSlots := []
          dead := false } ]
    dataRefs := [] }

private def atomicFn : V4Fn :=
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
              .loadAtm .w64 .acquire 4,
              .pure (.const .w64 7#64) [],
              .pure (.bin .and .w64) [6, 0],
              .pure (.const .w64 0#64) [],
              .pure (.cmp .eq .w64) [1, 0],
              .assert 0,
              .storeAtm .w64 .release 9 4,
              .pure (.const .w64 7#64) [],
              .pure (.bin .and .w64) [10, 0],
              .pure (.const .w64 0#64) [],
              .pure (.cmp .eq .w64) [1, 0],
              .assert 0,
              .storeExcl .w64 .relaxed 13 8,
              .pure (.const .w64 0#64) [],
              .pure (.const .w64 1#64) [],
              .pure (.select (.int .w64)) [2, 1, 0],
              .pure (.const .w64 7#64) [],
              .pure (.bin .and .w64) [18, 0],
              .pure (.const .w64 0#64) [],
              .pure (.cmp .eq .w64) [1, 0],
              .assert 0,
              .casAtm .w64 .relaxed .relaxed 21 16 4,
              .pure (.const .w64 7#64) [],
              .pure (.bin .and .w64) [23, 0],
              .pure (.const .w64 0#64) [],
              .pure (.cmp .eq .w64) [1, 0],
              .assert 0,
              .rmwAtm .xchg .w64 .relaxed 26 4,
              .pure (.const .w64 7#64) [],
              .pure (.bin .and .w64) [28, 0],
              .pure (.const .w64 0#64) [],
              .pure (.cmp .eq .w64) [1, 0],
              .assert 0,
              .rmwAtm .add .w64 .relaxed 31 9 ]
          term := .ret [0] } ] }

#guard match synthArm64Atom atomicAtom testCcTable atomicCfg with
  | .ok (h, fn) => h == atomicHints && fn == atomicFn
  | .error _ => false

theorem atomicAtom_check_ok :
    checkArm64Atom atomicAtom testCcTable atomicHints atomicFn = true := by
  decide +kernel

theorem atomicAtom_abiLowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded atomicAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atomicAtom pl) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr atomicAtom.id) ctx envCtx
      cc1In1Out 0 .sysv atomicFn := by
  have hCc : testCcTable.lookup atomicFn.cc = some cc1In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc1In1Out.preservedLocs := fun _ hl => hl
  exact arm64AtomBridge_abiLowerSoundTermTpidr onExit atomicAtom pl ctx testCcTable cc1In1Out
    atomicHints atomicFn envCtx hCc hPres hCode hVen atomicAtom_check_ok
    (by intro _ _ _ _ h; cases h)

/-! ## 2. SIMD & FP (`LD4`, non-zero `MOVI`, `XTN`/`XTN2`, `UCVTF`, `FMUL`, `FNEG`, `FCSEL`, `FMOV`) -/

private def simdFpAtom : CodeAtom :=
  { id := ⟨"widget_simdfp", 0⟩
    debugName := "widget_simdfp_ops"
    align := 4
    bytes := wordsToBytesLE
      [ 0x4c400c00#32, -- ld4 {v0.2d, v1.2d, v2.2d, v3.2d}, [x0]
        0x4f02e444#32, -- movi v4.16b, #0x42
        0x0e612805#32, -- xtn v5.4h, v0.4s
        0x4e612825#32, -- xtn2 v5.8h, v1.4s
        0x9e630026#32, -- ucvtf d6, x1
        0x1e6608c7#32, -- fmul d7, d6, d6
        0x1e6140e6#32, -- fneg d6, d7
        0xf100003f#32, -- cmp x1, #0
        0x1e670cc0#32, -- fcsel d0, d6, d7, eq
        0x9e660000#32, -- fmov x0, d0
        0xd65f03c0#32  -- ret
      ]
    relocs := [] }

private def simdFpCfg : Arm64AtomSynthConfig :=
  { fnCc := 1, frameSize := 0, maxCalleeStack := 0, chunks := [] }

private def simdFpHints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 11
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc2In1Out.argLocs
          spOff := 0
          saved := allSaved2
          retState := .inReg
          freeSlots := []
          dead := false } ]
    dataRefs := [] }

private def simdFpFn : V4Fn :=
  { cc := 1
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops :=
            [ .load .w128 1,
              .pure (.const .w64 0x10#64) [],
              .pure (.bin .add .w64) [3, 0],
              .load .w128 0,
              .pure (.const .w64 0x20#64) [],
              .pure (.bin .add .w64) [6, 0],
              .load .w128 0,
              .pure (.const .w64 0x30#64) [],
              .pure (.bin .add .w64) [9, 0],
              .load .w128 0,
              .isaRaw 2107 [9, 3],
              .isaRaw 2111 [10, 4],
              .isaRaw 2107 [8, 2],
              .isaRaw 2111 [9, 3],
              .pure (.const128 0x42424242424242424242424242424242#128) [],
              .isaRaw 1074 [4],
              .isaRaw 1330 [0, 4],
              .isaRaw 287 [17],
              .isaRaw 289 [0, 0],
              .isaRaw 281 [0],
              .pure (.const .w64 0#64) [],
              .pure (.bin .sub .w64) [21, 0],
              .pure (.const .w64 0#64) [],
              .pure (.cmp .slt .w64) [1, 0],
              .pure (.cmp .eq .w64) [2, 1],
              .pure (.cmp .uge .w64) [25, 4],
              .pure (.ovf .subS .w64) [26, 5],
              .pure (.select .v128) [2, 7, 8],
              .isaRaw 263 [0],
              .isaRaw 259 [0],
              .isaRaw 273 [0] ]
          term := .ret [0] } ] }

#guard match synthArm64Atom simdFpAtom testCcTable simdFpCfg with
  | .ok (h, fn) => h == simdFpHints && fn == simdFpFn
  | .error _ => false

theorem simdFpAtom_check_ok :
    checkArm64Atom simdFpAtom testCcTable simdFpHints simdFpFn = true := by
  decide +kernel

theorem simdFpAtom_abiLowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded simdFpAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded simdFpAtom pl) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr simdFpAtom.id) ctx envCtx
      cc2In1Out 0 .sysv simdFpFn := by
  have hCc : testCcTable.lookup simdFpFn.cc = some cc2In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc2In1Out.preservedLocs := fun _ hl => hl
  exact arm64AtomBridge_abiLowerSoundTermTpidr onExit simdFpAtom pl ctx testCcTable cc2In1Out
    simdFpHints simdFpFn envCtx hCc hPres hCode hVen simdFpAtom_check_ok
    (by intro _ _ _ _ h; cases h)

/-! ## 3. Indirect `BLR` Call (`Op.callInd`) -/

private def blrAtom : CodeAtom :=
  { id := ⟨"widget_blr", 0⟩
    debugName := "widget_ind_call"
    align := 4
    bytes := wordsToBytesLE
      [ 0xa9bf7bfd#32, -- stp x29, x30, [sp, #-16]!
        0xd63f0020#32, -- blr x1
        0xa8c17bfd#32, -- ldp x29, x30, [sp], #16
        0xd65f03c0#32  -- ret
      ]
    relocs := [] }

private def blrCfg : Arm64AtomSynthConfig :=
  { fnCc := 1
    frameSize := 16
    maxCalleeStack := 16
    chunks := [.saved, .saved]
    indCallees := [{ off := 4, ccId := 0, stackNeed := 0, flavor := .sysv }] }

private def blrHints : Arm64AtomHints :=
  { frameSize := 16
    maxCalleeStack := 16
    chunks := [.saved, .saved]
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 4
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc2In1Out.argLocs
          spOff := 0
          saved := allSaved2
          retState := .inReg
          freeSlots := [-16, -8]
          dead := false } ]
    dataRefs := []
    indCallees := [{ off := 4, ccId := 0, stackNeed := 0, flavor := .sysv }] }

private def blrFn : V4Fn :=
  { cc := 1
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops := [.callInd 0 0 [1]]
          term := .ret [0] } ] }

#guard match synthArm64Atom blrAtom testCcTable blrCfg with
  | .ok (h, fn) => h == blrHints && fn == blrFn
  | .error _ => false

theorem blrAtom_check_ok :
    checkArm64Atom blrAtom testCcTable blrHints blrFn = true := by
  decide +kernel

theorem blrAtom_check_missing_indCallees_fails :
    checkArm64Atom blrAtom testCcTable { blrHints with indCallees := [] } blrFn = false := by
  decide +kernel

theorem blrAtom_abiLowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded blrAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded blrAtom pl)
    (hIndCallee : ∀ (fnPtr : BitVec 64) (sig : CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc1In1Out 0 .sysv = some sig →
      envCtx.callsInd fnPtr 0 spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr blrAtom.id) ctx envCtx
      cc2In1Out 32 .sysv blrFn := by
  have hCc : testCcTable.lookup blrFn.cc = some cc2In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc2In1Out.preservedLocs := fun _ hl => hl
  refine arm64AtomBridge_abiLowerSoundTermTpidr onExit blrAtom pl ctx testCcTable cc2In1Out
    blrHints blrFn envCtx hCc hPres hCode hVen blrAtom_check_ok
    (by intro _ _ _ _ h; cases h)
    (hCallsInd := ?_)
  intro desc calleeCc sig fnPtr spec hMem hCalleeCc hSig hCall
  simp only [blrHints, List.mem_singleton] at hMem
  subst hMem
  have hCcEq : calleeCc = cc1In1Out := by
    have hLk : testCcTable.lookup 0 = some cc1In1Out := rfl
    rw [hLk] at hCalleeCc
    exact Option.some.inj hCalleeCc.symm
  subst hCcEq
  exact hIndCallee fnPtr sig spec hSig hCall

/-! ## 4. Indirect Tail-Call `BR` (`Term.tailCallInd`) -/

private def tailBrAtom : CodeAtom :=
  { id := ⟨"widget_tailbr", 0⟩
    debugName := "widget_ind_tail"
    align := 4
    bytes := wordsToBytesLE
      [ 0xd61f0020#32  -- br x1
      ]
    relocs := [] }

private def tailBrCfg : Arm64AtomSynthConfig :=
  { fnCc := 1
    frameSize := 0
    maxCalleeStack := 0
    chunks := []
    indCallees := [{ off := 0, ccId := 0, stackNeed := 0, flavor := .sysv }] }

private def tailBrHints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 1
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc2In1Out.argLocs
          spOff := 0
          saved := allSaved2
          retState := .inReg
          freeSlots := []
          dead := false } ]
    dataRefs := []
    indCallees := [{ off := 0, ccId := 0, stackNeed := 0, flavor := .sysv }] }

private def tailBrFn : V4Fn :=
  { cc := 1
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops := []
          term := .tailCallInd 0 0 [1] } ] }

#guard match synthArm64Atom tailBrAtom testCcTable tailBrCfg with
  | .ok (h, fn) => h == tailBrHints && fn == tailBrFn
  | .error _ => false

theorem tailBrAtom_check_ok :
    checkArm64Atom tailBrAtom testCcTable tailBrHints tailBrFn = true := by
  decide +kernel

theorem tailBrAtom_check_missing_indCallees_fails :
    checkArm64Atom tailBrAtom testCcTable { tailBrHints with indCallees := [] } tailBrFn = false := by
  decide +kernel

theorem tailBrAtom_abiLowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded tailBrAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded tailBrAtom pl)
    (hIndCallee : ∀ (fnPtr : BitVec 64) (sig : CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc1In1Out 0 .sysv = some sig →
      envCtx.callsInd fnPtr 0 spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr tailBrAtom.id) ctx envCtx
      cc2In1Out 0 .sysv tailBrFn := by
  have hCc : testCcTable.lookup tailBrFn.cc = some cc2In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc2In1Out.preservedLocs := fun _ hl => hl
  refine arm64AtomBridge_abiLowerSoundTermTpidr onExit tailBrAtom pl ctx testCcTable cc2In1Out
    tailBrHints tailBrFn envCtx hCc hPres hCode hVen tailBrAtom_check_ok
    (by intro _ _ _ _ h; cases h)
    (hCallsInd := ?_)
  intro desc calleeCc sig fnPtr spec hMem hCalleeCc hSig hCall
  simp only [tailBrHints, List.mem_singleton] at hMem
  subst hMem
  have hCcEq : calleeCc = cc1In1Out := by
    have hLk : testCcTable.lookup 0 = some cc1In1Out := rfl
    rw [hLk] at hCalleeCc
    exact Option.some.inj hCalleeCc.symm
  subst hCcEq
  exact hIndCallee fnPtr sig spec hSig hCall

/-! ## 5. Jump-Table Switch (`ADR` + `LDRB` + `ADD` + `BR`) -/

private def switchTableAtom : CodeAtom :=
  { id := ⟨"widget_sw_tbl", 0⟩
    debugName := "widget_switch_table"
    align := 4
    bytes := wordsToBytesLE
      [ 0x1000008a#32, -- 0x00: adr x10, #0x10
        0x3860682b#32, -- 0x04: ldrb w11, [x1, x0]
        0x8b0b094a#32, -- 0x08: add x10, x10, x11, lsl #2
        0xd61f0140#32, -- 0x0c: br x10
        0xd2800020#32, -- 0x10: mov x0, #1
        0xd65f03c0#32, -- 0x14: ret
        0xd2800040#32, -- 0x18: mov x0, #2
        0xd65f03c0#32  -- 0x1c: ret
      ]
    relocs := [] }

private def switchTableCfg : Arm64AtomSynthConfig :=
  { fnCc := 1
    frameSize := 0
    maxCalleeStack := 0
    chunks := []
    dataRefs :=
      [ { sym := 0
          target := .atom switchTableAtom.id 0
          addend := 0
          symAddend := 0 } ]
    jumpTables :=
      [ { off := 12
          selfSym := 0
          shift := 0
          scrutLoc := .x0
          armOffsets := [16, 24]
          defOffset? := none
          isStride := false } ] }

private def switchTableHints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 4
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc2In1Out.argLocs
          spOff := 0
          saved := allSaved2
          retState := .inReg
          freeSlots := []
          dead := false },
        { off := 16
          insnsLen := 2
          entryLocs := []
          spOff := 0
          saved := allSaved2
          retState := .inReg
          freeSlots := []
          dead := false },
        { off := 24
          insnsLen := 2
          entryLocs := []
          spOff := 0
          saved := allSaved2
          retState := .inReg
          freeSlots := []
          dead := false } ]
    dataRefs :=
      [ { sym := 0
          target := .atom switchTableAtom.id 0
          addend := 0
          symAddend := 0 } ]
    jumpTables :=
      [ { off := 12
          selfSym := 0
          shift := 0
          scrutLoc := .x0
          armOffsets := [16, 24]
          defOffset? := none
          isStride := false } ] }

private def switchTableFn : V4Fn :=
  { cc := 1
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops :=
            [ .pure (.symAddr 0 16) [],
              .pure (.bin .add .w64) [1, 2],
              .load .w8 0,
              .pure (.zext .w8 .w64) [0],
              .pure (.const .w64 2#64) [],
              .pure (.bin .shl .w64) [1, 0],
              .pure (.bin .add .w64) [5, 0],
              .pure (.symAddr 0 16) [],
              .pure (.const .w64 1#64) [],
              .pure (.cmp .eq .w64) [10, 0],
              .pure (.symAddr 0 24) [],
              .pure (.select (.int .w64)) [1, 0, 3],
              .pure (.cmp .eq .w64) [5, 0],
              .assert 0 ]
          term := .switch 14 [(1, []), (2, [])] none },
        { params := []
          ops := [.pure (.const .w64 1#64) []]
          term := .ret [0] },
        { params := []
          ops := [.pure (.const .w64 2#64) []]
          term := .ret [0] } ] }

#guard match synthArm64Atom switchTableAtom testCcTable switchTableCfg with
  | .ok (h, fn) => h == switchTableHints && fn == switchTableFn
  | .error _ => false

theorem switchTableAtom_check_ok :
    checkArm64Atom switchTableAtom testCcTable switchTableHints switchTableFn = true := by
  decide +kernel

theorem switchTableAtom_check_missing_jumpTables_fails :
    checkArm64Atom switchTableAtom testCcTable
      { switchTableHints with jumpTables := [] } switchTableFn = false := by
  decide +kernel

theorem switchTableAtom_check_missing_dataRefs_fails :
    checkArm64Atom switchTableAtom testCcTable
      { switchTableHints with dataRefs := [] } switchTableFn = false := by
  decide +kernel

theorem switchTableAtom_abiLowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded switchTableAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded switchTableAtom pl)
    (hSelfSym : envCtx.symAddr 0 = pl.atomAddr switchTableAtom.id) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr switchTableAtom.id) ctx envCtx
      cc2In1Out 0 .sysv switchTableFn := by
  have hCc : testCcTable.lookup switchTableFn.cc = some cc2In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc2In1Out.preservedLocs := fun _ hl => hl
  refine arm64AtomBridge_abiLowerSoundTermTpidr onExit switchTableAtom pl ctx testCcTable cc2In1Out
    switchTableHints switchTableFn envCtx hCc hPres hCode hVen switchTableAtom_check_ok
    (by intro _ _ _ _ h; cases h)
    ?_
  intro desc hMem
  simp only [switchTableHints, List.mem_singleton] at hMem
  subst hMem
  simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hSelfSym

/-! ## 6. Uniform-Stride Jump-Table Switch (`ADR` + `ADD` + `BR`) -/

private def switchStrideAtom : CodeAtom :=
  { id := ⟨"widget_sw_stride", 0⟩
    debugName := "widget_switch_stride"
    align := 4
    bytes := wordsToBytesLE
      [ 0x1000006a#32, -- 0x00: adr x10, #0x0c
        0x8b000d4a#32, -- 0x04: add x10, x10, x0, lsl #3
        0xd61f0140#32, -- 0x08: br x10
        0xd2800020#32, -- 0x0c: mov x0, #1
        0xd65f03c0#32, -- 0x10: ret
        0xd2800040#32, -- 0x14: mov x0, #2
        0xd65f03c0#32  -- 0x18: ret
      ]
    relocs := [] }

private def switchStrideCfg : Arm64AtomSynthConfig :=
  { fnCc := 0
    frameSize := 0
    maxCalleeStack := 0
    chunks := []
    dataRefs :=
      [ { sym := 0
          target := .atom switchStrideAtom.id 0
          addend := 0
          symAddend := 0 } ]
    jumpTables :=
      [ { off := 8
          selfSym := 0
          shift := 3
          scrutLoc := .x0
          armOffsets := [12, 20]
          defOffset? := none
          isStride := true } ] }

private def switchStrideHints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 3
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc1In1Out.argLocs
          spOff := 0
          saved := allSaved1
          retState := .inReg
          freeSlots := []
          dead := false },
        { off := 12
          insnsLen := 2
          entryLocs := []
          spOff := 0
          saved := allSaved1
          retState := .inReg
          freeSlots := []
          dead := false },
        { off := 20
          insnsLen := 2
          entryLocs := []
          spOff := 0
          saved := allSaved1
          retState := .inReg
          freeSlots := []
          dead := false } ]
    dataRefs :=
      [ { sym := 0
          target := .atom switchStrideAtom.id 0
          addend := 0
          symAddend := 0 } ]
    jumpTables :=
      [ { off := 8
          selfSym := 0
          shift := 3
          scrutLoc := .x0
          armOffsets := [12, 20]
          defOffset? := none
          isStride := true } ] }

private def switchStrideFn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64]
          ops :=
            [ .pure (.symAddr 0 12) [],
              .pure (.const .w64 3#64) [],
              .pure (.bin .shl .w64) [2, 0],
              .pure (.bin .add .w64) [2, 0],
              .pure (.symAddr 0 12) [],
              .pure (.const .w64 3#64) [],
              .pure (.bin .shl .w64) [6, 0],
              .pure (.bin .add .w64) [2, 0],
              .pure (.cmp .eq .w64) [4, 0],
              .assert 0 ]
          term := .switch 9 [(1, []), (2, [])] none },
        { params := []
          ops := [.pure (.const .w64 1#64) []]
          term := .ret [0] },
        { params := []
          ops := [.pure (.const .w64 2#64) []]
          term := .ret [0] } ] }

#guard match synthArm64Atom switchStrideAtom testCcTable switchStrideCfg with
  | .ok (h, fn) => h == switchStrideHints && fn == switchStrideFn
  | .error _ => false

theorem switchStrideAtom_check_ok :
    checkArm64Atom switchStrideAtom testCcTable switchStrideHints switchStrideFn = true := by
  decide +kernel

theorem switchStrideAtom_abiLowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded switchStrideAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded switchStrideAtom pl)
    (hSelfSym : envCtx.symAddr 0 = pl.atomAddr switchStrideAtom.id) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr switchStrideAtom.id) ctx envCtx
      cc1In1Out 0 .sysv switchStrideFn := by
  have hCc : testCcTable.lookup switchStrideFn.cc = some cc1In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc1In1Out.preservedLocs := fun _ hl => hl
  refine arm64AtomBridge_abiLowerSoundTermTpidr onExit switchStrideAtom pl ctx testCcTable cc1In1Out
    switchStrideHints switchStrideFn envCtx hCc hPres hCode hVen switchStrideAtom_check_ok
    (by intro _ _ _ _ h; cases h)
    ?_
  intro desc hMem
  simp only [switchStrideHints, List.mem_singleton] at hMem
  subst hMem
  simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hSelfSym

/-! ## 7. Static-ELF 4-Instruction TLSDESC Relaxation -/

private def tlsDescTarget : TargetRef := .sym "widget_tls_slot" false

private def tlsDescAtom : CodeAtom :=
  { id := ⟨"widget_tlsdesc", 0⟩
    debugName := "widget_tlsdesc_addr"
    align := 4
    bytes := wordsToBytesLE
      [ 0x90000000#32, -- adrp x0, widget_tls_slot  (.tlsdescAdrPage21 -> movz x0, #:tprel_g1:..., lsl #16)
        0xf9400001#32, -- ldr  x1, [x0, #0]         (.tlsdescLd64Lo12  -> movk x0, #:tprel_g0_nc:...)
        0x91000000#32, -- add  x0, x0, #0           (.tlsdescAddLo12   -> nop)
        0xd63f0020#32, -- blr  x1                   (.tlsdescCall      -> nop)
        0xd53bd041#32, -- mrs  x1, tpidr_el0
        0x8b000020#32, -- add  x0, x1, x0
        0xd65f03c0#32  -- ret
      ]
    relocs :=
      [ { offset := 0,  kind := .tlsdescAdrPage21, target := tlsDescTarget, addend := 0 },
        { offset := 4,  kind := .tlsdescLd64Lo12,  target := tlsDescTarget, addend := 0 },
        { offset := 8,  kind := .tlsdescAddLo12,   target := tlsDescTarget, addend := 0 },
        { offset := 12, kind := .tlsdescCall,      target := tlsDescTarget, addend := 0 } ] }

private def tlsDescRef : Arm64TlsDescRefDesc :=
  { sym := 0, target := tlsDescTarget, addend := 0, symAddend := 0 }

private def tlsDescCfg : Arm64AtomSynthConfig :=
  { fnCc := 0, frameSize := 0, maxCalleeStack := 0, chunks := [], tlsDescRefs := [tlsDescRef] }

private def tlsDescHints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 7
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc1In1Out.argLocs
          spOff := 0
          saved := allSaved1
          retState := .inReg
          freeSlots := []
          dead := false } ]
    tlsDescRefs := [tlsDescRef] }

private def tlsDescFn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64]
          ops :=
            [ .pure (.symAddr 0 0) [],
              .pure .tlsBase [],
              .pure (.bin .add .w64) [0, 1] ]
          term := .ret [0] } ] }

#guard match synthArm64Atom tlsDescAtom testCcTable tlsDescCfg with
  | .ok (h, fn) => h == tlsDescHints && fn == tlsDescFn
  | .error _ => false

theorem tlsDescAtom_check_ok :
    checkArm64Atom tlsDescAtom testCcTable tlsDescHints tlsDescFn = true := by
  decide +kernel

theorem tlsDescAtom_abiLowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded tlsDescAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded tlsDescAtom pl)
    (hTlsSym : envCtx.symAddr 0 = pl.resolveTarget tlsDescTarget 0 &&& 0xffffffff#64) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr tlsDescAtom.id) ctx envCtx
      cc1In1Out 0 .sysv tlsDescFn := by
  have hCc : testCcTable.lookup tlsDescFn.cc = some cc1In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc1In1Out.preservedLocs := fun _ hl => hl
  refine arm64AtomBridge_abiLowerSoundTermTpidr onExit tlsDescAtom pl ctx testCcTable cc1In1Out
    tlsDescHints tlsDescFn envCtx hCc hPres hCode hVen tlsDescAtom_check_ok
    (by intro _ _ _ _ h; cases h)
    (hTlsDescRefs := ?_)
  intro desc hMem
  simp only [tlsDescHints, List.mem_singleton] at hMem
  subst hMem
  simpa [tlsDescRef] using hTlsSym

/-! ## 8. Minimum-SP Stack Layout (`FrameChunksAbLayoutMin`) & Non-Null Alloca Base -/

private def minSpAtom : CodeAtom :=
  { id := ⟨"widget_minsp", 0⟩
    debugName := "widget_minsp_alloca"
    align := 4
    bytes := wordsToBytesLE
      [ 0xd10083ff#32, -- sub sp, sp, #32
        0x910003e0#32, -- add x0, sp, #0  (mov x0, sp)
        0x910083ff#32, -- add sp, sp, #32
        0xd65f03c0#32  -- ret
      ]
    relocs := [] }

private def minSpChunks : List FrameChunk :=
  [.localAlloca 0 16, .pad 16]

private def minSpCfg : Arm64AtomSynthConfig :=
  { fnCc := 0, frameSize := 32, maxCalleeStack := 16, chunks := minSpChunks }

private def minSpHints : Arm64AtomHints :=
  { frameSize := 32
    maxCalleeStack := 16
    chunks := minSpChunks
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 4
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc1In1Out.argLocs
          spOff := 0
          saved := allSaved1
          retState := .inReg
          freeSlots := []
          dead := false } ] }

private def minSpFn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := [{ size := 16 }]
    blocks :=
      [ { params := [.int .w64]
          ops := [.pure (.allocaAddr 0 0) []]
          term := .ret [0] } ] }

#guard match synthArm64Atom minSpAtom testCcTable minSpCfg with
  | .ok (h, fn) => h == minSpHints && fn == minSpFn
  | .error _ => false

theorem minSpAtom_check_ok :
    checkArm64Atom minSpAtom testCcTable minSpHints minSpFn = true := by
  decide +kernel

theorem minSpAtom_ab0_ne_zero {ab : AllocaId → BitVec 64}
    (hAb : FrameChunksAbLayoutMin (32 + 16) 32 minSpChunks ab) :
    ab 0 ≠ 0#64 := by
  rcases hAb with ⟨sp0, _, hMin, rfl⟩
  have hVal : frameChunksAb sp0 32 minSpChunks 0 = sp0 + intToBv64 (-32) := by
    simp only [frameChunksAb, minSpChunks, frameChunkAllocaOffAux]
    rfl
  have hNeg : intToBv64 (-32) = -32#64 := by decide
  rw [hVal, hNeg]
  intro hZero
  have hEq : sp0 = 32#64 := by
    have h1 : sp0 + (-32#64) + 32#64 = 0#64 + 32#64 := congrArg (· + 32#64) hZero
    simpa [BitVec.add_assoc] using h1
  have hNat : sp0.toNat = 32 := by rw [hEq]; decide
  omega

theorem minSpAtom_abiLowerSoundMin
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded minSpAtom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded minSpAtom minSpHints pl) :
    Arm64AbiLowerSoundTermNoTpidrWithMin onExit (pl.atomAddr minSpAtom.id) ctx envCtx
      cc1In1Out (32 + 16) .sysv
      (FrameChunksAbLayoutMin (32 + 16) 32 minSpChunks) minSpFn := by
  have hCc : testCcTable.lookup minSpFn.cc = some cc1In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc1In1Out.preservedLocs := fun _ hl => hl
  exact arm64AtomBridge_abiLowerSoundTermNoTpidrWith_minSp_liveVeneers onExit minSpAtom pl ctx
    testCcTable cc1In1Out minSpHints minSpFn envCtx 16 (fun d => d.stackNeed)
    hCc hPres (by decide) hCode hVen minSpAtom_check_ok
    (by intro _ h; cases h) (by intro _ _ _ _ h; cases h)

theorem minSpAtom_abiCallOk_nonNull
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded minSpAtom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded minSpAtom minSpHints pl) :
    AbiCallOk onExit (pl.atomAddr minSpAtom.id) ctx
      (V4CallSpec.toAbiSpec cc1In1Out (32 + 16)
        { cc := 0
          pre := fun _ => emp
          post := fun _ rets => ⌜∃ p : BitVec 64, rets = [.int .w64 p] ∧ p ≠ 0#64⌝ }) .sysv := by
  refine abiCallOk_of_abiLowerSoundTermNoTpidrWithMin
    (minSpAtom_abiLowerSoundMin onExit pl ctx envCtx hCode hVen) ?_
  intro args ab hAb
  have hNe : ab 0 ≠ 0#64 := minSpAtom_ab0_ne_zero hAb
  change (emp ∗ allocaRes minSpFn.allocas ab) ⊢
    wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } minSpFn ab _ _ _ args
  unfold wpFnTerm wpBlockTerm
  refine sepForall_intro fun Φ => sepImp_intro (pure_sepConj_elim_right fun hStep => ?_)
  refine Entails.trans ?_ (hStep 0 args)
  dsimp only [wpBlockStep, minSpFn, arm64V4Arch, wpOps, wpOp, evalCorePureOp, wpTerm,
    envGetList, envGet, List.map_cons, List.map_nil, List.getElem?_cons_zero, List.getD_cons_zero]
  refine Entails.trans (by sep_perm : (emp ∗ allocaRes [{ size := 16 }] ab) ⊢
      (emp ∗ (allocaRes [{ size := 16 }] ab ∗ emp))) ?_
  refine sepConj_mono_right _ ?_
  have hP : ∃ p : BitVec 64, [Val.int .w64 (ab 0 + intToBv64 0)] = [Val.int .w64 p] ∧ p ≠ 0#64 :=
    ⟨ab 0, by simp [intToBv64, BitVec.add_zero], hNe⟩
  exact Entails.trans (sepConj_mono_right _ (pure_intro hP)) (bupd_intro _)

/-! ## 9. Fractional-`tpidr` (`TpidrDfrac`) Atom Bridge -/

theorem tlsDescAtom_abiLowerSoundDfrac
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (dqTp : Dfrac)
    (hCode : ctx ⊢ CodeAtomLoaded tlsDescAtom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded tlsDescAtom tlsDescHints pl)
    (hTlsSym : envCtx.symAddr 0 = pl.resolveTarget tlsDescTarget 0 &&& 0xffffffff#64) :
    Arm64AbiLowerSoundTermTpidrDfracWithMin onExit (pl.atomAddr tlsDescAtom.id) ctx envCtx
      cc1In1Out (0 + 0) .sysv dqTp
      (FrameChunksAbLayoutMin 0 (0 + 0) []) tlsDescFn := by
  have hCc : testCcTable.lookup tlsDescFn.cc = some cc1In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc1In1Out.preservedLocs := fun _ hl => hl
  refine arm64AtomBridge_abiLowerSoundTermTpidrDfracWith_minSp_liveVeneers onExit tlsDescAtom pl ctx
    testCcTable cc1In1Out tlsDescHints tlsDescFn envCtx dqTp 0 (fun d => d.stackNeed)
    hCc hPres hCode hVen tlsDescAtom_check_ok
    (by intro _ h; cases h)
    (by intro _ _ _ _ h; cases h)
    (by intro _ h; cases h)
    (fun d => d.stackNeed)
    (by intro _ h; cases h)
    (by intro _ _ _ _ _ h; cases h)
    (by intro _ h; cases h)
    ?_
  intro desc hMem
  simp only [tlsDescHints, List.mem_singleton] at hMem
  subst hMem
  simpa [tlsDescRef] using hTlsSym

theorem tlsDescAtom_abiCallOkDfrac
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (dqTp : Dfrac) (tp : BitVec 64)
    (hCode : ctx ⊢ CodeAtomLoaded tlsDescAtom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded tlsDescAtom tlsDescHints pl)
    (hTlsSym : envCtx.symAddr 0 = pl.resolveTarget tlsDescTarget 0 &&& 0xffffffff#64) :
    AbiCallOk onExit (pl.atomAddr tlsDescAtom.id) ctx
      { stackNeed := 0
        pre := fun _ => tpidrOwn dqTp tp ∗ emp
        post := fun _ rb' => tpidrOwn dqTp tp ∗
          ⌜readCallConvRets cc1In1Out rb' = [.int .w64 (tp + envCtx.symAddr 0)]⌝ } .sysv := by
  refine abiCallOk_of_abiLowerSoundTermTpidrDfracWithMin tp
    { cc := 0
      pre := fun _ => emp
      post := fun _ rets => ⌜rets = [.int .w64 (tp + envCtx.symAddr 0)]⌝ }
    (tlsDescAtom_abiLowerSoundDfrac onExit pl ctx envCtx dqTp hCode hVen hTlsSym) ?_
  intro args ab _
  change (emp ∗ allocaRes tlsDescFn.allocas ab) ⊢
    wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } tlsDescFn ab _ _ _ args
  unfold wpFnTerm wpBlockTerm
  refine sepForall_intro fun Φ => sepImp_intro (pure_sepConj_elim_right fun hStep => ?_)
  refine Entails.trans ?_ (hStep 0 args)
  dsimp only [wpBlockStep, tlsDescFn, arm64V4Arch, allocaRes, allocaResAux, wpOps, wpOp,
    evalCorePureOp, wpTerm, envGetList, envGet, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, evalBinOp]
  refine Entails.trans (sepConj_elim_left _ _) ?_
  refine Entails.trans (by sep_perm : emp ⊢ (emp ∗ (emp ∗ emp))) ?_
  refine sepConj_mono_right _ ?_
  have hRes : [Val.int .w64 (tp + (envCtx.symAddr 0 + intToBv64 0))] =
      [Val.int .w64 (tp + envCtx.symAddr 0)] := by
    simp [intToBv64, BitVec.add_zero]
  exact Entails.trans (sepConj_mono_right _ (pure_intro hRes)) (bupd_intro _)

/-! ## 10. SIMD Modified-Immediate `BIC`/`ORR` (`bic v0.4h, #0x7e`, `orr v0.4h, #0x01`) -/

private def cc1VecIn1VecOut : CallConv Arm64Loc := aapcs64CallConv 0 0 1 1 false

private def vecCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf [(0, cc1VecIn1VecOut)]

private def allSavedVec : PreservedMap Arm64Loc :=
  @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc1VecIn1VecOut

private def simdBicOrrAtom : CodeAtom :=
  { id := ⟨"widget_simd_bic_orr", 0⟩
    debugName := "widget_simd_bic_orr_4h"
    align := 4
    bytes := wordsToBytesLE
      [ 0x2f0397c0#32, -- bic v0.4h, #0x7e
        0x0f009420#32, -- orr v0.4h, #0x01
        0xd65f03c0#32  -- ret
      ]
    relocs := [] }

#guard _root_.Arm64.decode 0x2f0397c0#32 ==
  some (.simdImmShift false true 0x0#4 0x3#3 0x12#5 0x1e#5 0x00#5)

#guard _root_.Arm64.decode 0x0f009420#32 ==
  some (.simdImmShift false false 0x0#4 0x0#3 0x12#5 0x01#5 0x00#5)

private def simdBicOrrCfg : Arm64AtomSynthConfig :=
  { fnCc := 0, frameSize := 0, maxCalleeStack := 0, chunks := [] }

private def simdBicOrrHints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 3
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc1VecIn1VecOut.argLocs
          spOff := 0
          saved := allSavedVec
          retState := .inReg
          freeSlots := []
          dead := false } ] }

private def simdBicOrrFn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.v128]
          ops :=
            [ .isaRaw (SimdRawKey.modImmRmw false true 0x9#4 0x7e#8).toRawId [0],
              .isaRaw (SimdRawKey.modImmRmw false false 0x9#4 0x01#8).toRawId [0] ]
          term := .ret [0] } ] }

theorem simdBic_classify_ok :
    arm64RawClassify (.simdImmShift false true 0x0#4 0x3#3 0x12#5 0x1e#5 0x00#5) =
      some ((SimdRawKey.modImmRmw false true 0x9#4 0x7e#8).toRawId, [.v 0], [.v 0]) := rfl

theorem simdOrr_classify_ok :
    arm64RawClassify (.simdImmShift false false 0x0#4 0x0#3 0x12#5 0x01#5 0x00#5) =
      some ((SimdRawKey.modImmRmw false false 0x9#4 0x01#8).toRawId, [.v 0], [.v 0]) := rfl

theorem simdBic_table_ok :
    arm64RawTable (SimdRawKey.modImmRmw false true 0x9#4 0x7e#8).toRawId =
      some (.pureDet, .ditSafe, [.v128]) := by
  have hNone : Arm64RawId.ofRawId? (SimdRawKey.modImmRmw false true 0x9#4 0x7e#8).toRawId = none := by
    decide
  simp only [arm64RawTable, hNone, arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId]
  rfl

theorem simdBicOrrAtom_check_ok :
    checkArm64Atom simdBicOrrAtom vecCcTable simdBicOrrHints simdBicOrrFn = true := by
  decide +kernel

theorem simdBicOrr_rel_example (cfg : Arm64CallCfg) (vd : BitVec 128) :
    arm64RawRel cfg (SimdRawKey.modImmRmw false true 0x9#4 0x7e#8).toRawId
      [.v128 vd] [.v128 (evalSimdModImmRmwVal false true 0x9#4 0x7e#8 vd)] :=
  (arm64RawRel_modImmRmw cfg false true 0x9#4 0x7e#8 _ _).mpr ⟨rfl, vd, rfl, rfl⟩

theorem simdBicOrrAtom_abiLowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded simdBicOrrAtom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded simdBicOrrAtom simdBicOrrHints pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr simdBicOrrAtom.id) ctx envCtx
      cc1VecIn1VecOut 0 .sysv simdBicOrrFn := by
  have hCc : vecCcTable.lookup simdBicOrrFn.cc = some cc1VecIn1VecOut := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc1VecIn1VecOut.preservedLocs := fun _ hl => hl
  exact arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers onExit simdBicOrrAtom pl ctx
    vecCcTable cc1VecIn1VecOut simdBicOrrHints simdBicOrrFn envCtx
    hCc hPres (by decide) hCode hVen simdBicOrrAtom_check_ok
    (by intro _ _ _ _ h; cases h)

/-! ## Axiom Cone Audits -/

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64V4BridgeExtTests.0.ProofLib.Arm64.Testing.V4.Arm64V4BridgeExtTests.atomicAtom_abiLowerSound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms atomicAtom_abiLowerSound

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64V4BridgeExtTests.0.ProofLib.Arm64.Testing.V4.Arm64V4BridgeExtTests.simdFpAtom_abiLowerSound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms simdFpAtom_abiLowerSound

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64V4BridgeExtTests.0.ProofLib.Arm64.Testing.V4.Arm64V4BridgeExtTests.blrAtom_abiLowerSound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms blrAtom_abiLowerSound

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64V4BridgeExtTests.0.ProofLib.Arm64.Testing.V4.Arm64V4BridgeExtTests.tailBrAtom_abiLowerSound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms tailBrAtom_abiLowerSound

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64V4BridgeExtTests.0.ProofLib.Arm64.Testing.V4.Arm64V4BridgeExtTests.switchTableAtom_abiLowerSound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms switchTableAtom_abiLowerSound

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64V4BridgeExtTests.0.ProofLib.Arm64.Testing.V4.Arm64V4BridgeExtTests.switchStrideAtom_abiLowerSound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms switchStrideAtom_abiLowerSound

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64V4BridgeExtTests.0.ProofLib.Arm64.Testing.V4.Arm64V4BridgeExtTests.tlsDescAtom_abiLowerSound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms tlsDescAtom_abiLowerSound

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64V4BridgeExtTests.0.ProofLib.Arm64.Testing.V4.Arm64V4BridgeExtTests.minSpAtom_abiCallOk_nonNull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms minSpAtom_abiCallOk_nonNull

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64V4BridgeExtTests.0.ProofLib.Arm64.Testing.V4.Arm64V4BridgeExtTests.tlsDescAtom_abiCallOkDfrac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms tlsDescAtom_abiCallOkDfrac

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64V4BridgeExtTests.0.ProofLib.Arm64.Testing.V4.Arm64V4BridgeExtTests.simdBicOrrAtom_abiLowerSound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms simdBicOrrAtom_abiLowerSound

end ProofLib.Arm64.Testing.V4.Arm64V4BridgeExtTests
