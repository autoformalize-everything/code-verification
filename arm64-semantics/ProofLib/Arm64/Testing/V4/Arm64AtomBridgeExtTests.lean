/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64AtomBridge
public import ProofLib.Arm64.V4.Arm64AtomCps
public import ProofLib.Arm64.V4.Arm64WpSteps
public import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Arm64.V4.Arm64AtomSynth
import ProofLib.Arm64.V4.Arm64AtomCpsSynth
meta import ProofLib.Arm64.V4.Arm64AtomBridge
meta import ProofLib.Arm64.V4.Arm64AtomSynth
meta import ProofLib.Arm64.V4.Arm64AtomCps
meta import ProofLib.Arm64.V4.Arm64AtomCpsSynth

/-!
# ProofLib V4 Extended Atom-Bridge & CPS/WP Regression Tests (`Arm64AtomBridgeExtTests`)

Positive and negative (`#guard_msgs`) regression tests for extended AArch64 V4 infrastructure:
1. Scalar FP64 ops (`UCVTF d, x`, `FMUL d`, `FNEG d`, `FCSEL d`) in `.erased` mode and
   fail-closed rejection of `.fpCondSelect` and `.varTime` ops under `.traced` mode.
2. Non-zero `MOVI Vd.16B, #imm8` (`arm64MoviConst?`) and five NEON `arm64RawSimdRel_*_iff`
   characterization smoke tests.
3. Standalone non-adjacent `.adrpHi21`, `.addLo12`, and `.ldst128Lo12` relocations.
4. `.jump26` tail-call with `.localAlloca` (`tailAllocCallees` and
   `arm64AtomBridge_abiLowerSoundTermTpidrWith_tailAlloc`).
5. Indirect call `BLR` (`indCalleesExt`), indirect tail-call `BR` (`Term.tailCallInd`), and fused
   6-instruction `ADRP+ADD+LDRH+ADR+ADD(SXTH #2)+BR` jump table (`jumpTablesExt` → `Term.switch`).
6. Composable sharded Cert 1 (`checkArm64AtomHeaderFor`, `checkArm64AtomBlocksAux_append_true`,
   `checkArm64Atom_of_headerFor_and_blocksAux`) and `Arm64AtomCpsSynth` (`synthCpsAtomL2`,
   `checkCpsAtom_of_header_and_blocks`) with a dual-exit invoke, landing pad, and noreturn call.
7. SP-relative `STP Wt1, Wt2, [sp, #imm]` and `STR Dt, [sp, #imm]` (`checkSpAllocaMemInsn` +
   `synthArm64AtomL2`).
8. `Arm64WpSteps` `wp_pure_steps` O(1) pure-op reduction with zero residual `getElem?`/`Option.getD`,
   and collision-free simultaneous import of `Arm64WpSteps` and `Arm64ErasedSteps`.
9. `arm64V4Arch_logic_*` and `arm64V4ArchNoTpidr_logic_*` `@[simp]` projection bridges.
10. Sound `SVC #0` support in `NoTpidr` lowering (`checkAtomNoMrsTpidr`, `arm64V4ArchNoTpidr`,
    `arm64AtomBridge_abiLowerSoundTermNoTpidrSvc`, and framing `tpidrOwn .full` across `SVC #0`).

- **Layer / Role**: AArch64 V4 extended bridge unit tests (`prooflib-arm64`, `Role::Test`, `0 TCB`).
-/

set_option autoImplicit false

open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Arm64.V4

public section

namespace ProofLib.Arm64.Testing.V4.Arm64AtomBridgeExtTests

/-! ## Shared Synthetic Fixture Helpers -/

def wordsToBytesLE (ws : List (BitVec 32)) : List (BitVec 8) := ws.flatMap AsmCore.leBytes32

def cc1In1Out : CallConv Arm64Loc := aapcs64CallConv 1 1 0 0 false
def cc2In1Out : CallConv Arm64Loc := aapcs64CallConv 2 1 0 0 false
def cc1In2Fp1Fp : CallConv Arm64Loc := aapcs64CallConv 1 0 2 1 false
def cc0In1Fp : CallConv Arm64Loc := aapcs64CallConv 0 0 0 1 false
def cc0In1G1Fp : CallConv Arm64Loc := aapcs64CallConv 0 1 0 1 false
def cc2In1Fp1G : CallConv Arm64Loc := aapcs64CallConv 2 1 1 0 false
def cc6In1Out : CallConv Arm64Loc := aapcs64CallConv 6 1 0 0 false

def extCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf
    [ (0, cc1In1Out), (1, cc2In1Out), (2, cc1In2Fp1Fp),
      (3, cc0In1Fp), (4, cc0In1G1Fp), (5, cc2In1Fp1G), (6, cc6In1Out) ]

def allSaved (cc : CallConv Arm64Loc) : PreservedMap Arm64Loc :=
  @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc

def initLocs (cc : CallConv Arm64Loc) : LocMap Arm64Loc :=
  @LocMap.ofParams Arm64Loc arm64LocDecEq cc.argLocs

def singleBlockHint (cc : CallConv Arm64Loc) (insnsLen : Nat)
    (freeSlots : List Int := []) : Arm64AtomBlockHint :=
  { off := 0, insnsLen := insnsLen, entryLocs := initLocs cc, spOff := 0,
    saved := allSaved cc, retState := .inReg, freeSlots := freeSlots, dead := false }

/-! ## 1. Scalar FP64 Ops (`UCVTF`, `FMUL`, `FNEG`, `FCSEL`) & `.traced` Fail-Closed -/

def fp64Atom : CodeAtom :=
  { id := ⟨"widget_fp64", 0⟩, debugName := "widget_fp64_ops", align := 4
    bytes := wordsToBytesLE
      [ 0x9e630000#32, 0x1e610800#32, 0x1e614000#32, -- ucvtf d0,x0; fmul d0,d0,d1; fneg d0,d0
        0xf100001f#32, 0x1e610c00#32, 0xd65f03c0#32 ] -- cmp x0,#0; fcsel d0,d0,d1,eq; ret
    relocs := [] }

private def fp64Cfg : Arm64AtomSynthConfig :=
  { fnCc := 2, frameSize := 0, maxCalleeStack := 0, chunks := [] }

def fp64Hints : Arm64AtomHints :=
  { frameSize := 0, maxCalleeStack := 0, chunks := [], spills := [], callees := []
    blocks := [singleBlockHint cc1In2Fp1Fp 6] }

def fp64L1Fn : V4Fn :=
  { cc := 2, entry := 0, allocas := []
    blocks :=
      [ { params := [.int .w64, .v128, .v128]
          ops :=
            [ .isaRaw 287 [2], .isaRaw 289 [0, 1], .isaRaw 281 [0],
              .pure (.const .w64 0#64) [], .pure (.bin .sub .w64) [6, 0],
              .pure (.const .w64 0#64) [], .pure (.cmp .slt .w64) [1, 0],
              .pure (.cmp .eq .w64) [2, 1], .pure (.cmp .uge .w64) [10, 4],
              .pure (.ovf .subS .w64) [11, 5], .pure (.select .v128) [2, 7, 10],
              .pure (.const128 0#128) [], .pure (.insertLane128 64 64) [1, 0] ]
          term := .ret [0] } ] }

#guard match synthArm64AtomL2 fp64Atom extCcTable fp64Cfg with
  | .ok (h, l1, l2) =>
      h == fp64Hints && checkArm64Atom fp64Atom extCcTable h l1 &&
      checkRaise .erased l1 L2Hints.default l2
  | .error _ => false

def fp64TracedState : Arm64StepState :=
  { locMap :=
      [ (Arm64Loc.x0, 0), (Arm64Loc.v0, 1), (Arm64Loc.v1, 2),
        (.flagN, 3), (.flagZ, 4), (.flagC, 5), (.flagV, 6) ]
    spOffset := 0, savedMap := allSaved cc1In2Fp1Fp, retState := .inReg }

def fcselOps : List Op :=
  [ .pure (.select .v128) [4, 1, 2], .pure (.const128 0#128) [], .pure (.insertLane128 64 64) [1, 0] ]

theorem fp64Atom_check_ok :
    checkArm64Atom fp64Atom extCcTable fp64Hints fp64L1Fn = true ∧
    checkRaise .erased fp64L1Fn L2Hints.default (raiseFn .erased fp64L1Fn L2Hints.default) = true := by
  decide +kernel

theorem fp64_erased_accepts_fcsel_and_varTime :
    (checkArm64FlagsInsn .erased cc1In2Fp1Fp (.fpCondSelect 0b01#2 1 0b0000#4 0 0)
        fp64TracedState fcselOps).isSome = true ∧
    (checkArm64AluInsn .erased cc1In2Fp1Fp (.fpDataProc2 0b01#2 1 0b0000#4 0 0)
        fp64TracedState [.isaRaw 289 [1, 2]]).isSome = true := by
  decide +kernel

/-- Negative `.traced` fail-closed check: `.fpCondSelect` and `.varTime` FP64 ops return `none`. -/
theorem fp64_traced_rejects_fcsel_and_varTime :
    (checkArm64FlagsInsn .traced cc1In2Fp1Fp (.fpCondSelect 0b01#2 1 0b0000#4 0 0)
        fp64TracedState fcselOps).isSome = false ∧
    (checkArm64AluInsn .traced cc1In2Fp1Fp (.fpDataProc2 0b01#2 1 0b0000#4 0 0)
        fp64TracedState [.isaRaw 289 [1, 2]]).isSome = false ∧
    (checkArm64AluInsn .traced cc1In2Fp1Fp (.fpDataProc1 0b01#2 0b000010#6 0 0)
        fp64TracedState [.isaRaw 281 [1]]).isSome = false ∧
    (checkArm64AluInsn .traced cc1In2Fp1Fp (.fmovGprVec true 0b01#2 0b00#2 0b011#3 0#5 0)
        fp64TracedState [.isaRaw 287 [0]]).isSome = false := by
  decide +kernel

/--
error: Tactic `decide` proved that the proposition
  (checkArm64FlagsInsn LeakModel.traced cc1In2Fp1Fp (Arm64.Instr.fpCondSelect (1#2) 1 (0#4) 0 0) fp64TracedState
        fcselOps).isSome =
    true
is false
-/
#guard_msgs in
private example :
    (checkArm64FlagsInsn .traced cc1In2Fp1Fp (.fpCondSelect 0b01#2 1 0b0000#4 0 0)
      fp64TracedState fcselOps).isSome = true := by
  decide

/--
error: Tactic `decide` proved that the proposition
  (checkArm64AluInsn LeakModel.traced cc1In2Fp1Fp (Arm64.Instr.fpDataProc2 (1#2) 1 (0#4) 0 0) fp64TracedState
        [Op.isaRaw 289 [1, 2]]).isSome =
    true
is false
-/
#guard_msgs in
private example :
    (checkArm64AluInsn .traced cc1In2Fp1Fp (.fpDataProc2 0b01#2 1 0b0000#4 0 0)
      fp64TracedState [.isaRaw 289 [1, 2]]).isSome = true := by
  decide

/-! ## 2. Non-Zero `MOVI Vd.16B, #imm8` & Five NEON `arm64RawSimdRel_*_iff` Smoke Tests -/

def moviAtom : CodeAtom :=
  { id := ⟨"widget_movi", 0⟩, debugName := "widget_movi_16b", align := 4
    bytes := wordsToBytesLE [ 0x4f01e540#32, 0xd65f03c0#32 ], relocs := [] } -- movi v0.16b,#0x2a; ret

private def moviCfg : Arm64AtomSynthConfig :=
  { fnCc := 3, frameSize := 0, maxCalleeStack := 0, chunks := [] }

def moviHints : Arm64AtomHints :=
  { frameSize := 0, maxCalleeStack := 0, chunks := [], spills := [], callees := []
    blocks := [singleBlockHint cc0In1Fp 2] }

def moviL1Fn : V4Fn :=
  { cc := 3, entry := 0, allocas := []
    blocks := [{ params := [], ops := [.pure (.const128 0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a#128) []], term := .ret [0] }] }

#guard match synthArm64AtomL2 moviAtom extCcTable moviCfg with
  | .ok (h, l1, l2) => h == moviHints && l1 == moviL1Fn && l2 == raiseFn .erased moviL1Fn L2Hints.default
  | .error _ => false

theorem moviConst_16b_nonzero :
    arm64MoviConst? true false 0#4 0b001#3 0x1c#5 0b01010#5 =
      some 0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a#128 ∧
    checkArm64Atom moviAtom extCcTable moviHints moviL1Fn = true := by
  decide +kernel

theorem neon_five_iff_smoke (vn vm idxV : BitVec 128) :
    (∀ res, evalSimdThreeSameVal true false 0#2 0b10000#5 0#128 vn vm = some res →
      arm64RawSimdRel (SimdRawKey.threeSame true false 0#2 0b10000#5).toRawId
        [.v128 vn, .v128 vm] [.v128 res]) ∧
    (∀ res, evalSimdTwoRegMiscVal true false 0#2 0b00000#5 0#128 vn = some res →
      arm64RawSimdRel (SimdRawKey.twoRegMisc true false 0#2 0b00000#5).toRawId
        [.v128 vn] [.v128 res]) ∧
    arm64RawSimdRel (SimdRawKey.ext true 1#4).toRawId
      [.v128 vn, .v128 vm] [.v128 (evalSimdExtVal true 1#4 vn vm)] ∧
    arm64RawSimdRel (SimdRawKey.tbl true 0#2 false).toRawId
      [.v128 vn, .v128 idxV]
      [.v128 (AtomSep.evalSimdTblVal true 0#2 false vn 0#128 0#128 0#128 idxV 0#128)] ∧
    (∀ res, evalSimdImmShiftVal true false 0b0001#4 0b001#3 0b01010#5 0#128 vn = some res →
      arm64RawSimdRel (SimdRawKey.immShift true false 0b0001#4 0b001#3 0b01010#5).toRawId
        [.v128 vn] [.v128 res]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro res hRes
    exact (arm64RawSimdRel_simdThreeSame_iff true false 0#2 0b10000#5 _ _).mpr
      ⟨by decide, by exact ⟨vn, vm, res, rfl, hRes, rfl⟩⟩
  · intro res hRes
    exact (arm64RawSimdRel_simdTwoRegMisc_iff true false 0#2 0b00000#5 _ _).mpr
      ⟨by decide, by exact ⟨vn, res, rfl, hRes, rfl⟩⟩
  · exact (arm64RawSimdRel_simdExt_iff true 1#4 _ _).mpr ⟨by decide, vn, vm, rfl, rfl⟩
  · exact (arm64RawSimdRel_simdTbl_iff true 0#2 false _ _).mpr ⟨vn, idxV, rfl, rfl⟩
  · intro res hRes
    exact (arm64RawSimdRel_simdImmShift_iff true false 0b0001#4 0b001#3 0b01010#5 _ _).mpr
      ⟨by decide, by exact ⟨vn, res, rfl, hRes, rfl⟩⟩

/-! ## 3. Standalone Non-Adjacent `.adrpHi21`, `.addLo12`, and `.ldst128Lo12` Relocations -/

def standaloneRelocAtom : CodeAtom :=
  { id := ⟨"widget_lo12", 0⟩, debugName := "widget_standalone_relocs", align := 4
    bytes := wordsToBytesLE
      [ 0x90000001#32, 0xd503201f#32, 0x91000020#32, -- adrp x1,kConst; nop; add x0,x1,#0
        0x3dc00020#32, 0xd65f03c0#32 ] -- ldr q0,[x1,#0]; ret
    relocs :=
      [ { offset := 0,  kind := .adrpHi21,    target := .sym "kConst" false, addend := 0 },
        { offset := 8,  kind := .addLo12,     target := .sym "kConst" false, addend := 0 },
        { offset := 12, kind := .ldst128Lo12, target := .sym "kConst" false, addend := 0 } ] }

private def standaloneRelocCfg : Arm64AtomSynthConfig :=
  { fnCc := 4, frameSize := 0, maxCalleeStack := 0, chunks := []
    dataRefs := [{ sym := 0, target := .sym "kConst" false, addend := 0 }] }

def standaloneRelocHints : Arm64AtomHints :=
  { frameSize := 0, maxCalleeStack := 0, chunks := [], spills := [], callees := []
    blocks := [singleBlockHint cc0In1G1Fp 5]
    dataRefs := [{ sym := 0, target := .sym "kConst" false, addend := 0 }] }

def standaloneRelocL1Fn : V4Fn :=
  { cc := 4, entry := 0, allocas := []
    blocks :=
      [ { params := []
          ops :=
            [ .pure (.symAddr 0 0) [], .pure (.const .w64 (~~~0xfff#64)) [], .pure (.bin .and .w64) [1, 0],
              .pure (.symAddr 0 0) [], .pure (.const .w64 0xfff#64) [], .pure (.bin .and .w64) [1, 0],
              .pure (.bin .add .w64) [3, 0],
              .pure (.symAddr 0 0) [], .pure (.const .w64 0xfff#64) [], .pure (.bin .and .w64) [1, 0],
              .pure (.bin .add .w64) [7, 0], .load .w128 0 ]
          term := .ret [5, 0] } ] }

#guard match synthArm64AtomL2 standaloneRelocAtom extCcTable standaloneRelocCfg with
  | .ok (h, l1, l2) =>
      h == standaloneRelocHints && l1 == standaloneRelocL1Fn &&
      l2 == raiseFn .erased standaloneRelocL1Fn L2Hints.default
  | .error _ => false

theorem standaloneReloc_check_ok :
    checkArm64Atom standaloneRelocAtom extCcTable standaloneRelocHints standaloneRelocL1Fn = true ∧
    checkRaise .erased standaloneRelocL1Fn L2Hints.default
      (raiseFn .erased standaloneRelocL1Fn L2Hints.default) = true ∧
    checkArm64Atom standaloneRelocAtom extCcTable
      { standaloneRelocHints with dataRefs := [] } standaloneRelocL1Fn = false := by
  decide +kernel

/-! ## 4. `.jump26` Tail-Call With `.localAlloca` (`tailAllocCallees`) -/

def tailAllocAtom : CodeAtom :=
  { id := ⟨"widget_tail_alloc", 0⟩, debugName := "widget_tail_alloc", align := 4
    bytes := wordsToBytesLE
      [ 0xd10043ff#32, 0xf90003e0#32, 0x910043ff#32, 0x14000000#32 ] -- sub sp,#16; str x0,[sp]; add sp,#16; b tail_helper
    relocs :=
      [ { offset := 12, kind := .jump26, target := .sym "tail_helper" false, addend := 0 } ] }

def tailAllocDesc : Arm64AtomCalleeDesc :=
  { sym := 0, target := .sym "tail_helper" false, addend := 0, ccId := 0, stackNeed := 16, flavor := .sysv }

private def tailAllocCfg : Arm64AtomSynthConfig :=
  { fnCc := 0, frameSize := 16, maxCalleeStack := 16, chunks := [.localAlloca 0 16]
    tailAllocCallees := [tailAllocDesc] }

def tailAllocHints : Arm64AtomHints :=
  { frameSize := 16, maxCalleeStack := 16, chunks := [.localAlloca 0 16], spills := [], callees := []
    blocks := [singleBlockHint cc1In1Out 4], tailAllocCallees := [tailAllocDesc] }

def tailAllocL1Fn : V4Fn :=
  { cc := 0, entry := 0, allocas := [{ size := 16, align := 8 }]
    blocks := [{ params := [.int .w64], ops := [.pure (.allocaAddr 0 0) [], .store .w64 0 1], term := .tailCall 0 0 [1] }] }

#guard match synthArm64AtomL2 tailAllocAtom extCcTable tailAllocCfg with
  | .ok (h, l1, l2) =>
      h == tailAllocHints && l1 == tailAllocL1Fn && l2 == raiseFn .erased tailAllocL1Fn L2Hints.default
  | .error _ => false

theorem tailAllocAtom_check_ok :
    checkArm64Atom tailAllocAtom extCcTable tailAllocHints tailAllocL1Fn = true := by
  decide +kernel

/-- Negative check: moving the `.localAlloca` tail callee into `callees` fails Cert 1. -/
theorem tailAllocAtom_wrong_pool_fails :
    checkArm64Atom tailAllocAtom extCcTable
      { tailAllocHints with callees := [tailAllocDesc], tailAllocCallees := [] } tailAllocL1Fn = false := by
  decide +kernel

theorem tailAllocAtom_abiLowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded tailAllocAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded tailAllocAtom pl)
    (hTail : ∀ (ab : AllocaId → BitVec 64) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout 16 [.localAlloca 0 16] ab →
      callConvToCallSig? cc1In1Out 16 .sysv = some sig →
      (envCtx ab).calls 0 0 spec →
      pl.isUndefWeakTarget (.sym "tail_helper" false) = false ∧
      ∃ calleeSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes tailAllocL1Fn.allocas ab ∗ calleeSpec.pre args)) ∧
        (∀ args rets, calleeSpec.post args rets ⊢ spec.post args rets) ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym "tail_helper" false) 0)
          (V4CallSpec.toCallSpec sig calleeSpec))) :
    Arm64AbiLowerSoundTermTpidrWithEnv onExit (pl.atomAddr tailAllocAtom.id) ctx envCtx
      cc1In1Out 32 .sysv (FrameChunksAbLayout 16 [.localAlloca 0 16]) tailAllocL1Fn := by
  have hCc : extCcTable.lookup tailAllocL1Fn.cc = some cc1In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc1In1Out.preservedLocs := fun _ hl => hl
  refine arm64AtomBridge_abiLowerSoundTermTpidrWith_tailAlloc onExit tailAllocAtom pl ctx
    extCcTable cc1In1Out tailAllocHints tailAllocL1Fn envCtx 16 (fun d => d.stackNeed)
    (tailAllocStack := fun d => d.stackNeed)
    (hcc := hCc) (hPres := hPres) (hCode := hCode) (hVen := hVen) (hChk := tailAllocAtom_check_ok)
    (hStackLe := by intro _ h; cases h)
    (hTailAllocStackLe := by
      intro d hd; simp only [tailAllocHints, List.mem_singleton] at hd; subst hd; decide)
    (hCalls := by intro _ _ _ _ _ _ h; cases h)
    (hTailAllocCalls := by
      intro ab desc calleeCc sig spec hLay hMem hCalleeCc hSig hCall
      simp only [tailAllocHints, List.mem_singleton] at hMem; subst hMem
      dsimp only [tailAllocDesc] at hCalleeCc hSig hCall
      have hCcEq : calleeCc = cc1In1Out := by
        have hLk : extCcTable.lookup 0 = some cc1In1Out := rfl
        rw [hLk] at hCalleeCc; exact Option.some.inj hCalleeCc.symm
      subst hCcEq; exact hTail ab sig spec hLay hSig hCall)

/-! ## 5. Indirect `BLR`, Tail `BR` (`Term.tailCallInd`), & Fused 6-Insn Jump Table (`Term.switch`) -/

def blrAtom : CodeAtom :=
  { id := ⟨"widget_blr", 0⟩, debugName := "widget_blr", align := 4
    bytes := wordsToBytesLE [ 0xa9bf7bfd#32, 0xd63f0020#32, 0xa8c17bfd#32, 0xd65f03c0#32 ]
    relocs := [] }

private def blrCfg : Arm64AtomSynthConfig :=
  { fnCc := 1, frameSize := 16, maxCalleeStack := 16, chunks := [.saved, .saved]
    indCalleesExt := [{ off := 4, ccId := 0, stackNeed := 0, flavor := .sysv }] }

def blrHints : Arm64AtomHints :=
  { frameSize := 16, maxCalleeStack := 16, chunks := [.saved, .saved], spills := [], callees := []
    blocks := [singleBlockHint cc2In1Out 4 [-16, -8]]
    indCalleesExt := [{ off := 4, ccId := 0, stackNeed := 0, flavor := .sysv }] }

def blrL1Fn : V4Fn :=
  { cc := 1, entry := 0, allocas := []
    blocks := [{ params := [.int .w64, .int .w64], ops := [.callInd 0 0 [1]], term := .ret [0] }] }

def tailBrAtom : CodeAtom :=
  { id := ⟨"widget_tail_br", 0⟩, debugName := "widget_tail_br", align := 4
    bytes := wordsToBytesLE [ 0xd61f0020#32 ], relocs := [] } -- br x1

private def tailBrCfg : Arm64AtomSynthConfig :=
  { fnCc := 1, frameSize := 0, maxCalleeStack := 0, chunks := []
    indCalleesExt := [{ off := 0, ccId := 0, stackNeed := 0, flavor := .sysv }] }

def tailBrHints : Arm64AtomHints :=
  { frameSize := 0, maxCalleeStack := 0, chunks := [], spills := [], callees := []
    blocks := [singleBlockHint cc2In1Out 1]
    indCalleesExt := [{ off := 0, ccId := 0, stackNeed := 0, flavor := .sysv }] }

def tailBrL1Fn : V4Fn :=
  { cc := 1, entry := 0, allocas := []
    blocks := [{ params := [.int .w64, .int .w64], ops := [], term := .tailCallInd 0 0 [1] }] }

def jtAtom : CodeAtom :=
  { id := ⟨"widget_jt", 0⟩, debugName := "widget_jump_table", align := 4
    bytes := wordsToBytesLE
      [ 0x90000001#32, 0x91000021#32, 0x78605822#32, -- adrp x1,kJmpTbl; add x1,x1,#0; ldrh w2,[x1,w0,uxtw #1]
        0x10000063#32, 0x8b22a863#32, 0xd61f0060#32, -- adr x3,#12; add x3,x3,w2,sxth #2; br x3
        0xd2800140#32, 0xd65f03c0#32,                -- off 24: movz x0,#10; ret
        0xd2800280#32, 0xd65f03c0#32 ]               -- off 32: movz x0,#20; ret
    relocs :=
      [ { offset := 0, kind := .adrpHi21, target := .sym "kJmpTbl" false, addend := 0 },
        { offset := 4, kind := .addLo12,  target := .sym "kJmpTbl" false, addend := 0 } ] }

private def jtCfg : Arm64AtomSynthConfig :=
  { fnCc := 0, frameSize := 0, maxCalleeStack := 0, chunks := []
    dataRefs := [{ sym := 0, target := .sym "kJmpTbl" false, addend := 0 }]
    jumpTablesExt := [{ off := 0, tblSym := 0, tblAddend := 0, entries := [0#16, 2#16], arms := [1, 2] }] }

def jtHints : Arm64AtomHints :=
  { frameSize := 0, maxCalleeStack := 0, chunks := [], spills := [], callees := []
    blocks :=
      [ singleBlockHint cc1In1Out 6,
        { off := 24, insnsLen := 2, entryLocs := [], spOff := 0, saved := allSaved cc1In1Out,
          retState := .inReg, freeSlots := [], dead := false },
        { off := 32, insnsLen := 2, entryLocs := [], spOff := 0, saved := allSaved cc1In1Out,
          retState := .inReg, freeSlots := [], dead := false } ]
    dataRefs := [{ sym := 0, target := .sym "kJmpTbl" false, addend := 0 }]
    jumpTablesExt := [{ off := 0, tblSym := 0, tblAddend := 0, entries := [0#16, 2#16], arms := [1, 2] }] }

def jtL1Fn : V4Fn :=
  { cc := 0, entry := 0, allocas := []
    blocks :=
      [ { params := [.int .w64], ops := [], term := .switch 0 [(1, []), (2, [])] none },
        { params := [], ops := [.pure (.const .w64 10#64) []], term := .ret [0] },
        { params := [], ops := [.pure (.const .w64 20#64) []], term := .ret [0] } ] }

#guard match synthArm64AtomL2 blrAtom extCcTable blrCfg with
  | .ok (h, l1, l2) => h == blrHints && l1 == blrL1Fn && l2 == raiseFn .erased blrL1Fn L2Hints.default
  | .error _ => false
#guard match synthArm64AtomL2 tailBrAtom extCcTable tailBrCfg with
  | .ok (h, l1, l2) => h == tailBrHints && l1 == tailBrL1Fn && l2 == raiseFn .erased tailBrL1Fn L2Hints.default
  | .error _ => false
#guard match synthArm64AtomL2 jtAtom extCcTable jtCfg with
  | .ok (h, l1, l2) => h == jtHints && l1 == jtL1Fn && l2 == raiseFn .erased jtL1Fn L2Hints.default
  | .error _ => false

theorem blr_tailBr_jt_check_ok :
    checkArm64Atom blrAtom extCcTable blrHints blrL1Fn = true ∧
    checkArm64Atom tailBrAtom extCcTable tailBrHints tailBrL1Fn = true ∧
    checkArm64Atom jtAtom extCcTable jtHints jtL1Fn = true ∧
    checkArm64Atom jtAtom extCcTable { jtHints with jumpTablesExt := [] } jtL1Fn = false := by
  decide +kernel

/-! ## 6. Composable Sharded Cert 1 & `Arm64AtomCpsSynth` (Invoke + Landing Pad + Noreturn) -/

def savedX29Spilled (cc : CallConv Arm64Loc) : PreservedMap Arm64Loc :=
  (allSaved cc).map fun p => if arm64LocEq p.1 Arm64Loc.x29 then (p.1, .spilled (-16) .w64) else p

def cpsAtom : CodeAtom :=
  { id := ⟨"widget_cps", 0⟩, debugName := "widget_cps_invoke", align := 4
    bytes := wordsToBytesLE
      [ 0xa9bf7bfd#32, 0x94000000#32, -- stp x29,x30,[sp,#-16]!; bl widget_may_throw (lpOff = 16)
        0xa8c17bfd#32, 0xd65f03c0#32, -- off 8: ldp x29,x30,[sp],#16; ret
        0x94000000#32 ]               -- off 16: bl widget_resume_unwind (noreturn)
    relocs :=
      [ { offset := 4,  kind := .call26, target := .sym "widget_may_throw" false, addend := 0 },
        { offset := 16, kind := .call26, target := .sym "widget_resume_unwind" false, addend := 0 } ] }

private def cpsCfg : CpsAtomSynthConfig :=
  { fnCc := 0, frameSize := 16, maxCalleeStack := 16, chunks := [.saved, .saved]
    invokes := [{ off := 4, lpOff := 16, sym := 0, target := .sym "widget_may_throw" false, ccId := 0, argLocs := [.x0] }]
    cpsCalls := [{ off := 16, sym := 1, target := .sym "widget_resume_unwind" false, ccId := 0, argLocs := [.x0] }] }

def cpsHints : CpsAtomHints :=
  { entryOff := 0, entryArgLocs := [.x0], entrySpOff := 0, entrySaved := allSaved cc1In1Out
    entryRetState := .inReg, frameSize := 16, maxCalleeStack := 16, chunks := [.saved, .saved]
    invokes :=
      [ { off := 4, lpOff := 16, sym := 0, target := .sym "widget_may_throw" false, addend := 0,
          ccId := 0, argLocs := [.x0], spOff := -16, saved := savedX29Spilled cc1In1Out,
          retState := .spilled (-8) .w64, freeSlots := [] } ]
    cpsCalls :=
      [ { off := 16, sym := 1, target := .sym "widget_resume_unwind" false, addend := 0,
          ccId := 0, argLocs := [.x0], spOff := -16, saved := savedX29Spilled cc1In1Out,
          retState := .spilled (-8) .w64, freeSlots := [] } ]
    blocks :=
      [ singleBlockHint cc1In1Out 2 [-16, -8],
        { off := 8, insnsLen := 2, entryLocs := [(Arm64Loc.x0, 0)], spOff := -16,
          saved := savedX29Spilled cc1In1Out, retState := .spilled (-8) .w64, freeSlots := [], dead := false },
        { off := 16, insnsLen := 1, entryLocs := [(Arm64Loc.x0, 0)], spOff := -16,
          saved := savedX29Spilled cc1In1Out, retState := .spilled (-8) .w64, freeSlots := [], dead := false } ] }

def cpsL1Fn : V4Fn :=
  { cc := 0, entry := 0, allocas := []
    blocks :=
      [ { params := [.int .w64], ops := [.call 0 0 [0]], term := .condBr 2 2 [1] 1 [1] },
        { params := [.int .w64], ops := [], term := .ret [0] },
        { params := [.int .w64], ops := [], term := .tailCall 1 0 [0] } ] }

#guard match synthCpsAtomL2 cpsAtom extCcTable cpsCfg with
  | .ok (h, l1, l2) => h == cpsHints && l1 == cpsL1Fn && l2 == raiseFn .erased cpsL1Fn L2Hints.default
  | .error _ => false

/-- Composable sharded Cert 1 on `jtAtom`: prove header and two block shards separately, then
    assemble `checkArm64Atom` without monolithic `decide +kernel`. -/
theorem jtAtom_sharded_cert1 :
    checkArm64Atom jtAtom extCcTable jtHints jtL1Fn = true := by
  have hCc : extCcTable.lookup jtL1Fn.cc = some cc1In1Out := rfl
  have hHdr : checkArm64AtomHeaderFor jtAtom cc1In1Out jtHints jtL1Fn = true := by decide +kernel
  have hShard0 :
      checkArm64AtomBlocksAux jtAtom extCcTable cc1In1Out jtHints
        (mcfgOfBase 0#64 jtL1Fn.entry jtHints.blocks)
        (frameChunksInitSlots (-(jtHints.frameSize : Int)) jtHints.chunks)
        (jtHints.blocks.take 1) (jtL1Fn.blocks.take 1) = true := by decide +kernel
  have hShard1 :
      checkArm64AtomBlocksAux jtAtom extCcTable cc1In1Out jtHints
        (mcfgOfBase 0#64 jtL1Fn.entry jtHints.blocks)
        (frameChunksInitSlots (-(jtHints.frameSize : Int)) jtHints.chunks)
        (jtHints.blocks.drop 1) (jtL1Fn.blocks.drop 1) = true := by decide +kernel
  have hBlks := checkArm64AtomBlocksAux_append_true jtAtom extCcTable cc1In1Out jtHints
    (mcfgOfBase 0#64 jtL1Fn.entry jtHints.blocks)
    (frameChunksInitSlots (-(jtHints.frameSize : Int)) jtHints.chunks) hShard0 hShard1
  rw [List.take_append_drop, List.take_append_drop] at hBlks
  exact checkArm64Atom_of_headerFor_and_blocksAux jtAtom extCcTable cc1In1Out jtHints jtL1Fn hCc hHdr hBlks

/-- Composable sharded CPS Cert 1 + Cert 2 on dual-exit invoke + landing pad + noreturn call. -/
theorem cpsAtom_sharded_cert1_and_cert2 :
    checkCpsAtom cpsAtom extCcTable cc1In1Out cpsHints cpsL1Fn = true ∧
    checkRaise .erased cpsL1Fn L2Hints.default (raiseFn .erased cpsL1Fn L2Hints.default) = true := by
  have hHdr : checkCpsAtomHeader cpsAtom extCcTable cc1In1Out cpsHints cpsL1Fn = true := by decide +kernel
  have hShard0 :
      checkCpsBlocksAux cpsAtom extCcTable cc1In1Out cpsHints
        (mcfgOfBase 0#64 cpsL1Fn.entry cpsHints.blocks)
        (frameChunksInitSlots (-(cpsHints.frameSize : Int)) cpsHints.chunks)
        (cpsHints.blocks.take 1) (cpsL1Fn.blocks.take 1) = true := by decide +kernel
  have hShard1 :
      checkCpsBlocksAux cpsAtom extCcTable cc1In1Out cpsHints
        (mcfgOfBase 0#64 cpsL1Fn.entry cpsHints.blocks)
        (frameChunksInitSlots (-(cpsHints.frameSize : Int)) cpsHints.chunks)
        (cpsHints.blocks.drop 1) (cpsL1Fn.blocks.drop 1) = true := by decide +kernel
  have hBlks := checkCpsBlocksAux_append cpsAtom extCcTable cc1In1Out cpsHints
    (mcfgOfBase 0#64 cpsL1Fn.entry cpsHints.blocks)
    (frameChunksInitSlots (-(cpsHints.frameSize : Int)) cpsHints.chunks)
    (cpsHints.blocks.take 1) (cpsHints.blocks.drop 1)
    (cpsL1Fn.blocks.take 1) (cpsL1Fn.blocks.drop 1) hShard0 hShard1
  rw [List.take_append_drop, List.take_append_drop] at hBlks
  exact ⟨checkCpsAtom_of_header_and_blocks cpsAtom extCcTable cc1In1Out cpsHints cpsL1Fn hHdr hBlks,
         by decide +kernel⟩

/-! ## 7. SP-Relative `STP Wt1, Wt2, [sp, #imm]` & `STR Dt, [sp, #imm]` (`checkSpAllocaMemInsn`) -/

def spAllocaAtom : CodeAtom :=
  { id := ⟨"widget_sp_alloca", 0⟩, debugName := "widget_sp_alloca_mem", align := 4
    bytes := wordsToBytesLE
      [ 0xd10043ff#32, 0x290007e0#32, 0xfd0007e0#32, -- sub sp,#16; stp w0,w1,[sp,#0]; str d0,[sp,#8]
        0x910043ff#32, 0xd65f03c0#32 ]               -- add sp,#16; ret
    relocs := [] }

private def spAllocaCfg : Arm64AtomSynthConfig :=
  { fnCc := 5, frameSize := 16, maxCalleeStack := 0, chunks := [.localAlloca 0 16] }

def spAllocaHints : Arm64AtomHints :=
  { frameSize := 16, maxCalleeStack := 0, chunks := [.localAlloca 0 16], spills := [], callees := []
    blocks := [singleBlockHint cc2In1Fp1G 5] }

def spAllocaL1Fn : V4Fn :=
  { cc := 5, entry := 0, allocas := [{ size := 16, align := 8 }]
    blocks :=
      [ { params := [.int .w64, .int .w64, .v128]
          ops :=
            [ .pure (.allocaAddr 0 0) [], .pure (.trunc .w64 .w32) [3],
              .pure (.trunc .w64 .w32) [3], .store .w32 2 1,
              .pure (.const .w64 4#64) [], .pure (.bin .add .w64) [3, 0],
              .store .w32 0 2,
              .pure (.allocaAddr 0 8) [], .isaRaw 0x107 [6], .store .w64 1 0 ]
          term := .ret [9] } ] }

#guard match synthArm64AtomL2 spAllocaAtom extCcTable spAllocaCfg with
  | .ok (h, l1, l2) =>
      h == spAllocaHints && l1 == spAllocaL1Fn && l2 == raiseFn .erased spAllocaL1Fn L2Hints.default
  | .error _ => false

def spAllocaStepState : Arm64StepState :=
  { locMap := [(Arm64Loc.x0, 0), (Arm64Loc.x1, 1), (Arm64Loc.v0, 2)]
    spOffset := -16, savedMap := allSaved cc2In1Fp1G, retState := .inReg }

theorem spAlloca_check_ok :
    (checkSpAllocaMemInsn cc2In1Fp1G (-16) (.stp .W32 .x0 .x1 (.Offset .sp 0#64))
      spAllocaStepState
      [ .pure (.allocaAddr 0 0) [], .pure (.trunc .w64 .w32) [1], .store .w32 1 0,
        .pure (.const .w64 4#64) [], .pure (.bin .add .w64) [2, 0],
        .pure (.trunc .w64 .w32) [5], .store .w32 1 0 ]).isSome = true ∧
    (checkSpAllocaMemInsn cc2In1Fp1G (-16) (.strSimd .D64 0 (.Offset .sp 8#64))
      spAllocaStepState
      [ .pure (.allocaAddr 0 8) [], .isaRaw 0x107 [3], .store .w64 1 0 ]).isSome = true ∧
    checkArm64Atom spAllocaAtom extCcTable spAllocaHints spAllocaL1Fn = true ∧
    checkRaise .erased spAllocaL1Fn L2Hints.default
      (raiseFn .erased spAllocaL1Fn L2Hints.default) = true := by
  decide +kernel

def spScalarFpAtom : CodeAtom :=
  { id := ⟨"widget_sp_scalar_fp", 0⟩, debugName := "widget_sp_scalar_fp_mem", align := 4
    bytes := wordsToBytesLE
      [ 0xd10103ff#32, -- sub sp, sp, #0x40
        0xbd002be0#32, -- str s0, [sp, #0x28]
        0xbd402be0#32, -- ldr s0, [sp, #0x28]
        0x3d0083e0#32, -- str b0, [sp, #0x20]
        0x3d4083e1#32, -- ldr b1, [sp, #0x20]
        0x7d0047e0#32, -- str h0, [sp, #0x22]
        0x7d4047e1#32, -- ldr h1, [sp, #0x22]
        0xfd001be0#32, -- str d0, [sp, #0x30]
        0xfd401be1#32, -- ldr d1, [sp, #0x30]
        0x3d8003e0#32, -- str q0, [sp, #0x00]
        0x3dc003e1#32, -- ldr q1, [sp, #0x00]
        0x2d0207e0#32, -- stp s0, s1, [sp, #0x10]
        0x2d4207e0#32, -- ldp s0, s1, [sp, #0x10]
        0x6d0107e0#32, -- stp d0, d1, [sp, #0x10]
        0x6d4107e0#32, -- ldp d0, d1, [sp, #0x10]
        0x910103ff#32, -- add sp, sp, #0x40
        0xd65f03c0#32 ] -- ret
    relocs := [] }

private def spScalarFpCfg : Arm64AtomSynthConfig :=
  { fnCc := 2, frameSize := 64, maxCalleeStack := 0, chunks := [.localAlloca 0 64] }

def spScalarFpHints : Arm64AtomHints :=
  { frameSize := 64, maxCalleeStack := 0, chunks := [.localAlloca 0 64], spills := [], callees := []
    blocks := [singleBlockHint cc1In2Fp1Fp 17] }

def spScalarFpL1Fn : V4Fn :=
  { cc := 2, entry := 0, allocas := [{ size := 64, align := 8 }]
    blocks :=
      [ { params := [.int .w64, .v128, .v128]
          ops :=
            [ .pure (.allocaAddr 0 40) [], .isaRaw 0x106 [2], .store .w32 1 0,
              .pure (.allocaAddr 0 40) [], .load .w32 0, .isaRaw 0x102 [0],
              .pure (.allocaAddr 0 32) [], .isaRaw 0x104 [1], .store .w8 1 0,
              .pure (.allocaAddr 0 32) [], .load .w8 0, .isaRaw 0x100 [0],
              .pure (.allocaAddr 0 34) [], .isaRaw 0x105 [6], .store .w16 1 0,
              .pure (.allocaAddr 0 34) [], .load .w16 0, .isaRaw 0x101 [0],
              .pure (.allocaAddr 0 48) [], .isaRaw 0x107 [11], .store .w64 1 0,
              .pure (.allocaAddr 0 48) [], .load .w64 0, .isaRaw 0x103 [0],
              .pure (.allocaAddr 0 0) [], .store .w128 0 16,
              .pure (.allocaAddr 0 0) [], .load .w128 0,
              .pure (.allocaAddr 0 16) [], .isaRaw 0x106 [19], .store .w32 1 0,
              .pure (.const .w64 4#64) [], .pure (.bin .add .w64) [2, 0],
              .isaRaw 0x106 [4], .store .w32 1 0,
              .pure (.allocaAddr 0 16) [], .load .w32 0, .isaRaw 0x102 [0],
              .pure (.const .w64 4#64) [], .pure (.bin .add .w64) [3, 0],
              .load .w32 0, .isaRaw 0x102 [0],
              .pure (.allocaAddr 0 16) [], .isaRaw 0x107 [5], .store .w64 1 0,
              .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [2, 0],
              .isaRaw 0x107 [4], .store .w64 1 0,
              .pure (.allocaAddr 0 16) [], .load .w64 0, .isaRaw 0x103 [0],
              .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [3, 0],
              .load .w64 0, .isaRaw 0x103 [0] ]
          term := .ret [4] } ] }

#guard match synthArm64AtomL2 spScalarFpAtom extCcTable spScalarFpCfg with
  | .ok (h, l1, l2) =>
      h == spScalarFpHints && l1 == spScalarFpL1Fn && l2 == raiseFn .erased spScalarFpL1Fn L2Hints.default
  | .error _ => false

theorem spScalarFp_check_ok :
    (checkSpAllocaMemInsn cc1In2Fp1Fp (-64) (.strSimd .S32 0 (.Offset .sp 0x28#64))
      { locMap := [(Arm64Loc.v0, 1), (Arm64Loc.v1, 0)], spOffset := -64,
        savedMap := allSaved cc1In2Fp1Fp, retState := .inReg }
      [ .pure (.allocaAddr 0 40) [], .isaRaw 0x106 [2], .store .w32 1 0 ]).isSome = true ∧
    (checkSpAllocaMemInsn cc1In2Fp1Fp (-64) (.ldrSimd .S32 0 (.Offset .sp 0x28#64))
      { locMap := [(Arm64Loc.v0, 1), (Arm64Loc.v1, 0)], spOffset := -64,
        savedMap := allSaved cc1In2Fp1Fp, retState := .inReg }
      [ .pure (.allocaAddr 0 40) [], .load .w32 0, .isaRaw 0x102 [0] ]).isSome = true ∧
    checkArm64AtomBlocksSlice spScalarFpAtom extCcTable cc1In2Fp1Fp
      spScalarFpHints spScalarFpL1Fn 0 1 = true ∧
    checkArm64Atom spScalarFpAtom extCcTable spScalarFpHints spScalarFpL1Fn = true ∧
    checkRaise .erased spScalarFpL1Fn L2Hints.default
      (raiseFn .erased spScalarFpL1Fn L2Hints.default) = true := by
  decide +kernel

/-! ## 8. `Arm64WpSteps` `wp_pure_steps` O(1) Pure-Op Reduction -/

-- Multi-op pure sequence reduced in one `wp_pure_steps` call with zero residual
-- `getElem?`, `Option.getD`, or `evalCorePureOp` (verified verbatim by `#guard_msgs`).
/--
trace: envCtx : Arm64EnvCtx
cfg : Arm64CallCfg
ab : AllocaId → BitVec 64
onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop
P : SepProp
k : List Val → SepProp
x : BitVec 64
hPost :
  P ⊢
    k
      [Val.int W.w64 (cfg.tlsBase + (envCtx.symAddr 0 + BitVec.ofInt 64 8)), Val.int W.w64 cfg.tlsBase,
        Val.int W.w64 (envCtx.symAddr 0 + BitVec.ofInt 64 8), Val.int W.w64 (ab 0 + BitVec.ofInt 64 16 ^^^ x + 7#64),
        Val.int W.w64 (ab 0 + BitVec.ofInt 64 16), Val.int W.w64 (x + 7#64), Val.int W.w64 7#64, Val.int W.w64 x]
⊢ P ⊢
    wpOps arm64V4Arch LeakModel.erased envCtx cfg ab onExit []
      [Val.int W.w64 (cfg.tlsBase + (envCtx.symAddr 0 + BitVec.ofInt 64 8)), Val.int W.w64 cfg.tlsBase,
        Val.int W.w64 (envCtx.symAddr 0 + BitVec.ofInt 64 8), Val.int W.w64 (ab 0 + BitVec.ofInt 64 16 ^^^ x + 7#64),
        Val.int W.w64 (ab 0 + BitVec.ofInt 64 16), Val.int W.w64 (x + 7#64), Val.int W.w64 7#64, Val.int W.w64 x]
      k
-/
#guard_msgs in
theorem wp_pure_steps_multi_op_o1
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (P : SepProp) (k : List Val → SepProp) (x : BitVec 64)
    (hPost :
      P ⊢ k
        [ .int .w64 (cfg.tlsBase + (envCtx.symAddr 0 + BitVec.ofInt 64 8)),
          .int .w64 cfg.tlsBase,
          .int .w64 (envCtx.symAddr 0 + BitVec.ofInt 64 8),
          .int .w64 ((ab 0 + BitVec.ofInt 64 16) ^^^ (x + 7#64)),
          .int .w64 (ab 0 + BitVec.ofInt 64 16),
          .int .w64 (x + 7#64),
          .int .w64 7#64,
          .int .w64 x ]) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      [ .pure (.const .w64 7#64) [], .pure (.bin .add .w64) [1, 0],
        .pure (.allocaAddr 0 16) [], .pure (.bin .xor .w64) [0, 1],
        .pure (.symAddr 0 8) [], .pure .tlsBase [], .pure (.bin .add .w64) [0, 1] ]
      [.int .w64 x] k := by
  wp_pure_steps
  trace_state
  exact wpOps_nil_erased hPost

-- Both `Arm64WpSteps` and `Arm64ErasedSteps` are imported simultaneously above with zero
-- duplicate-declaration collisions; both the 12-arg `ErasedSteps.wpTerm_switch_arm_erased` and
-- the implicit-arg `ProofLib.Arm64.V4.wpTerm_switch_arm_erased` resolve cleanly.
theorem wpTerm_switch_arm_both_resolve
    (envCtx : Arm64EnvCtx) (bid : BlockId)
    (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (scrut : VarId) (arms : List (BlockId × List VarId))
    (defTgt : Option (BlockId × List VarId)) (env : List Val) (P : SepProp)
    (tgt : BlockId) (armArgs : List VarId)
    (hArm : arms[(envGet env scrut).asNat]? = some (tgt, armArgs))
    (h : P ⊢ jump tgt (envGetList env armArgs)) :
    (P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost
      (Term.switch scrut arms defTgt) env) ∧
    (P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost
      (Term.switch scrut arms defTgt) env) :=
  ⟨ProofLib.Arm64.V4.ErasedSteps.wpTerm_switch_arm_erased envCtx bid jump post tailPost
     scrut arms defTgt env P tgt armArgs hArm h,
   ProofLib.Arm64.V4.wpTerm_switch_arm_erased hArm h⟩

/-! ## 9. `arm64V4Arch.logic` & `arm64V4ArchNoTpidr.logic` `@[simp]` Bridges -/

theorem arm64V4Arch_logic_simp_bridges
    (φ : Prop) (P Q : SepProp) (Φ : Nat → SepProp)
    (a : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (n : Nat) (ev : LeakEvent) :
    (arm64V4Arch.logic.emp = emp) ∧
    (arm64V4Arch.logic.pure φ = ⌜φ⌝) ∧
    (arm64V4Arch.logic.sepConj P Q = (P ∗ Q)) ∧
    (arm64V4Arch.logic.sepImp P Q = (P -∗ Q)) ∧
    (arm64V4Arch.logic.sepExistsT Φ = sepExists Φ) ∧
    (arm64V4Arch.logic.sepForallT Φ = sepForall Φ) ∧
    (arm64V4Arch.logic.bupd P = |==> P) ∧
    (arm64V4Arch.logic.sepOr P Q = sepOr P Q) ∧
    (arm64V4Arch.logic.ptsTo a dq bs = ptsTo a dq bs) ∧
    (arm64V4Arch.logic.ptsToUninit a n = ptsToUninit a n) ∧
    (arm64V4Arch.logic.Entails P Q = (P ⊢ Q)) ∧
    (arm64V4Arch.emitLeak .erased ev = emp) ∧
    (arm64V4Arch.logic = AtomSep.IPM.instIpmLogicAtomSep) := by
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp, by simp, by simp, by simp, arm64V4Arch_logic_eq⟩

theorem arm64V4ArchNoTpidr_logic_simp_bridges
    (φ : Prop) (P Q : SepProp) (Φ : Nat → SepProp)
    (a : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (n : Nat) (ev : LeakEvent) :
    (arm64V4ArchNoTpidr.logic.emp = emp) ∧
    (arm64V4ArchNoTpidr.logic.pure φ = ⌜φ⌝) ∧
    (arm64V4ArchNoTpidr.logic.sepConj P Q = (P ∗ Q)) ∧
    (arm64V4ArchNoTpidr.logic.sepImp P Q = (P -∗ Q)) ∧
    (arm64V4ArchNoTpidr.logic.sepExistsT Φ = sepExists Φ) ∧
    (arm64V4ArchNoTpidr.logic.sepForallT Φ = sepForall Φ) ∧
    (arm64V4ArchNoTpidr.logic.bupd P = |==> P) ∧
    (arm64V4ArchNoTpidr.logic.sepOr P Q = sepOr P Q) ∧
    (arm64V4ArchNoTpidr.logic.ptsTo a dq bs = ptsTo a dq bs) ∧
    (arm64V4ArchNoTpidr.logic.ptsToUninit a n = ptsToUninit a n) ∧
    (arm64V4ArchNoTpidr.logic.Entails P Q = (P ⊢ Q)) ∧
    (arm64V4ArchNoTpidr.emitLeak .erased ev = emp) ∧
    (arm64V4ArchNoTpidr.logic = AtomSep.IPM.instIpmLogicAtomSep) := by
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp, by simp, by simp, by simp, arm64V4ArchNoTpidr_logic_eq⟩

/-! ## 10. Sound `SVC #0` Support in `NoTpidr` Lowering (`NoTpidrSvc`) -/

def svcNoTpAtom : CodeAtom :=
  { id := ⟨"widget_svc_notpidr", 0⟩, debugName := "widget_svc_notpidr", align := 4
    bytes := wordsToBytesLE
      [ 0xd2801588#32, 0xd4000001#32, 0xd65f03c0#32 ] -- mov x8, #172 (SYS_GETPID); svc #0; ret
    relocs := [] }

def svcNoTpHints : Arm64AtomHints :=
  { frameSize := 0, maxCalleeStack := 0, chunks := [], spills := [], callees := []
    blocks := [singleBlockHint cc6In1Out 3] }

def svcNoTpL1Fn : V4Fn :=
  { cc := 6, entry := 0, allocas := []
    blocks :=
      [ { params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64]
          ops :=
            [ .pure (.const .w64 172#64) [],
              .syscall 0 [6, 5, 4, 3, 2, 1] ]
          term := .ret [0] } ] }

-- `SVC #0` is rejected by legacy `checkAtomNoTpidr` (backwards-compatible) but accepted by
-- `checkAtomNoMrsTpidr` for `NoTpidrSvc` lowering.
#guard checkAtomNoTpidr svcNoTpAtom svcNoTpHints == false
#guard checkAtomNoMrsTpidr svcNoTpAtom svcNoTpHints == true

-- Negative check: `MRS x0, TPIDR_EL0` (`0xd53bd040#32`) is still rejected by `checkAtomNoMrsTpidr`.
def mrsTpidrAtom : CodeAtom :=
  { id := ⟨"widget_mrs_tpidr", 0⟩, debugName := "widget_mrs_tpidr", align := 4
    bytes := wordsToBytesLE
      [ 0xd53bd040#32, 0xd65f03c0#32 ] -- mrs x0, tpidr_el0; ret
    relocs := [] }

def mrsTpidrHints : Arm64AtomHints :=
  { frameSize := 0, maxCalleeStack := 0, chunks := [], spills := [], callees := []
    blocks := [singleBlockHint cc1In1Out 2] }

#guard checkAtomNoMrsTpidr mrsTpidrAtom mrsTpidrHints == false
#guard checkAtomNoTpidr mrsTpidrAtom mrsTpidrHints == false

theorem svcNoTpAtom_check_ok :
    checkArm64Atom svcNoTpAtom extCcTable svcNoTpHints svcNoTpL1Fn = true ∧
    checkAtomNoMrsTpidr svcNoTpAtom svcNoTpHints = true := by
  decide +kernel

theorem svcNoTpAtom_abiLowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded svcNoTpAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded svcNoTpAtom pl) :
    Arm64AbiLowerSoundTermNoTpidrSvc onExit (pl.atomAddr svcNoTpAtom.id) ctx envCtx
      cc6In1Out 0 .sysv svcNoTpL1Fn := by
  have hCc : extCcTable.lookup svcNoTpL1Fn.cc = some cc6In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc6In1Out.preservedLocs := fun _ hl => hl
  exact arm64AtomBridge_abiLowerSoundTermNoTpidrSvc onExit svcNoTpAtom pl ctx
    extCcTable cc6In1Out svcNoTpHints svcNoTpL1Fn envCtx
    hCc hPres hCode hVen svcNoTpAtom_check_ok.1 svcNoTpAtom_check_ok.2
    (hCalls := by intro _ _ _ _ h; cases h)

/-- End-to-end soundness check: an `SVC #0`-containing atom lowered with
    `arm64AtomBridge_abiLowerSoundTermNoTpidrSvc` produces an ABI V2 `FnSpecAt` that preserves
    an arbitrary `tpidrOwn .full tp` resource in its frame alongside a non-exiting `SVC #0`. -/
theorem svcNoTpAtom_with_full_tpidr_frame
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (tp : BitVec 64)
    (hCode : ctx ⊢ CodeAtomLoaded svcNoTpAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded svcNoTpAtom pl)
    (sig : CallSig) (hSig : callConvToCallSig? cc6In1Out 0 .sysv = some sig)
    (P R : SepProp)
    (hSvc : ∀ (args : List Val),
      P ⊢ arm64V4ArchNoTpidr.wpSyscall .erased { tlsBase := 0#64 }
        (fun out _ => onExit out) 172#64 args (fun _ => R)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr svcNoTpAtom.id)
      (V4CallSpec.toCallSpec sig
        { cc := 6
          pre := fun _ => tpidrOwn .full tp ∗ P
          post := fun _ _ => tpidrOwn .full tp ∗ R }) := by
  have hLower := svcNoTpAtom_abiLowerSound onExit pl ctx envCtx hCode hVen
  refine fnSpecAt_of_abiLowerSoundTermNoTpidrSvc hSig hLower fun args ab => ?_
  refine Entails.trans ?_ (wpBlockTerm_unfold arm64V4ArchNoTpidr .erased envCtx { tlsBase := 0#64 }
    svcNoTpL1Fn ab _ _ (fun out _ => onExit out) 0 args)
  dsimp only [wpBlockStep, svcNoTpL1Fn, allocaRes, allocaResAux, List.getElem?_cons_zero,
    wpOps, wpOp, wpTerm, envGet, envGetList, List.getD, Option.getD, List.reverse, evalCorePureOp,
    Val.as64, arm64V4ArchNoTpidr_emitLeak_erased]
  simp only [arm64V4ArchNoTpidr_logic_sepConj, sepConj_emp, emp_sepConj]
  refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
  let sysArgs := List.map (envGet (Val.int W.w64 172#64 :: args.reverseAux [])) [6, 5, 4, 3, 2, 1]
  refine Entails.trans (sepConj_mono_left _ (hSvc sysArgs)) ?_
  have hWl : arm64SyscallContract.whitelist 172#64 = some .getpid := by decide
  have hNonExit : SyscallId.getpid.isExiting = false := rfl
  change (arm64V4ArchNoTpidr.wpSyscall .erased { tlsBase := 0#64 } (fun out _ => onExit out)
      172#64 sysArgs (fun _ => R) ∗ tpidrOwn .full tp) ⊢
    arm64WpSyscallNoTpidr .erased { tlsBase := 0#64 } (fun out _ => onExit out)
      172#64 sysArgs (fun _ => |==> (tpidrOwn .full tp ∗ R))
  unfold arm64WpSyscallNoTpidr
  simp only [hWl, hNonExit, Bool.false_eq_true, ↓reduceIte]
  refine sepForall_intro fun pc => sepForall_intro fun rb => sepForall_intro fun tr => ?_
  refine sepImp_intro ?_
  rw [sepConj_comm]; refine pure_sepConj_elim_left fun ⟨hAlign, hMatch⟩ => ?_
  refine sepImp_intro ?_
  refine sepForall_intro fun onExit' => sepImp_intro ?_
  rw [sepConj_comm]; refine pure_sepConj_elim_left fun hSub => ?_
  have hLift :
      arm64V4ArchNoTpidr.wpSyscall .erased { tlsBase := 0#64 } (fun out _ => onExit out)
        172#64 sysArgs (fun _ => R) ⊢
      arm64V4ArchNoTpidr.wpSyscall .erased { tlsBase := 0#64 } onExit'
        172#64 sysArgs (fun _ => R) :=
    arm64V4ArchNoTpidr.wpSyscall_mono .erased { tlsBase := 0#64 } _ onExit' 172#64 sysArgs
      (fun _ => R) (fun _ => R) hSub (fun _ => Entails.refl _)
  have hElim := arm64V4ArchNoTpidr_wpSyscall_elim_wpAtEff (lm := .erased) (cfg := { tlsBase := 0#64 })
    (onExit := onExit') (nr := 172#64) (sc := .getpid) (args := sysArgs) (k := fun _ => R)
    (pc := pc) (rb := rb) (tr := tr) hWl hNonExit hAlign hMatch
  refine Entails.trans (Q := (arm64V4ArchNoTpidr.wpSyscall .erased { tlsBase := 0#64 } onExit'
      172#64 sysArgs (fun _ => R) ∗ arm64SyscallSiteNoTpidr pc rb ∗ arm64SyscallLeakRes .erased tr) ∗
      tpidrOwn .full tp) ?_ ?_
  · refine Entails.trans (by sep_perm) (sepConj_mono_left _ (sepConj_mono_left _ hLift))
  · refine Entails.trans (sepConj_mono_left _ hElim) ?_
    refine Entails.trans (AtomSep.Effects.wpAtEff_frame (tpidrOwn .full tp))
      (AtomSep.Effects.wpAtEff_mono fun pc' => ?_)
    refine Entails.trans (Q := ⌜pc' = pc + 4#64⌝ ∗ arm64DitInv .erased ∗
      ((∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect Arm64.RegWidth),
          arm64SyscallLeakRes .erased tr' ∗ regsOwn { rb with x0 := r } ∗ R) ∗
        tpidrOwn .full tp)) (by sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    simp only [sepExists_sepConj_left]
    refine sepExists_elim fun r => sepExists_elim fun tr' => ?_
    refine Entails.trans ?_
      (sepExists_intro (fun r' => ∃ₛ tr'' : List (AsmCore.Effect Arm64.RegWidth),
        arm64SyscallLeakRes .erased tr'' ∗ regsOwn { rb with x0 := r' } ∗
          |==> (tpidrOwn .full tp ∗ R)) r)
    refine Entails.trans ?_
      (sepExists_intro (fun tr'' => arm64SyscallLeakRes .erased tr'' ∗
        regsOwn { rb with x0 := r } ∗ |==> (tpidrOwn .full tp ∗ R)) tr')
    refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (bupd_intro _)))

/-! ## Axiom Audits -/

/-- info: 'ProofLib.Arm64.Testing.V4.Arm64AtomBridgeExtTests.tailAllocAtom_abiLowerSound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms tailAllocAtom_abiLowerSound

/-- info: 'ProofLib.Arm64.Testing.V4.Arm64AtomBridgeExtTests.jtAtom_sharded_cert1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms jtAtom_sharded_cert1

/-- info: 'ProofLib.Arm64.Testing.V4.Arm64AtomBridgeExtTests.cpsAtom_sharded_cert1_and_cert2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms cpsAtom_sharded_cert1_and_cert2

/-- info: 'ProofLib.Arm64.Testing.V4.Arm64AtomBridgeExtTests.wp_pure_steps_multi_op_o1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms wp_pure_steps_multi_op_o1

/-- info: 'ProofLib.Arm64.Testing.V4.Arm64AtomBridgeExtTests.svcNoTpAtom_abiLowerSound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms svcNoTpAtom_abiLowerSound

/-- info: 'ProofLib.Arm64.Testing.V4.Arm64AtomBridgeExtTests.svcNoTpAtom_with_full_tpidr_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms svcNoTpAtom_with_full_tpidr_frame

end ProofLib.Arm64.Testing.V4.Arm64AtomBridgeExtTests

end
