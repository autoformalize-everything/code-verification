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
# ProofLib V4 Atom-Bridge Partial-Loop Regression Tests (`Arm64AtomBridgePartialLoopTests`)

Kernel-checked regression tests for partial-correctness cyclic loops over `checkArm64Atom = true`:
1. Direct `.call26` 1-block self-loop (`bl widget_rng; cbz x0, #-4`) closed under
   `stopAllowed (partialStop onExit)` via `arm64AtomBridge_abiLowerSoundPartialNoTpidrWith` and
   `arm64AtomBridge_partial_loop`, returning a nonzero 64-bit value on any completing run.
2. Indirect `BLR` multi-block retry loop with callee-saved `x19`, a 1-instruction back-edge block,
   nested partial callee support (`(stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt ...`), and
   L2 raising via `checkRaise_sound_partial` + `Arm64AbiLowerSoundPartialNoTpidrWith.of_refines`.
3. Negative `checkArm64AtomPartialProgress` check rejecting a degenerate 1-instruction self-loop.

- **Layer / Role**: AArch64 V4 atom-bridge partial-loop unit tests (`prooflib-arm64`, `Role::Test`, `0 TCB`).
-/

set_option autoImplicit false

open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.V4.L1
open ProofLib.V4.L2
open ProofLib.Arm64.V4

namespace ProofLib.Arm64.Testing.V4.Arm64AtomBridgePartialLoopTests

private def wordsToBytesLE (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap AsmCore.leBytes32

private def cc1In1Out : CallConv Arm64Loc := aapcs64CallConv 1 1 0 0 false
private def cc0In1Out : CallConv Arm64Loc := aapcs64CallConv 0 1 0 0 false

private def testCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf [(0, cc1In1Out), (1, cc0In1Out)]

private def savedInReg (cc : CallConv Arm64Loc) : PreservedMap Arm64Loc :=
  @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc

private def setSaved (m : PreservedMap Arm64Loc) (loc : Arm64Loc) (st : SavedLocState) :
    PreservedMap Arm64Loc :=
  m.map fun (l, s) => if l == loc then (l, st) else (l, s)

private theorem v4_sepConj (P Q : SepProp) : arm64V4Arch.logic.sepConj P Q = (P ∗ Q) := rfl
private theorem v4_emp : arm64V4Arch.logic.emp = emp := rfl
private theorem v4_pure (φ : Prop) : arm64V4Arch.logic.pure φ = ⌜φ⌝ := rfl
private theorem v4_sepImp (P Q : SepProp) : arm64V4Arch.logic.sepImp P Q = (P -∗ Q) := rfl
private theorem v4_sepExists {α : Type} (Φ : α → SepProp) :
    arm64V4Arch.logic.sepExistsT Φ = sepExists Φ := rfl
private theorem v4_sepForall {α : Type} (Φ : α → SepProp) :
    arm64V4Arch.logic.sepForallT Φ = sepForall Φ := rfl
private theorem v4_emitLeak (ev : LeakEvent) :
    arm64V4Arch.emitLeak .erased ev = emp := rfl
private theorem v4_hasCall (env : Arm64EnvCtx) (sym : SymId) (cc : CallConvId) (s : V4CallSpec SepProp) :
    arm64V4Arch.hasCall env sym cc s = env.calls sym cc s := rfl
private theorem v4_hasCallInd (env : Arm64EnvCtx) (a : BitVec 64) (cc : CallConvId) (s : V4CallSpec SepProp) :
    arm64V4Arch.hasCallInd env a cc s = env.callsInd a cc s := rfl

/-! ## 1. Direct `.call26` 1-Block Self-Loop (`widget_retry_direct`) -/

/-- Synthetic `CodeAtom` executing an unbounded retry loop over a direct `.call26` callee:
    `stp x29, x30, [sp, #-16]!; loop: bl widget_rng; cbz x0, loop; ldp x29, x30, [sp], #16; ret`. -/
private def directRetryAtom : CodeAtom :=
  { id := ⟨"widget_retry_direct", 0⟩
    debugName := "widget_retry_direct"
    align := 4
    bytes := wordsToBytesLE
      [ 0xa9bf7bfd#32, -- 0x00: stp x29, x30, [sp, #-16]!
        0x94000000#32, -- 0x04: bl widget_rng (.call26)
        0xb4ffffe0#32, -- 0x08: cbz x0, #-4 (self-loop to 0x04)
        0xa8c17bfd#32, -- 0x0c: ldp x29, x30, [sp], #16
        0xd65f03c0#32  -- 0x10: ret
      ]
    relocs :=
      [ { offset := 4
          kind := .call26
          target := .sym "widget_rng" false
          addend := 0 } ] }

private def directRetrySynthCfg : Arm64AtomSynthConfig :=
  { fnCc := 1
    frameSize := 16
    maxCalleeStack := 32
    chunks := [.saved, .saved]
    callees :=
      [ { sym := 0
          target := .sym "widget_rng" false
          addend := 0
          ccId := 1
          stackNeed := 0
          flavor := .sysv } ] }

private def directRetrySavedFrame : PreservedMap Arm64Loc :=
  setSaved (savedInReg cc0In1Out) (.x 29) (.spilled (-16) .w64)

private def directRetryHints : Arm64AtomHints :=
  { frameSize := 16
    maxCalleeStack := 32
    chunks := [.saved, .saved]
    spills := []
    callees :=
      [ { sym := 0
          target := .sym "widget_rng" false
          addend := 0
          ccId := 1
          stackNeed := 0
          flavor := .sysv } ]
    blocks :=
      [ { off := 0
          insnsLen := 1
          entryLocs := []
          spOff := 0
          saved := savedInReg cc0In1Out
          retState := .inReg
          freeSlots := [-16, -8]
          dead := false },
        { off := 4
          insnsLen := 2
          entryLocs := []
          spOff := -16
          saved := directRetrySavedFrame
          retState := .spilled (-8) .w64
          freeSlots := []
          dead := false },
        { off := 12
          insnsLen := 2
          entryLocs := [(.x 0, 0)]
          spOff := -16
          saved := directRetrySavedFrame
          retState := .spilled (-8) .w64
          freeSlots := []
          dead := false } ]
    dataRefs := [] }

private def directRetryL1Fn : V4Fn :=
  { cc := 1
    entry := 0
    allocas := []
    blocks :=
      [ { params := []
          ops := []
          term := .br 1 [] },
        { params := []
          ops :=
            [ .call 0 1 [],
              .pure (.const .w64 0#64) [],
              .pure (.cmp .eq .w64) [1, 0] ]
          term := .condBr 0 1 [] 2 [2] },
        { params := [.int .w64]
          ops := []
          term := .ret [0] } ] }

#guard match synthArm64AtomL2 directRetryAtom testCcTable directRetrySynthCfg with
  | .ok (h, l1, l2) => h == directRetryHints && l1 == directRetryL1Fn && l2 == directRetryL1Fn
  | .error _ => false

theorem directRetry_check_ok :
    checkArm64Atom directRetryAtom testCcTable directRetryHints directRetryL1Fn = true := by
  decide +kernel

theorem directRetry_checkNoTpidr_ok :
    checkAtomNoTpidr directRetryAtom directRetryHints = true := by
  decide +kernel

theorem directRetry_checkProgress_ok :
    checkArm64AtomPartialProgress directRetryHints directRetryL1Fn = true := by
  decide +kernel

/-- Unconstrained RNG callee returning an arbitrary 64-bit value (including `0`, so the retry
    loop has no statically bounded iteration count). -/
private def rngSpec : V4CallSpec SepProp :=
  { cc := 1
    pre := fun args => ⌜args = []⌝
    post := fun _ rets => ∃ₛ v : BitVec 64, ⌜rets = [.int .w64 v]⌝ }

/-- Postcondition of the retry loop: on any completing execution, the returned `x0` is nonzero. -/
private def nonzeroRetSpec : V4CallSpec SepProp :=
  { cc := 1
    pre := fun args => ⌜args = []⌝
    post := fun _ rets => ∃ₛ v : BitVec 64, ⌜rets = [.int .w64 v] ∧ v ≠ 0#64⌝ }

theorem directRetry_fnSpecAt_partial
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (rngStack : Nat) (rngSig retrySig : CallSig)
    (hRngSig : callConvToCallSig? cc0In1Out rngStack .sysv = some rngSig)
    (hRetrySig : callConvToCallSig? cc0In1Out (16 + rngStack) .sysv = some retrySig)
    (hCode : ctx ⊢ CodeAtomLoaded directRetryAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded directRetryAtom pl)
    (hNotWeak : pl.isUndefWeakTarget (.sym "widget_rng" false) = false)
    (hRng : (stopAllowed (partialStop onExit) ∗ ctx) ⊢
      FnSpecAt onExit (pl.resolveTarget (.sym "widget_rng" false) 0)
        (V4CallSpec.toCallSpec rngSig rngSpec)) :
    (stopAllowed (partialStop onExit) ∗ ctx) ⊢
      FnSpecAt onExit (pl.atomAddr directRetryAtom.id)
        (V4CallSpec.toCallSpec retrySig nonzeroRetSpec) := by
  let envCtx : Arm64EnvCtx :=
    { calls := fun sym ccId spec => sym = 0 ∧ ccId = 1 ∧ spec = rngSpec
      callsInd := fun _ _ _ => False
      symAddr := fun _ => 0#64 }
  have hCc : testCcTable.lookup directRetryL1Fn.cc = some cc0In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc0In1Out.preservedLocs := fun _ hl => hl
  have hLower := arm64AtomBridge_abiLowerSoundPartialNoTpidrWith onExit directRetryAtom pl ctx
    testCcTable cc0In1Out directRetryHints directRetryL1Fn envCtx
    rngStack (fun _ => rngStack) hCc hPres hCode hVen
    directRetry_check_ok directRetry_checkNoTpidr_ok
    (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hMem hCalleeCc hSig hCall => by
      simp only [directRetryHints, List.mem_singleton] at hMem
      subst hMem
      have hCcEq : calleeCc = cc0In1Out := by
        have hLk : testCcTable.lookup 1 = some cc0In1Out := rfl
        rw [hLk] at hCalleeCc; exact Option.some.inj hCalleeCc.symm
      subst hCcEq
      rw [hRngSig] at hSig; injection hSig with hSigEq; subst hSigEq
      rcases hCall with ⟨_, _, rfl⟩
      exact ⟨hNotWeak, hRng⟩)
    (hProg := directRetry_checkProgress_ok)
  refine arm64AtomBridge_partial_loop (hdr := 1)
    (Inv := fun _ _ vs => ⌜vs = []⌝)
    hRetrySig hLower ?_ ?_
  · intro args ab _ hHdr
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans (sepConj_elim_left _ _) ?_
    dsimp only [nonzeroRetSpec]
    refine pure_elim fun hArgs => ?_
    subst hArgs
    dsimp only [wpFnPartial]
    refine Entails.trans ?_ (wpBlockPartial_fold arm64V4Arch .erased envCtx { tlsBase := 0#64 }
      directRetryL1Fn ab _ _ _ 0 [])
    have hBlk0 : directRetryL1Fn.blocks[0]? = some { params := [], ops := [], term := .br 1 [] } := rfl
    dsimp only [wpBlockStep]
    rw [hBlk0]
    simp only [v4_sepConj, v4_emitLeak, emp_sepConj, wpOps, wpTerm, envGetList, List.map]
    exact Entails.trans (pure_intro rfl) (hHdr [])
  · intro args ab _ jump hInvToJump _ hStepToJump vs
    refine pure_elim fun hVs => ?_
    subst hVs
    have hBlk1 : directRetryL1Fn.blocks[1]? =
        some { params := [],
               ops := [.call 0 1 [], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0]],
               term := .condBr 0 1 [] 2 [2] } := rfl
    dsimp only [wpBlockStep]
    rw [hBlk1]
    simp only [v4_sepConj, v4_emitLeak, v4_sepExists, v4_pure, v4_sepForall, v4_sepImp,
      v4_hasCall, emp_sepConj, wpOps, wpOp, envCtx, envGetList, List.map]
    refine Entails.trans ?_ (sepExists_intro _ rngSpec)
    refine pure_sepConj_intro_left (by simp) ?_
    dsimp only [rngSpec]
    refine pure_sepConj_intro_left rfl ?_
    refine sepForall_intro fun rets => sepImp_intro ?_
    rw [emp_sepConj]
    refine sepExists_elim fun v => pure_elim fun hRets => ?_
    subst hRets
    simp only [evalCorePureOp, evalCmpPred, envGetList, envGet, argAt, List.getD,
      List.reverse_cons, List.reverse_nil, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.map, Val.asInt, Val.asBool, wpTerm, v4_sepConj, v4_emitLeak, emp_sepConj,
      ↓reduceDIte]
    by_cases hZero : v = 0#64
    · subst hZero
      simp only [beq_self_eq_true, ↓reduceIte]
      exact Entails.trans (pure_intro rfl) (hInvToJump [])
    · have hBeq : (v == 0#64) = false := beq_eq_false_iff_ne.mpr hZero
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans ?_ (hStepToJump 2 [.int .w64 v])
      have hBlk2 : directRetryL1Fn.blocks[2]? =
          some { params := [.int .w64], ops := [], term := .ret [0] } := rfl
      dsimp only [wpBlockStep]
      rw [hBlk2]
      simp only [v4_sepConj, v4_emitLeak, emp_sepConj, wpOps, wpTerm, envGetList, envGet,
        List.getD, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.getElem?_cons_zero, Option.getD_some,
        List.map, allocaRes, directRetryL1Fn, allocaResAux, nonzeroRetSpec]
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (sepExists_intro _ v)
      exact pure_intro ⟨rfl, hZero⟩

/-! ## 2. Indirect `BLR` Multi-Block Retry Loop + L2 Raising (`widget_retry_blr`) -/

/-- Synthetic `CodeAtom` saving callee-saved `x19`, moving function pointer `x0 → x19`, and
    looping via indirect `BLR x19` with a 1-instruction back-edge block until `x0 ≠ 0`. -/
private def blrRetryAtom : CodeAtom :=
  { id := ⟨"widget_retry_blr", 0⟩
    debugName := "widget_retry_blr"
    align := 4
    bytes := wordsToBytesLE
      [ 0xa9be7bfd#32, -- 0x00: stp x29, x30, [sp, #-32]!
        0xf9000bf3#32, -- 0x04: str x19, [sp, #16]
        0xaa0003f3#32, -- 0x08: mov x19, x0
        0xd63f0260#32, -- 0x0c: blr x19
        0xb4000040#32, -- 0x10: cbz x0, #+8 (to 0x18)
        0x14000002#32, -- 0x14: b #+8 (to 0x1c)
        0x17fffffd#32, -- 0x18: b #-12 (to 0x0c)
        0xf9400bf3#32, -- 0x1c: ldr x19, [sp, #16]
        0xa8c27bfd#32, -- 0x20: ldp x29, x30, [sp], #32
        0xd65f03c0#32  -- 0x24: ret
      ]
    relocs := [] }

private def blrRetrySynthCfg : Arm64AtomSynthConfig :=
  { fnCc := 0
    frameSize := 32
    maxCalleeStack := 32
    chunks := [.saved, .saved, .saved, .saved]
    indCalls := [{ offset := 12, ccId := 1, flavor := .sysv }] }

private def blrRetrySavedFrame : PreservedMap Arm64Loc :=
  setSaved (setSaved (savedInReg cc1In1Out) (.x 19) (.spilled (-16) .w64)) (.x 29) (.spilled (-32) .w64)

private def blrRetryHints : Arm64AtomHints :=
  { frameSize := 32
    maxCalleeStack := 32
    chunks := [.saved, .saved, .saved, .saved]
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 3
          entryLocs := [(.x 0, 0)]
          spOff := 0
          saved := savedInReg cc1In1Out
          retState := .inReg
          freeSlots := [-32, -24, -16, -8]
          dead := false },
        { off := 12
          insnsLen := 2
          entryLocs := [(.x 19, 0)]
          spOff := -32
          saved := blrRetrySavedFrame
          retState := .spilled (-24) .w64
          freeSlots := [-8]
          dead := false },
        { off := 20
          insnsLen := 1
          entryLocs := [(.x 0, 0)]
          spOff := -32
          saved := blrRetrySavedFrame
          retState := .spilled (-24) .w64
          freeSlots := [-8]
          dead := false },
        { off := 24
          insnsLen := 1
          entryLocs := [(.x 19, 0)]
          spOff := -32
          saved := blrRetrySavedFrame
          retState := .spilled (-24) .w64
          freeSlots := [-8]
          dead := false },
        { off := 28
          insnsLen := 3
          entryLocs := [(.x 0, 0)]
          spOff := -32
          saved := blrRetrySavedFrame
          retState := .spilled (-24) .w64
          freeSlots := [-8]
          dead := false } ]
    dataRefs := []
    indCalls := [{ offset := 12, ccId := 1, flavor := .sysv }] }

private def blrRetryL1Fn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64]
          ops :=
            [ .pure (.const .w64 0#64) [],
              .pure (.bin .or .w64) [0, 1] ]
          term := .br 1 [0] },
        { params := [.int .w64]
          ops :=
            [ .callInd 0 1 [],
              .pure (.const .w64 0#64) [],
              .pure (.cmp .eq .w64) [1, 0] ]
          term := .condBr 0 3 [3] 2 [2] },
        { params := [.int .w64]
          ops := []
          term := .br 4 [0] },
        { params := [.int .w64]
          ops := []
          term := .br 1 [0] },
        { params := [.int .w64]
          ops := []
          term := .ret [0] } ] }

#guard match synthArm64AtomL2 blrRetryAtom testCcTable blrRetrySynthCfg with
  | .ok (h, l1, l2) => h == blrRetryHints && l1 == blrRetryL1Fn && l2 == blrRetryL1Fn
  | .error _ => false

theorem blrRetry_check_ok :
    checkArm64Atom blrRetryAtom testCcTable blrRetryHints blrRetryL1Fn = true := by
  decide +kernel

theorem blrRetry_checkNoTpidr_ok :
    checkAtomNoTpidr blrRetryAtom blrRetryHints = true := by
  decide +kernel

theorem blrRetry_checkProgress_ok :
    checkArm64AtomPartialProgress blrRetryHints blrRetryL1Fn = true := by
  decide +kernel

theorem blrRetry_checkRaise_ok :
    checkRaise .erased blrRetryL1Fn L2Hints.default blrRetryL1Fn = true := by
  decide +kernel

/-- Spec of `widget_retry_blr`: given a function pointer `cbPc` in `x0` satisfying `rngSpec`,
    returns a nonzero 64-bit value on any completing execution. -/
private def blrRetrySpec (cbPc : BitVec 64) : V4CallSpec SepProp :=
  { cc := 0
    pre := fun args => ⌜args = [.int .w64 cbPc]⌝
    post := fun _ rets => ∃ₛ v : BitVec 64, ⌜rets = [.int .w64 v] ∧ v ≠ 0#64⌝ }

theorem blrRetry_fnSpecAt_partial
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (cbPc : BitVec 64) (cbStack : Nat) (cbSig retrySig : CallSig)
    (hCbSig : callConvToCallSig? cc0In1Out cbStack .sysv = some cbSig)
    (hRetrySig : callConvToCallSig? cc1In1Out (32 + cbStack) .sysv = some retrySig)
    (hCode : ctx ⊢ CodeAtomLoaded blrRetryAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded blrRetryAtom pl)
    (hCb : (stopAllowed (partialStop onExit) ∗ ctx) ⊢
      FnSpecAt onExit cbPc (V4CallSpec.toCallSpec cbSig rngSpec)) :
    (stopAllowed (partialStop onExit) ∗ ctx) ⊢
      FnSpecAt onExit (pl.atomAddr blrRetryAtom.id)
        (V4CallSpec.toCallSpec retrySig (blrRetrySpec cbPc)) := by
  let envCtx : Arm64EnvCtx :=
    { calls := fun _ _ _ => False
      callsInd := fun targetPc ccId spec => targetPc = cbPc ∧ ccId = 1 ∧ spec = rngSpec
      symAddr := fun _ => 0#64 }
  have hCc : testCcTable.lookup blrRetryL1Fn.cc = some cc1In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc1In1Out.preservedLocs := fun _ hl => hl
  have hLowerL1 := arm64AtomBridge_abiLowerSoundPartialNoTpidrWith onExit blrRetryAtom pl ctx
    testCcTable cc1In1Out blrRetryHints blrRetryL1Fn envCtx
    cbStack (fun _ => 0) hCc hPres hCode hVen
    blrRetry_check_ok blrRetry_checkNoTpidr_ok
    (fun _ h => by cases h)
    (fun _ _ _ _ h => by cases h)
    (hIndCalls := fun desc calleeCc targetPc spec hMem hCalleeCc hCall => by
      simp only [blrRetryHints, List.mem_singleton] at hMem
      subst hMem
      have hCcEq : calleeCc = cc0In1Out := by
        have hLk : testCcTable.lookup 1 = some cc0In1Out := rfl
        rw [hLk] at hCalleeCc; exact Option.some.inj hCalleeCc.symm
      subst hCcEq
      rcases hCall with ⟨rfl, _, rfl⟩
      exact ⟨cbStack, cbSig, Nat.le_refl _, hCbSig, hCb⟩)
    (hProg := blrRetry_checkProgress_ok)
  -- Exercise L2 raising composition via `checkRaise_sound_partial`.
  have hPersCtx : arm64V4Arch.logic.Persistent ctx := (inferInstance : SepPersistent ctx)
  have hLowerL2 := Arm64AbiLowerSoundPartialNoTpidrWith.of_refines rfl (Entails.refl ctx)
    (checkRaise_sound_partial arm64V4Arch .erased ctx hPersCtx blrRetryL1Fn blrRetryL1Fn
      L2Hints.default (by intro _ _ h; cases h) (rawTableConsistent_empty _) blrRetry_checkRaise_ok)
    hLowerL1
  refine arm64AtomBridge_partial_loop (hdr := 1)
    (Inv := fun _ _ vs => ⌜vs = [.int .w64 cbPc]⌝)
    hRetrySig hLowerL2 ?_ ?_
  · intro args ab _ hHdr
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans (sepConj_elim_left _ _) ?_
    dsimp only [blrRetrySpec]
    refine pure_elim fun hArgs => ?_
    subst hArgs
    dsimp only [wpFnPartial]
    refine Entails.trans ?_ (wpBlockPartial_fold arm64V4Arch .erased envCtx { tlsBase := 0#64 }
      blrRetryL1Fn ab _ _ _ 0 [.int .w64 cbPc])
    have hBlk0 : blrRetryL1Fn.blocks[0]? =
        some { params := [.int .w64],
               ops := [.pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 1]],
               term := .br 1 [0] } := rfl
    dsimp only [wpBlockStep]
    rw [hBlk0]
    simp only [v4_sepConj, v4_emitLeak, emp_sepConj, wpOps, wpOp, evalCorePureOp, evalBinOp,
      BinOp.isDiv, envGetList, envGet, argAt, List.getD,
      List.reverse_cons, List.reverse_nil, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.map, Val.asInt, wpTerm, ↓reduceDIte, BitVec.zero_or]
    exact Entails.trans (pure_intro rfl) (hHdr [.int .w64 cbPc])
  · intro args ab _ jump hInvToJump _ hStepToJump vs
    refine pure_elim fun hVs => ?_
    subst hVs
    have hBlk1 : blrRetryL1Fn.blocks[1]? =
        some { params := [.int .w64],
               ops := [.callInd 0 1 [], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0]],
               term := .condBr 0 3 [3] 2 [2] } := rfl
    dsimp only [wpBlockStep]
    rw [hBlk1]
    simp only [v4_sepConj, v4_emitLeak, v4_sepExists, v4_pure, v4_sepForall, v4_sepImp,
      v4_hasCallInd, emp_sepConj, wpOps, wpOp, envCtx, envGetList, envGet, List.getD,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.getElem?_cons_zero,
      Option.getD_some, List.map, Val.as64]
    refine Entails.trans ?_ (sepExists_intro _ rngSpec)
    refine pure_sepConj_intro_left (by simp) ?_
    dsimp only [rngSpec]
    refine pure_sepConj_intro_left rfl ?_
    refine sepForall_intro fun rets => sepImp_intro ?_
    rw [emp_sepConj]
    refine sepExists_elim fun v => pure_elim fun hRets => ?_
    subst hRets
    simp only [evalCorePureOp, evalCmpPred, envGetList, envGet, argAt, List.getD,
      List.reverse_cons, List.reverse_nil, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.map, Val.asInt, Val.asBool, wpTerm, v4_sepConj, v4_emitLeak, emp_sepConj,
      ↓reduceDIte]
    by_cases hZero : v = 0#64
    · subst hZero
      simp only [beq_self_eq_true, ↓reduceIte]
      refine Entails.trans ?_ (hStepToJump 3 [.int .w64 cbPc])
      have hBlk3 : blrRetryL1Fn.blocks[3]? =
          some { params := [.int .w64], ops := [], term := .br 1 [0] } := rfl
      dsimp only [wpBlockStep]
      rw [hBlk3]
      simp only [v4_sepConj, v4_emitLeak, emp_sepConj, wpOps, wpTerm, envGetList, envGet,
        List.getD, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.getElem?_cons_zero, Option.getD_some, List.map]
      exact Entails.trans (pure_intro rfl) (hInvToJump [.int .w64 cbPc])
    · have hBeq : (v == 0#64) = false := beq_eq_false_iff_ne.mpr hZero
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans ?_ (hStepToJump 2 [.int .w64 v])
      have hBlk2 : blrRetryL1Fn.blocks[2]? =
          some { params := [.int .w64], ops := [], term := .br 4 [0] } := rfl
      dsimp only [wpBlockStep]
      rw [hBlk2]
      simp only [v4_sepConj, v4_emitLeak, emp_sepConj, wpOps, wpTerm, envGetList, envGet,
        List.getD, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.getElem?_cons_zero, Option.getD_some, List.map]
      refine Entails.trans ?_ (hStepToJump 4 [.int .w64 v])
      have hBlk4 : blrRetryL1Fn.blocks[4]? =
          some { params := [.int .w64], ops := [], term := .ret [0] } := rfl
      dsimp only [wpBlockStep]
      rw [hBlk4]
      simp only [v4_sepConj, v4_emitLeak, emp_sepConj, wpOps, wpTerm, envGetList, envGet,
        List.getD, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.getElem?_cons_zero, Option.getD_some, List.map,
        allocaRes, blrRetryL1Fn, allocaResAux, blrRetrySpec]
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (sepExists_intro _ v)
      exact pure_intro ⟨rfl, hZero⟩

/-! ## 3. Negative `checkArm64AtomPartialProgress` Check -/

private def selfBranchBlockHints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 1
          entryLocs := []
          spOff := 0
          saved := savedInReg cc0In1Out
          retState := .inReg
          freeSlots := []
          dead := false } ]
    dataRefs := [] }

private def selfBranchFn : V4Fn :=
  { cc := 1
    entry := 0
    allocas := []
    blocks := [{ params := [], ops := [], term := .br 0 [] }] }

/-- A degenerate 1-instruction self-loop (`b #0`, jumping to its own offset) is rejected by
    `checkArm64AtomPartialProgress`. -/
theorem selfBranch_progress_rejected :
    checkArm64AtomPartialProgress selfBranchBlockHints selfBranchFn = false := by
  decide +kernel

/-! ## 4. Kernel Axiom Audits -/

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64AtomBridgePartialLoopTests.0.ProofLib.Arm64.Testing.V4.Arm64AtomBridgePartialLoopTests.directRetry_fnSpecAt_partial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms directRetry_fnSpecAt_partial

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64AtomBridgePartialLoopTests.0.ProofLib.Arm64.Testing.V4.Arm64AtomBridgePartialLoopTests.blrRetry_fnSpecAt_partial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms blrRetry_fnSpecAt_partial

end ProofLib.Arm64.Testing.V4.Arm64AtomBridgePartialLoopTests
