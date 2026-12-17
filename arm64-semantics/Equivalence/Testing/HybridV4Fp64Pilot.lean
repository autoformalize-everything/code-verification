/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Equivalence.Proofs.HybridV4Sync
public import ProofLib.Arm64.V4.Arm64AtomBridge

/-!
# Mode-3 `RelV4Sim` Scalar IEEE-754 `f64` Kernel Coupling (`Equivalence.Testing.HybridV4Fp64Pilot`)

End-to-end Mode-3 relational equivalence test coupling two distinct real AArch64 `CodeAtom`s with
different FP register allocations (`d0..d2` vs. `d4..d6`) that execute identical scalar `f64` V4
SSA IR pipelines (`scvtf` fixed-point `#2`, `scvtf`, `fadd`, `fsub`, `frintm`, `fcmp #0.0` setting
NZCV + `b.lt`, and `fcvtms`/`fcvtzs`).

Every `Op.isaRaw` FP64 step cancels cleanly via `V4RawEval` determinism (`arm64RawSimdEval` +
`arm64RawRel_simd_eq_of_eval`) with **zero manual IEEE-754 math specification**, and lifts to
coupled ground `Steps Program.pureMem` / `StepReaches Program.pureMem` transitions via
`bigStep_syncKernel_v4_noTpidr`.

- **Layer / Role**: `Equivalence` testing / pilot (`Role::Proof`, `0` TCB).
-/

set_option autoImplicit false

namespace Equivalence.Testing.HybridV4Fp64Pilot

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.Shallow ProofLib.Arm64.V4
open Equivalence.Proofs

/-! ## 1. Generic `V4RawEval` for All Deterministic `Arm64RawSimd` Islands -/

/-- Deterministic `V4RawEval` covering every deterministic `Arm64RawSimd` island
    (`0x100 ≤ id`, `id ≠ 0x118`), including all scalar IEEE-754 `f64` raw ops. -/
public def arm64RawSimdV4RawEval (cfg : Arm64CallCfg) : V4RawEval arm64V4Arch cfg where
  eval id args expectedOuts :=
    0x100 ≤ id ∧ id ≠ 0x118 ∧
    (∃ eff timing retTys, arm64RawSimdTable id = some (eff, timing, retTys)) ∧
    arm64RawSimdEval id args = some expectedOuts
  sound := by
    rintro id args expectedOuts ⟨hGe, _hNe, ⟨eff, timing, retTys, hTbl⟩, hEv⟩
    refine ⟨eff, timing, retTys, ?_, ?_⟩
    · rw [arm64V4Arch_rawTable, arm64RawTable_of_ge_0x100 hGe]; exact hTbl
    · intro outs ⟨hRel, _⟩
      rw [arm64V4Arch_rawRel] at hRel
      exact arm64RawRel_simd_eq_of_eval cfg hGe hRel hEv

/-! ## 2. Two Distinct Real AArch64 `f64` `CodeAtom`s & Calling Convention -/

/-- Encode a list of 32-bit AArch64 instruction words into little-endian bytes. -/
@[expose] public def words32ToBytesLE (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap fun w =>
    [ w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8 ]

/-- AAPCS64 calling convention for `(x0, x1) -> x0`. -/
@[expose] public def fp64Cc : CallConv Arm64Loc :=
  aapcs64CallConv 2 1 0 0 false

private def fp64CcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf [(0, fp64Cc)]

/-- Side-A FP64 kernel (`d0, d1, d2` register assignment):
    - `+0x00`: `scvtf d0, x0, #2` (`0x9e42_f800`)
    - `+0x04`: `scvtf d1, x1`     (`0x9e62_0021`)
    - `+0x08`: `fadd  d2, d0, d1` (`0x1e61_2802`)
    - `+0x0c`: `fsub  d2, d2, d0` (`0x1e60_3842`)
    - `+0x10`: `frintm d2, d2`    (`0x1e65_4042`)
    - `+0x14`: `fcmp  d2, #0.0`   (`0x1e60_2048`)
    - `+0x18`: `b.lt  +12`        (`0x5400_006b`, target `+0x24`)
    - `+0x1c`: `fcvtms x0, d2`    (`0x9e70_0040`)
    - `+0x20`: `ret`              (`0xd65f_03c0`)
    - `+0x24`: `fcvtzs x0, d2`    (`0x9e78_0040`)
    - `+0x28`: `ret`              (`0xd65f_03c0`) -/
@[expose] public def fp64KernelAtomA : CodeAtom :=
  { id := { unit := "fp64_pilot", idx := 0 }
    debugName := "fp64_kernel_a"
    align := 4
    bytes := words32ToBytesLE
      [ 0x9e42f800#32, 0x9e620021#32, 0x1e612802#32, 0x1e603842#32, 0x1e654042#32
      , 0x1e602048#32, 0x5400006b#32, 0x9e700040#32, 0xd65f03c0#32, 0x9e780040#32
      , 0xd65f03c0#32 ]
    relocs := [] }

/-- Side-B FP64 kernel (`d4, d5, d6` register assignment, distinct machine bytes):
    - `+0x00`: `scvtf d4, x0, #2` (`0x9e42_f804`)
    - `+0x04`: `scvtf d5, x1`     (`0x9e62_0025`)
    - `+0x08`: `fadd  d6, d4, d5` (`0x1e65_2886`)
    - `+0x0c`: `fsub  d6, d6, d4` (`0x1e64_38c6`)
    - `+0x10`: `frintm d6, d6`    (`0x1e65_40c6`)
    - `+0x14`: `fcmp  d6, #0.0`   (`0x1e60_20c8`)
    - `+0x18`: `b.lt  +12`        (`0x5400_006b`, target `+0x24`)
    - `+0x1c`: `fcvtms x0, d6`    (`0x9e70_00c0`)
    - `+0x20`: `ret`              (`0xd65f_03c0`)
    - `+0x24`: `fcvtzs x0, d6`    (`0x9e78_00c0`)
    - `+0x28`: `ret`              (`0xd65f_03c0`) -/
@[expose] public def fp64KernelAtomB : CodeAtom :=
  { id := { unit := "fp64_pilot", idx := 1 }
    debugName := "fp64_kernel_b"
    align := 4
    bytes := words32ToBytesLE
      [ 0x9e42f804#32, 0x9e620025#32, 0x1e652886#32, 0x1e6438c6#32, 0x1e6540c6#32
      , 0x1e6020c8#32, 0x5400006b#32, 0x9e7000c0#32, 0xd65f03c0#32, 0x9e7800c0#32
      , 0xd65f03c0#32 ]
    relocs := [] }

/-! ## 3. Shared V4 SSA IR & Kernel-Checked Cert 1 + `NoTpidr` -/

private def mkFp64Hints (accV : Arm64Loc) : Arm64AtomHints :=
  let locs2 := @LocMap.ofParams Arm64Loc arm64LocDecEq fp64Cc.argLocs
  let savedAll := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp fp64Cc
  { frameSize := 0, maxCalleeStack := 0, chunks := [], spills := [], callees := []
    blocks :=
      [ { off := 0, insnsLen := 7, entryLocs := locs2, spOff := 0,
          saved := savedAll, retState := .inReg, freeSlots := [] }
      , { off := 0x1c, insnsLen := 2, entryLocs := [(accV, 0)], spOff := 0,
          saved := savedAll, retState := .inReg, freeSlots := [] }
      , { off := 0x24, insnsLen := 2, entryLocs := [(accV, 0)], spOff := 0,
          saved := savedAll, retState := .inReg, freeSlots := [] } ] }

private def fp64HintsA : Arm64AtomHints := mkFp64Hints Arm64Loc.v2
private def fp64HintsB : Arm64AtomHints := mkFp64Hints Arm64Loc.v6

/-- Identical V4 SSA IR shared by both `fp64KernelAtomA` and `fp64KernelAtomB`. -/
@[expose] public def fp64KernelFn : V4Fn :=
  { cc := 0, entry := 0, allocas := []
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops :=
            [ .isaRaw (SimdRawKey.fpFixedToF64 true false 62#6).toRawId [1]
            , .isaRaw SimdRawKey.scvtfF64S64.toRawId [1]
            , .isaRaw SimdRawKey.faddF64.toRawId [1, 0]
            , .isaRaw SimdRawKey.fsubF64.toRawId [0, 2]
            , .isaRaw (SimdRawKey.frintF64 2#3).toRawId [0]
            , .isaRaw (SimdRawKey.fcmpF64 true false).toRawId [0]
            , .pure .boolXor [3, 0] ]
          term := .condBr 0 2 [5] 1 [5] }
      , { params := [.v128]
          ops := [.isaRaw (SimdRawKey.fcvtIntF64 true false 0b10#2).toRawId [0]]
          term := .ret [0] }
      , { params := [.v128]
          ops := [.isaRaw (SimdRawKey.fcvtIntF64 true false 0b11#2).toRawId [0]]
          term := .ret [0] } ] }

private theorem fp64KernelA_checkArm64Atom :
    checkArm64Atom fp64KernelAtomA fp64CcTable fp64HintsA fp64KernelFn = true := by
  decide +kernel

private theorem fp64KernelA_checkAtomNoTpidr :
    checkAtomNoTpidr fp64KernelAtomA fp64HintsA = true := by
  decide +kernel

private theorem fp64KernelB_checkArm64Atom :
    checkArm64Atom fp64KernelAtomB fp64CcTable fp64HintsB fp64KernelFn = true := by
  decide +kernel

private theorem fp64KernelB_checkAtomNoTpidr :
    checkAtomNoTpidr fp64KernelAtomB fp64HintsB = true := by
  decide +kernel

private theorem fp64KernelA_abiLowerSoundTermNoTpidr
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded fp64KernelAtomA pl)
    (hVen : ctx ⊢ AtomVeneersLoaded fp64KernelAtomA pl) :
    Arm64AbiLowerSoundTermNoTpidr (fun _ => False) (pl.atomAddr fp64KernelAtomA.id) ctx envCtx
      fp64Cc 0 .sysv fp64KernelFn :=
  arm64AtomBridge_abiLowerSoundTermNoTpidr (fun _ => False) fp64KernelAtomA pl ctx
    fp64CcTable fp64Cc fp64HintsA fp64KernelFn envCtx
    rfl (fun _ h => h) hCode hVen
    fp64KernelA_checkArm64Atom fp64KernelA_checkAtomNoTpidr
    (fun _ _ _ _ h => nomatch h)

private theorem fp64KernelB_abiLowerSoundTermNoTpidr
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded fp64KernelAtomB pl)
    (hVen : ctx ⊢ AtomVeneersLoaded fp64KernelAtomB pl) :
    Arm64AbiLowerSoundTermNoTpidr (fun _ => False) (pl.atomAddr fp64KernelAtomB.id) ctx envCtx
      fp64Cc 0 .sysv fp64KernelFn :=
  arm64AtomBridge_abiLowerSoundTermNoTpidr (fun _ => False) fp64KernelAtomB pl ctx
    fp64CcTable fp64Cc fp64HintsB fp64KernelFn envCtx
    rfl (fun _ h => h) hCode hVen
    fp64KernelB_checkArm64Atom fp64KernelB_checkAtomNoTpidr
    (fun _ _ _ _ h => nomatch h)

/-! ## 4. Mode-3 `RelV4Sim` Coupling (Zero IEEE-754 Math Spec) -/

/-- Relational input coupling: identical `(x0, x1)` integer arguments and identical `MemState`. -/
@[expose] public def fp64RIn
    (argsA : List Val) (memA : MemState) (argsB : List Val) (memB : MemState) : Prop :=
  ∃ x0 x1 : BitVec 64,
    argsA = [.int .w64 x0, .int .w64 x1] ∧ argsB = argsA ∧ memA = memB

/-- Pure relational output coupling: identical return values and identical final memory. -/
@[expose] public def fp64ROut
    (retsA : List Val) (memA' : MemState) (retsB : List Val) (memB' : MemState) : Prop :=
  retsA = retsB ∧ memA' = memB'

private theorem rawEval_mk {cfg : Arm64CallCfg} {k : SimdRawKey} {args outs : List Val}
    (hTbl : ∃ eff timing retTys, arm64RawSimdTable k.toRawId = some (eff, timing, retTys))
    (hNe : k.toRawId ≠ 0x118)
    (hEv : arm64RawSimdEval k.toRawId args = some outs) :
    (arm64RawSimdV4RawEval cfg).eval k.toRawId args outs :=
  ⟨SimdRawKey.toRawId_ge_0x100 k, hNe, hTbl, hEv⟩

/-- Single big-step evaluation of `fp64KernelFn` for arbitrary `(x0, x1)` without unfolding
    any IEEE-754 arithmetic definitions. -/
private theorem fp64Kernel_bigStep
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (x0 x1 : BitVec 64) (mem : MemState) :
    ∃ rets : List Val,
      V4BlockBigStep arm64V4Arch envCtx cfg ab
        (V4CalleeEval.empty arm64V4Arch envCtx) (arm64RawSimdV4RawEval cfg)
        fp64KernelFn 0 [.int .w64 x0, .int .w64 x1] mem rets mem ∧
      (∀ (envCtx' : Arm64EnvCtx) (ab' : AllocaId → BitVec 64),
        V4BlockBigStep arm64V4Arch envCtx' cfg ab'
          (V4CalleeEval.empty arm64V4Arch envCtx') (arm64RawSimdV4RawEval cfg)
          fp64KernelFn 0 [.int .w64 x0, .int .w64 x1] mem rets mem) := by
  let d0 : BitVec 128 := (evalFixedToFp64_64 false 2 x0).zeroExtend 128
  let d1 : BitVec 128 := (evalIntToFp64_64 false x1).zeroExtend 128
  let d2a : BitVec 128 := (evalFp2Op64 0b0010#4 (d0.truncate 64) (d1.truncate 64)).zeroExtend 128
  let d2b : BitVec 128 := (evalFp2Op64 0b0011#4 (d2a.truncate 64) (d0.truncate 64)).zeroExtend 128
  let d2c : BitVec 128 := (evalFp1Op64 0b001010#6 (d2b.truncate 64)).zeroExtend 128
  let ps : PState := evalFpCmp64 false (d2c.truncate 64) 0#64
  have hStep0 : ∀ (ec : Arm64EnvCtx) (ab0 : AllocaId → BitVec 64),
      V4OpsBigStep arm64V4Arch ec cfg ab0
        (V4CalleeEval.empty arm64V4Arch ec) (arm64RawSimdV4RawEval cfg)
        fp64KernelFn.blocks[0].ops [.int .w64 x1, .int .w64 x0] mem
        [.bool (ps.n ^^ ps.v), .bool ps.v, .bool ps.c, .bool ps.z, .bool ps.n,
         .v128 d2c, .v128 d2b, .v128 d2a, .v128 d1, .v128 d0, .int .w64 x1, .int .w64 x0] mem := by
    intro ec ab0
    refine .cons (.isaRaw (rawEval_mk ⟨_, _, _, rfl⟩ (by decide) rfl)) ?_
    refine .cons (.isaRaw (rawEval_mk ⟨_, _, _, rfl⟩ (by decide) rfl)) ?_
    refine .cons (.isaRaw (rawEval_mk ⟨_, _, _, rfl⟩ (by decide) rfl)) ?_
    refine .cons (.isaRaw (rawEval_mk ⟨_, _, _, rfl⟩ (by decide) rfl)) ?_
    refine .cons (.isaRaw (rawEval_mk ⟨_, _, _, rfl⟩ (by decide) rfl)) ?_
    refine .cons (.isaRaw (rawEval_mk ⟨_, _, _, rfl⟩ (by decide) rfl)) ?_
    refine .cons .pure .nil
  cases hCond : (ps.n ^^ ps.v) with
  | true =>
      let res : BitVec 64 := evalFpToInt64_64 false 0b11#2 (d2c.truncate 64)
      have hAll : ∀ (ec : Arm64EnvCtx) (ab0 : AllocaId → BitVec 64),
          V4BlockBigStep arm64V4Arch ec cfg ab0
            (V4CalleeEval.empty arm64V4Arch ec) (arm64RawSimdV4RawEval cfg)
            fp64KernelFn 0 [.int .w64 x0, .int .w64 x1] mem [.int .w64 res] mem := by
        intro ec ab0
        refine .jump (nextBlk := 2) (nextArgs := [.v128 d2c]) (memMid := mem)
          ⟨fp64KernelFn.blocks[0], _, rfl, hStep0 ec ab0,
            V4TermStep.condBr_true (by simp [envGet, Val.asBool, hCond])⟩
          (.ret ⟨fp64KernelFn.blocks[2], _, rfl,
            .cons (.isaRaw (rawEval_mk ⟨_, _, _, rfl⟩ (by decide) rfl)) .nil,
            V4TermStep.ret⟩)
      exact ⟨[.int .w64 res], hAll envCtx ab, hAll⟩
  | false =>
      let res : BitVec 64 := evalFpToInt64_64 false 0b10#2 (d2c.truncate 64)
      have hAll : ∀ (ec : Arm64EnvCtx) (ab0 : AllocaId → BitVec 64),
          V4BlockBigStep arm64V4Arch ec cfg ab0
            (V4CalleeEval.empty arm64V4Arch ec) (arm64RawSimdV4RawEval cfg)
            fp64KernelFn 0 [.int .w64 x0, .int .w64 x1] mem [.int .w64 res] mem := by
        intro ec ab0
        refine .jump (nextBlk := 1) (nextArgs := [.v128 d2c]) (memMid := mem)
          ⟨fp64KernelFn.blocks[0], _, rfl, hStep0 ec ab0,
            V4TermStep.condBr_false (by simp [envGet, Val.asBool, hCond])⟩
          (.ret ⟨fp64KernelFn.blocks[1], _, rfl,
            .cons (.isaRaw (rawEval_mk ⟨_, _, _, rfl⟩ (by decide) rfl)) .nil,
            V4TermStep.ret⟩)
      exact ⟨[.int .w64 res], hAll envCtx ab, hAll⟩

/-- **Mode-3 `RelV4Sim` FP64 Kernel Equivalence (Zero Manual IEEE-754 Math Spec)**:
    Identical `f64` V4 IR pipelines cancel directly via `V4RawEval` determinism. -/
public theorem fp64Kernel_relSim
    (envCtxA envCtxB : Arm64EnvCtx) (abA abB : AllocaId → BitVec 64)
    (onExitB : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop) :
    RelV4Sim arm64V4Arch envCtxA envCtxB { tlsBase := 0#64 } { tlsBase := 0#64 } abA abB
      (V4CalleeEval.empty arm64V4Arch envCtxA)
      (arm64RawSimdV4RawEval { tlsBase := 0#64 })
      fp64KernelFn fp64KernelFn onExitB fp64RIn fp64ROut := by
  refine relV4Sim_of_blockSim (fun argsA memA argsB memB hIn => ?_)
  rcases hIn with ⟨x0, x1, rfl, rfl, rfl⟩
  obtain ⟨rets, hBigA, hBigAll⟩ :=
    fp64Kernel_bigStep envCtxA { tlsBase := 0#64 } abA x0 x1 memA
  refine ⟨rets, memA, hBigA, ?_⟩
  have hBigB := hBigAll envCtxB abB
  have hWpB := wpBlockTerm_of_v4BlockBigStep_frame
    (tailPost := relPostB arm64V4Arch arm64V4Arch.logic.emp fp64ROut rets memA)
    (onExit := onExitB) arm64V4Arch.logic.emp hBigB
  refine arm64V4Arch.logic.entails_trans hWpB (wpBlockTerm_mono _ _ _ _ _ _ ?_
    (fun _ => arm64V4Arch.logic.entails_refl _) (fun _ _ h => h) _ _)
  intro rs
  let L := arm64V4Arch.logic
  dsimp only [relPostB]
  refine L.sepConj_mono (L.entails_refl _) (L.pure_sepConj_elim_left fun hrs => ?_)
  subst hrs
  exact L.entails_trans
    (L.pure_sepConj_intro_left (⟨rfl, rfl⟩ : fp64ROut rs memA rs memA) (L.entails_refl _))
    (L.sepExistsT_intro (fun memB' =>
      L.sepConj (L.pure (fp64ROut rs memA rs memB')) (interp (L := L) memB')) memA)

/-! ## 5. Ground Machine-Level Mode-3 Lifting -/

/-- **Mode-3 Ground Machine-Level FP64 Kernel Coupling**:
    Lifts `fp64KernelAtomA` (`d0..d2`) and `fp64KernelAtomB` (`d4..d6`) together with
    `fp64Kernel_relSim` into coupled ground `Steps Program.pureMem` / `StepReaches Program.pureMem`
    transitions with `retsA = retsB ∧ memA' = memB'` and zero manual IEEE-754 math specification. -/
public theorem fp64Kernel_syncKernel_ground
    {s0A s0B : State} {plA plB : LinkPlacement}
    {hA_pre hA_frame hB_pre hB_frame : GroundHeap}
    {frozenDomA frozenDomB : BitVec 64 → Bool}
    {ctxA ctxB : SepProp} [SepPersistent ctxA] [SepPersistent ctxB]
    {envCtxA envCtxB : Arm64EnvCtx} {capA capB : Nat} {memA0 memB0 : MemState}
    (hCodeA : ctxA ⊢ CodeAtomLoaded fp64KernelAtomA plA)
    (hVenA : ctxA ⊢ AtomVeneersLoaded fp64KernelAtomA plA)
    (hCodeB : ctxB ⊢ CodeAtomLoaded fp64KernelAtomB plB)
    (hVenB : ctxB ⊢ AtomVeneersLoaded fp64KernelAtomB plB)
    (hrunA : s0A.status = .Running) (hpcA : s0A.pc = plA.atomAddr fp64KernelAtomA.id)
    (hvaA : UserVaMappedMem s0A.mem) (hsigA : SigStateInvState s0A)
    (hspA : (MachineRegs.ofState s0A).sp.toNat % 16 = 0)
    (hdA : hA_pre.Disjoint hA_frame) (hmA : (hA_pre.union hA_frame).Matches s0A.mem)
    (hfrozenA : ∀ a, frozenDomA a = true →
      (s0A.mem.perm a = some Perm.rx ∨ s0A.mem.perm a = some Perm.ro) ∧
      s0A.mem.isLazyFree a = false)
    (hctxA : memPool s0A.mem frozenDomA ⊢ |==> ctxA)
    (hpreA : GroundHoldsAt s0A hA_pre
      (StackBelow (MachineRegs.ofState s0A).sp capA ∗ interp (L := arm64V4Arch.logic) memA0))
    (hrunB : s0B.status = .Running) (hpcB : s0B.pc = plB.atomAddr fp64KernelAtomB.id)
    (hvaB : UserVaMappedMem s0B.mem) (hsigB : SigStateInvState s0B)
    (hspB : (MachineRegs.ofState s0B).sp.toNat % 16 = 0)
    (hdB : hB_pre.Disjoint hB_frame) (hmB : (hB_pre.union hB_frame).Matches s0B.mem)
    (hfrozenB : ∀ a, frozenDomB a = true →
      (s0B.mem.perm a = some Perm.rx ∨ s0B.mem.perm a = some Perm.ro) ∧
      s0B.mem.isLazyFree a = false)
    (hctxB : memPool s0B.mem frozenDomB ⊢ |==> ctxB)
    (hpreB : GroundHoldsAt s0B hB_pre
      (StackBelow (MachineRegs.ofState s0B).sp capB ∗ interp (L := arm64V4Arch.logic) memB0))
    (hIn : fp64RIn (readCallConvArgs fp64Cc (MachineRegs.ofState s0A)) memA0
                   (readCallConvArgs fp64Cc (MachineRegs.ofState s0B)) memB0) :
    ∃ (retsA : List Val) (memA' : MemState) (sA' : State) (hA_post : GroundHeap),
      Steps Program.pureMem s0A sA' ∧
      sA'.status = .Running ∧
      sA'.pc = (MachineRegs.ofState s0A).x30 ∧
      CalleeSavedPreservedFor .sysv (MachineRegs.ofState s0A) (MachineRegs.ofState sA') ∧
      readCallConvRets fp64Cc (MachineRegs.ofState sA') = retsA ∧
      hA_post.Disjoint hA_frame ∧
      (hA_post.union hA_frame).Matches sA'.mem ∧
      GroundHoldsAt sA' hA_post
        (StackBelow (MachineRegs.ofState s0A).sp capA ∗ interp (L := arm64V4Arch.logic) memA') ∧
      StepReaches Program.pureMem (fun sB' =>
        ∃ (hB_post : GroundHeap) (memB' : MemState),
          sB'.status = .Running ∧
          sB'.pc = (MachineRegs.ofState s0B).x30 ∧
          CalleeSavedPreservedFor .sysv (MachineRegs.ofState s0B) (MachineRegs.ofState sB') ∧
          fp64ROut retsA memA' (readCallConvRets fp64Cc (MachineRegs.ofState sB')) memB' ∧
          hB_post.Disjoint hB_frame ∧
          (hB_post.union hB_frame).Matches sB'.mem ∧
          GroundHoldsAt sB' hB_post
            (StackBelow (MachineRegs.ofState s0B).sp capB ∗ interp (L := arm64V4Arch.logic) memB')) s0B := by
  have hLowerA := fp64KernelA_abiLowerSoundTermNoTpidr plA ctxA envCtxA hCodeA hVenA
  have hLowerB := fp64KernelB_abiLowerSoundTermNoTpidr plB ctxB envCtxB hCodeB hVenB
  have hSimUnif :
      RelV4SimUniform arm64V4Arch envCtxA envCtxB { tlsBase := 0#64 } { tlsBase := 0#64 }
        (V4CalleeEval.empty arm64V4Arch envCtxA)
        (arm64RawSimdV4RawEval { tlsBase := 0#64 })
        fp64KernelFn fp64KernelFn (allocaRes fp64KernelFn.allocas) (fun _ _ => False)
        fp64RIn fp64ROut :=
    relV4SimUniform_of_relV4Sim_noAllocas (abA := fun _ => 0#64) (abB := fun _ => 0#64)
      (by decide) (by decide)
      (fp64Kernel_relSim envCtxA envCtxB (fun _ => 0#64) (fun _ => 0#64) (fun _ _ => False))
  exact bigStep_syncKernel_v4_noTpidr
    hrunA hpcA hvaA hsigA hspA (Nat.zero_le capA) hdA hmA hfrozenA hctxA hpreA
    hrunB hpcB hvaB hsigB hspB (Nat.zero_le capB) hdB hmB hfrozenB hctxB hpreB
    hLowerA hLowerB hSimUnif hIn

end Equivalence.Testing.HybridV4Fp64Pilot
