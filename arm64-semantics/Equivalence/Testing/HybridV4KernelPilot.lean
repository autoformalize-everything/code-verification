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
# Pilot 3 (Mode 3): 2:1 Unrolled ProofLib V4 SSA IR Coupling

End-to-end Mode-3 relational equivalence pilot coupling two real AArch64 `CodeAtom` kernels—a 1x
scalar memory-summing loop (`scalarKernelAtom`) and a 2x unrolled version (`unrolledKernelAtom`)—
directly at the ProofLib V4 SSA IR level with **zero functional math specification**, and lifting
the coupling to ground `Steps Program.pureMem` (on `A`) + `StepReaches Program.pureMem` (on `B`).

- **Layer / Role**: `Equivalence` testing / pilot (`Role::Proof`, `0` TCB).
- **Key Exports**:
  - `pilot3_v4_relSim_2to1`: 2:1 `RelV4Sim` via `relV4BlockSim_loop` (`2` iterations of
    `scalarKernelFn` per `1` iteration of `unrolledKernelFn`, output relation
    `retsA = retsB ∧ memA' = memB'`).
  - `pilot3_v4_syncKernel_ground`: ground machine-level Mode-3 lifting via
    `arm64AtomBridge_abiLowerSoundTermNoTpidr`, `relV4SimUniform_of_relV4Sim_noAllocas`, and
    `bigStep_syncKernel_v4_noTpidr`.
-/

set_option autoImplicit false

namespace Equivalence.Testing.HybridV4KernelPilot

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.Shallow ProofLib.Arm64.V4
open Equivalence.Proofs

/-! ## 1. Real AArch64 `CodeAtom`s & Calling Convention -/

/-- Encode a list of 32-bit AArch64 instruction words into little-endian bytes. -/
@[expose] public def words32ToBytesLE (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap fun w =>
    [ w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8 ]

/-- AAPCS64 calling convention for `(x0 = acc, x1 = count, x2 = ptr) -> x0`. -/
@[expose] public def kernelCc : CallConv Arm64Loc :=
  aapcs64CallConv 3 1 0 0 false

private def kernelCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf [(0, kernelCc)]

/-- Scalar 1x loop atom (`(x0=acc, x1=count, x2=ptr) -> x0`), no relocs/stack/`tpidr`/`SVC`:
    `0x00: cbz x1, #24`, `0x04: ldr x3, [x2]`, `0x08: add x0, x0, x3`,
    `0x0c: add x2, x2, #8`, `0x10: sub x1, x1, #1`, `0x14: b #-20`, `0x18: ret`. -/
@[expose] public def scalarKernelAtom : CodeAtom :=
  { id := { unit := "pilot3", idx := 0 }
    debugName := "pilot3_sum_scalar"
    align := 4
    bytes := words32ToBytesLE
      [ 0xB40000C1#32, 0xF9400043#32, 0x8B030000#32, 0x91002042#32
      , 0xD1000421#32, 0x17FFFFFB#32, 0xD65F03C0#32 ]
    relocs := [] }

/-- 2x unrolled loop atom (`(x0=acc, x1=pairs, x2=ptr) -> x0`), no relocs/stack/`tpidr`/`SVC`:
    `0x00: cbz x1, #32`, `0x04: ldr x3, [x2]`, `0x08: ldr x4, [x2, #8]`,
    `0x0c: add x0, x0, x3`, `0x10: add x0, x0, x4`, `0x14: add x2, x2, #16`,
    `0x18: sub x1, x1, #1`, `0x1c: b #-28`, `0x20: ret`. -/
@[expose] public def unrolledKernelAtom : CodeAtom :=
  { id := { unit := "pilot3", idx := 1 }
    debugName := "pilot3_sum_unrolled2"
    align := 4
    bytes := words32ToBytesLE
      [ 0xB4000101#32, 0xF9400043#32, 0xF9400444#32, 0x8B030000#32, 0x8B040000#32
      , 0x91004042#32, 0xD1000421#32, 0x17FFFFF9#32, 0xD65F03C0#32 ]
    relocs := [] }

/-! ## 2. ProofLib V4 SSA IR & Kernel-Checked Cert 1 + `NoTpidr` -/

private def mkKernelHints (bodyLen exitOff : Nat) : Arm64AtomHints :=
  let locs3 := @LocMap.ofParams Arm64Loc arm64LocDecEq kernelCc.argLocs
  let savedAll := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp kernelCc
  { frameSize := 0, maxCalleeStack := 0, chunks := [], spills := [], callees := []
    blocks :=
      [ { off := 0, insnsLen := 1, entryLocs := locs3, spOff := 0,
          saved := savedAll, retState := .inReg, freeSlots := [] }
      , { off := 4, insnsLen := bodyLen, entryLocs := locs3, spOff := 0,
          saved := savedAll, retState := .inReg, freeSlots := [] }
      , { off := exitOff, insnsLen := 1, entryLocs := [(.x 0, 0)], spOff := 0,
          saved := savedAll, retState := .inReg, freeSlots := [] } ] }

private def scalarKernelHints : Arm64AtomHints := mkKernelHints 5 24
private def unrolledKernelHints : Arm64AtomHints := mkKernelHints 7 32

/-- V4 SSA IR for `scalarKernelAtom`. -/
@[expose] public def scalarKernelFn : V4Fn :=
  { cc := 0, entry := 0, allocas := []
    blocks :=
      [ { params := [.int .w64, .int .w64, .int .w64]
          ops := [.pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [2, 0]]
          term := .condBr 0 2 [4] 1 [4, 3, 2] }
      , { params := [.int .w64, .int .w64, .int .w64]
          ops :=
            [ .load .w64 0, .pure (.bin .add .w64) [3, 0]
            , .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [3, 0]
            , .pure (.const .w64 1#64) [], .pure (.bin .sub .w64) [6, 0] ]
          term := .br 0 [4, 0, 2] }
      , { params := [.int .w64], ops := [], term := .ret [0] } ] }

/-- V4 SSA IR for `unrolledKernelAtom`. -/
@[expose] public def unrolledKernelFn : V4Fn :=
  { cc := 0, entry := 0, allocas := []
    blocks :=
      [ { params := [.int .w64, .int .w64, .int .w64]
          ops := [.pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [2, 0]]
          term := .condBr 0 2 [4] 1 [4, 3, 2] }
      , { params := [.int .w64, .int .w64, .int .w64]
          ops :=
            [ .load .w64 0, .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [2, 0]
            , .load .w64 0, .pure (.bin .add .w64) [6, 3], .pure (.bin .add .w64) [0, 1]
            , .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [7, 0]
            , .pure (.const .w64 1#64) [], .pure (.bin .sub .w64) [10, 0] ]
          term := .br 0 [4, 0, 2] }
      , { params := [.int .w64], ops := [], term := .ret [0] } ] }

private theorem scalarKernel_checkArm64Atom :
    checkArm64Atom scalarKernelAtom kernelCcTable scalarKernelHints scalarKernelFn = true := by
  decide +kernel

private theorem scalarKernel_checkAtomNoTpidr :
    checkAtomNoTpidr scalarKernelAtom scalarKernelHints = true := by
  decide +kernel

private theorem unrolledKernel_checkArm64Atom :
    checkArm64Atom unrolledKernelAtom kernelCcTable unrolledKernelHints unrolledKernelFn = true := by
  decide +kernel

private theorem unrolledKernel_checkAtomNoTpidr :
    checkAtomNoTpidr unrolledKernelAtom unrolledKernelHints = true := by
  decide +kernel

private theorem scalarKernel_abiLowerSoundTermNoTpidr
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded scalarKernelAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded scalarKernelAtom pl) :
    Arm64AbiLowerSoundTermNoTpidr (fun _ => False) (pl.atomAddr scalarKernelAtom.id) ctx envCtx
      kernelCc 0 .sysv scalarKernelFn :=
  arm64AtomBridge_abiLowerSoundTermNoTpidr (fun _ => False) scalarKernelAtom pl ctx
    kernelCcTable kernelCc scalarKernelHints scalarKernelFn envCtx
    rfl (fun _ h => h) hCode hVen
    scalarKernel_checkArm64Atom scalarKernel_checkAtomNoTpidr
    (fun _ _ _ _ h => nomatch h)

private theorem unrolledKernel_abiLowerSoundTermNoTpidr
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded unrolledKernelAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded unrolledKernelAtom pl) :
    Arm64AbiLowerSoundTermNoTpidr (fun _ => False) (pl.atomAddr unrolledKernelAtom.id) ctx envCtx
      kernelCc 0 .sysv unrolledKernelFn :=
  arm64AtomBridge_abiLowerSoundTermNoTpidr (fun _ => False) unrolledKernelAtom pl ctx
    kernelCcTable kernelCc unrolledKernelHints unrolledKernelFn envCtx
    rfl (fun _ h => h) hCode hVen
    unrolledKernel_checkArm64Atom unrolledKernel_checkAtomNoTpidr
    (fun _ _ _ _ h => nomatch h)

/-! ## 3. 2:1 Relational V4 Simulation (`RelV4Sim`, Zero Math Spec) -/

/-- Loop-header coupling invariant parameterized by remaining 2x-unrolled iteration count `n`:
    `argsA = [acc, 2*n, ptr]`, `argsB = [acc, n, ptr]`, identical well-sized `MemState`,
    and a live non-wrapping origin covering `[ptr, ptr + 16 * n)`. -/
@[expose] public def kernelLoopInv (n : Nat)
    (argsA : List Val) (memA : MemState) (argsB : List Val) (memB : MemState) : Prop :=
  ∃ (acc ptr : BitVec 64) (oid : OriginId) (o : Origin) (off : Nat),
    argsA = [.int .w64 acc, .int .w64 (BitVec.ofNat 64 (2 * n)), .int .w64 ptr] ∧
    argsB = [.int .w64 acc, .int .w64 (BitVec.ofNat 64 n), .int .w64 ptr] ∧
    memA = memB ∧ memA.WellSized ∧ 2 * n < 2 ^ 64 ∧
    memA.origins[oid]? = some (some o) ∧ o.ext.NoWrap ∧
    off + 16 * n ≤ o.ext.len ∧ ptr = o.ext.base + BitVec.ofNat 64 off

/-- Input relation for the 2:1 unrolled kernel coupling (no mathematical sum spec). -/
@[expose] public def kernelRIn
    (argsA : List Val) (memA : MemState) (argsB : List Val) (memB : MemState) : Prop :=
  ∃ n, kernelLoopInv n argsA memA argsB memB

/-- Pure relational output coupling: identical return values and identical final memory. -/
@[expose] public def kernelROut
    (retsA : List Val) (memA' : MemState) (retsB : List Val) (memB' : MemState) : Prop :=
  retsA = retsB ∧ memA' = memB'

private theorem bv64_ofNat_ne_zero {m : Nat} (hpos : 0 < m) (hlt : m < 2 ^ 64) :
    (BitVec.ofNat 64 m == 0#64) = false := by
  rw [beq_eq_false_iff_ne]; intro h
  have hval := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hval
  omega

private theorem bv64_ofNat_sub_one {m : Nat} (hlt : m + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (m + 1) - 1#64 = BitVec.ofNat 64 m := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : m < 2 ^ 64)]
  omega

private theorem bv64_add_ofNat (b : BitVec 64) (off k : Nat) :
    b + BitVec.ofNat 64 off + BitVec.ofNat 64 k = b + BitVec.ofNat 64 (off + k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem wpBlockTerm_of_v4BlockStep_jump
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {callees : V4CalleeEval arm64V4Arch envCtx} {raws : V4RawEval arm64V4Arch cfg}
    {fn : V4Fn} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {F : SepProp} {b1 b2 : BlockId} {a1 a2 : List Val} {m1 m2 : MemState}
    (hStep : V4BlockStep arm64V4Arch envCtx cfg ab callees raws fn b1 a1 m1 (.jump b2 a2) m2)
    (hCont : arm64V4Arch.logic.Entails
      (arm64V4Arch.logic.sepConj (interp (L := arm64V4Arch.logic) m2) F)
      (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit b2 a2)) :
    arm64V4Arch.logic.Entails
      (arm64V4Arch.logic.sepConj (interp (L := arm64V4Arch.logic) m1) F)
      (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit b1 a1) := by
  rcases hStep with ⟨blk, env', hBlk, hOps, hTerm⟩
  exact wpBlockTerm_step_erased hBlk
    (wpOps_of_v4OpsBigStep hOps (wpTerm_of_v4TermStep hTerm hCont))

private theorem kernel_header_step_zero
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {callees : V4CalleeEval arm64V4Arch envCtx} {raws : V4RawEval arm64V4Arch cfg}
    {fn : V4Fn} (hBlk0 : fn.blocks[0]? = some scalarKernelFn.blocks[0])
    (hBlk2 : fn.blocks[2]? = some scalarKernelFn.blocks[2])
    (acc ptr : BitVec 64) (mem : MemState) :
    V4BlockBigStep arm64V4Arch envCtx cfg ab callees raws fn 0
      [.int .w64 acc, .int .w64 0#64, .int .w64 ptr] mem [.int .w64 acc] mem :=
  .jump (nextBlk := 2) (nextArgs := [.int .w64 acc]) (memMid := mem)
    ⟨scalarKernelFn.blocks[0], _, hBlk0, .cons .pure (.cons .pure .nil),
      V4TermStep.condBr_true rfl⟩
    (.ret ⟨scalarKernelFn.blocks[2], _, hBlk2, .nil, V4TermStep.ret⟩)

private theorem scalar_iter_reach
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {callees : V4CalleeEval arm64V4Arch envCtx} {raws : V4RawEval arm64V4Arch cfg}
    {acc ptr : BitVec 64} {cnt : Nat} {mem : MemState} {s : Slice}
    (hpos : 0 < cnt) (hlt : cnt < 2 ^ 64)
    (hres : Resolves mem.origins ptr 8 s) (hws : mem.WellSized) :
    let v := (mem.loadVal .w64 s).as64
    V4BlockReach arm64V4Arch envCtx cfg ab callees raws scalarKernelFn
      0 [.int .w64 acc, .int .w64 (BitVec.ofNat 64 cnt), .int .w64 ptr] mem
      0 [.int .w64 (acc + v), .int .w64 (BitVec.ofNat 64 (cnt - 1)), .int .w64 (ptr + 8#64)] mem := by
  have hne := bv64_ofNat_ne_zero hpos hlt
  have hsub : BitVec.ofNat 64 cnt - 1#64 = BitVec.ofNat 64 (cnt - 1) := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    simpa using bv64_ofNat_sub_one hlt
  obtain ⟨w, hw⟩ : ∃ w : BitVec 64, mem.loadVal .w64 s = .int .w64 w := ⟨_, rfl⟩
  have h01 : V4BlockStep arm64V4Arch envCtx cfg ab callees raws scalarKernelFn
      0 [.int .w64 acc, .int .w64 (BitVec.ofNat 64 cnt), .int .w64 ptr] mem
      (.jump 1 [.int .w64 acc, .int .w64 (BitVec.ofNat 64 cnt), .int .w64 ptr]) mem :=
    ⟨scalarKernelFn.blocks[0], _, rfl, .cons .pure (.cons .pure .nil),
      V4TermStep.condBr_false (by
        simp [evalCorePureOp, evalCmpPred, Val.asInt, Val.asBool, envGet, envGetList, hne])⟩
  have h10 : V4BlockStep arm64V4Arch envCtx cfg ab callees raws scalarKernelFn
      1 [.int .w64 acc, .int .w64 (BitVec.ofNat 64 cnt), .int .w64 ptr] mem
      (.jump 0 [.int .w64 (acc + w), .int .w64 (BitVec.ofNat 64 (cnt - 1)), .int .w64 (ptr + 8#64)]) mem := by
    refine ⟨scalarKernelFn.blocks[1], _, rfl,
      .cons (.load (s := s) (by simpa [envGet] using hres) hws)
        (.cons .pure (.cons .pure (.cons .pure (.cons .pure (.cons .pure .nil))))), ?_⟩
    change V4TermStep (.br 0 [4, 0, 2]) _ _
    simp [hw, evalCorePureOp, evalBinOp, Val.asInt, envGet, envGetList, hsub]
    exact V4TermStep.br
  simpa [hw] using V4BlockReach.step h01 (V4BlockReach.single h10)

private theorem unrolled_iter_steps
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {callees : V4CalleeEval arm64V4Arch envCtx} {raws : V4RawEval arm64V4Arch cfg}
    {acc ptr : BitVec 64} {k : Nat} {mem : MemState} {s0 s1 : Slice}
    (hlt : k + 1 < 2 ^ 64)
    (hres0 : Resolves mem.origins ptr 8 s0) (hres1 : Resolves mem.origins (ptr + 8#64) 8 s1)
    (hws : mem.WellSized) :
    let v0 := (mem.loadVal .w64 s0).as64
    let v1 := (mem.loadVal .w64 s1).as64
    V4BlockStep arm64V4Arch envCtx cfg ab callees raws unrolledKernelFn
      0 [.int .w64 acc, .int .w64 (BitVec.ofNat 64 (k + 1)), .int .w64 ptr] mem
      (.jump 1 [.int .w64 acc, .int .w64 (BitVec.ofNat 64 (k + 1)), .int .w64 ptr]) mem ∧
    V4BlockStep arm64V4Arch envCtx cfg ab callees raws unrolledKernelFn
      1 [.int .w64 acc, .int .w64 (BitVec.ofNat 64 (k + 1)), .int .w64 ptr] mem
      (.jump 0 [.int .w64 (acc + v0 + v1), .int .w64 (BitVec.ofNat 64 k), .int .w64 (ptr + 16#64)]) mem := by
  have hne := bv64_ofNat_ne_zero (Nat.succ_pos k) hlt
  have hsub := bv64_ofNat_sub_one hlt
  obtain ⟨w0, hw0⟩ : ∃ w : BitVec 64, mem.loadVal .w64 s0 = .int .w64 w := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ w : BitVec 64, mem.loadVal .w64 s1 = .int .w64 w := ⟨_, rfl⟩
  refine ⟨⟨unrolledKernelFn.blocks[0], _, rfl, .cons .pure (.cons .pure .nil),
    V4TermStep.condBr_false (by
      simp [evalCorePureOp, evalCmpPred, Val.asInt, Val.asBool, envGet, envGetList, hne])⟩, ?_⟩
  refine ⟨unrolledKernelFn.blocks[1], _, rfl,
    .cons (.load (s := s0) (by simpa [envGet] using hres0) hws)
      (.cons .pure (.cons .pure
        (.cons (.load (s := s1) (by simpa [evalCorePureOp, evalBinOp, Val.asInt, Val.as64, envGet, envGetList] using hres1) hws)
          (.cons .pure (.cons .pure (.cons .pure (.cons .pure (.cons .pure (.cons .pure .nil))))))))), ?_⟩
  change V4TermStep (.br 0 [4, 0, 2]) _ _
  simp [hw0, hw1, evalCorePureOp, evalBinOp, Val.asInt, Val.as64, envGet, envGetList, hsub]
  exact V4TermStep.br

/-- **2:1 V4 SSA IR Relational Simulation (Zero Math Spec)**:
    Couples `scalarKernelFn` (`2` iterations) against `unrolledKernelFn` (`1` iteration) via
    `Equivalence.Proofs.relV4BlockSim_loop`, proving `retsA = retsB ∧ memA' = memB'` without
    introducing any standalone mathematical specification of the sum. -/
public theorem pilot3_v4_relSim_2to1
    (envCtxA envCtxB : Arm64EnvCtx) (abA abB : AllocaId → BitVec 64)
    (onExitB : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop) :
    RelV4Sim arm64V4Arch envCtxA envCtxB { tlsBase := 0#64 } { tlsBase := 0#64 } abA abB
      (V4CalleeEval.empty arm64V4Arch envCtxA)
      (V4RawEval.empty arm64V4Arch { tlsBase := 0#64 })
      scalarKernelFn unrolledKernelFn onExitB kernelRIn kernelROut := by
  let cfg0 : Arm64CallCfg := { tlsBase := 0#64 }
  let cA := V4CalleeEval.empty arm64V4Arch envCtxA
  let rA := V4RawEval.empty arm64V4Arch cfg0
  let cB := V4CalleeEval.empty arm64V4Arch envCtxB
  let rB := V4RawEval.empty arm64V4Arch cfg0
  refine relV4Sim_of_blockSim (relV4BlockSim_loop kernelLoopInv ?_)
  intro n argsA memA argsB memB hInv
  rcases hInv with ⟨acc, ptr, oid, o, off, rfl, rfl, rfl, hws, hlt2n, ho, hnw, hlen, hptr⟩
  cases n with
  | zero =>
    refine Or.inl ⟨[.int .w64 acc], memA,
      kernel_header_step_zero (fn := scalarKernelFn) rfl rfl acc ptr memA, ?_⟩
    have hBigB : V4BlockBigStep arm64V4Arch envCtxB cfg0 abB cB rB unrolledKernelFn
        0 [.int .w64 acc, .int .w64 0#64, .int .w64 ptr] memA [.int .w64 acc] memA :=
      kernel_header_step_zero (fn := unrolledKernelFn) rfl rfl acc ptr memA
    have hWpB := wpBlockTerm_of_v4BlockBigStep_frame
      (tailPost := relPostB arm64V4Arch arm64V4Arch.logic.emp kernelROut [.int .w64 acc] memA)
      (onExit := onExitB) arm64V4Arch.logic.emp hBigB
    refine arm64V4Arch.logic.entails_trans hWpB (wpBlockTerm_mono _ _ _ _ _ _ ?_
      (fun _ => arm64V4Arch.logic.entails_refl _) (fun _ _ h => h) _ _)
    intro rs
    let L := arm64V4Arch.logic
    dsimp only [relPostB]
    refine L.sepConj_mono (L.entails_refl _) (L.pure_sepConj_elim_left fun hrs => ?_)
    subst hrs
    exact L.entails_trans
      (L.pure_sepConj_intro_left (⟨rfl, rfl⟩ : kernelROut [.int .w64 acc] memA [.int .w64 acc] memA)
        (L.entails_refl _))
      (L.sepExistsT_intro (fun memB' =>
        L.sepConj (L.pure (kernelROut [.int .w64 acc] memA [.int .w64 acc] memB'))
          (interp (L := L) memB')) memA)
  | succ k =>
    let s0 : Slice := ⟨oid, off, 8⟩
    let s1 : Slice := ⟨oid, off + 8, 8⟩
    have hres0 : Resolves memA.origins ptr 8 s0 := ⟨rfl, o, ho, hnw, by dsimp only [s0]; omega, hptr⟩
    have hres1 : Resolves memA.origins (ptr + 8#64) 8 s1 :=
      ⟨rfl, o, ho, hnw, by dsimp only [s1]; omega, by simpa [hptr] using bv64_add_ofNat o.ext.base off 8⟩
    let v0 := (memA.loadVal .w64 s0).as64
    let v1 := (memA.loadVal .w64 s1).as64
    have hA1 := scalar_iter_reach (envCtx := envCtxA) (cfg := cfg0) (ab := abA)
      (callees := cA) (raws := rA) (acc := acc) (cnt := 2 * (k + 1)) (by omega) hlt2n hres0 hws
    have hA2 := scalar_iter_reach (envCtx := envCtxA) (cfg := cfg0) (ab := abA)
      (callees := cA) (raws := rA) (acc := acc + v0) (cnt := 2 * k + 1) (by omega) (by omega) hres1 hws
    have hReachA : V4BlockReach arm64V4Arch envCtxA cfg0 abA cA rA scalarKernelFn
        0 [.int .w64 acc, .int .w64 (BitVec.ofNat 64 (2 * (k + 1))), .int .w64 ptr] memA
        0 [.int .w64 (acc + v0 + v1), .int .w64 (BitVec.ofNat 64 (2 * k)), .int .w64 (ptr + 16#64)] memA := by
      have hcnt1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      have hcnt2 : 2 * k + 1 - 1 = 2 * k := by omega
      have hPtr16 : ptr + 8#64 + 8#64 = ptr + 16#64 := by rw [BitVec.add_assoc]; rfl
      rw [hcnt1] at hA1; rw [hcnt2, hPtr16] at hA2
      exact hA1.trans hA2
    obtain ⟨hB01, hB10⟩ := unrolled_iter_steps (envCtx := envCtxB) (cfg := cfg0) (ab := abB)
      (callees := cB) (raws := rB) (acc := acc) (k := k) (by omega) hres0 hres1 hws
    refine Or.inr ⟨k,
      [.int .w64 (acc + v0 + v1), .int .w64 (BitVec.ofNat 64 (2 * k)), .int .w64 (ptr + 16#64)], memA,
      [.int .w64 (acc + v0 + v1), .int .w64 (BitVec.ofNat 64 k), .int .w64 (ptr + 16#64)], memA,
      Nat.lt_succ_self k,
      ⟨acc + v0 + v1, ptr + 16#64, oid, o, off + 16, rfl, rfl, rfl, hws, by omega,
        ho, hnw, by omega, by simpa [hptr] using bv64_add_ofNat o.ext.base off 16⟩,
      hReachA, fun _ hCont => wpBlockTerm_of_v4BlockStep_jump hB01 (wpBlockTerm_of_v4BlockStep_jump hB10 hCont)⟩

/-! ## 4. Ground Machine-Level Mode 3 Lifting -/

/-- **Mode-3 Ground Machine-Level Coupling**:
    Lifts the Cert-1 + `NoTpidr` verified `scalarKernelAtom` and `unrolledKernelAtom` together with
    `pilot3_v4_relSim_2to1` into coupled ground `Steps Program.pureMem` (reference `A`) and
    `StepReaches Program.pureMem` (candidate `B`) transitions satisfying `kernelROut`
    (`retsA = retsB ∧ memA' = memB'`), with zero functional math specification. -/
public theorem pilot3_v4_syncKernel_ground
    {s0A s0B : State} {plA plB : LinkPlacement}
    {hA_pre hA_frame hB_pre hB_frame : GroundHeap}
    {frozenDomA frozenDomB : BitVec 64 → Bool}
    {ctxA ctxB : SepProp} [SepPersistent ctxA] [SepPersistent ctxB]
    {envCtxA envCtxB : Arm64EnvCtx} {capA capB : Nat} {memA0 memB0 : MemState}
    (hCodeA : ctxA ⊢ CodeAtomLoaded scalarKernelAtom plA)
    (hVenA : ctxA ⊢ AtomVeneersLoaded scalarKernelAtom plA)
    (hCodeB : ctxB ⊢ CodeAtomLoaded unrolledKernelAtom plB)
    (hVenB : ctxB ⊢ AtomVeneersLoaded unrolledKernelAtom plB)
    (hrunA : s0A.status = .Running) (hpcA : s0A.pc = plA.atomAddr scalarKernelAtom.id)
    (hvaA : UserVaMappedMem s0A.mem) (hsigA : SigStateInvState s0A)
    (hspA : (MachineRegs.ofState s0A).sp.toNat % 16 = 0)
    (hdA : hA_pre.Disjoint hA_frame) (hmA : (hA_pre.union hA_frame).Matches s0A.mem)
    (hfrozenA : ∀ a, frozenDomA a = true →
      (s0A.mem.perm a = some Perm.rx ∨ s0A.mem.perm a = some Perm.ro) ∧
      s0A.mem.isLazyFree a = false)
    (hctxA : memPool s0A.mem frozenDomA ⊢ |==> ctxA)
    (hpreA : GroundHoldsAt s0A hA_pre
      (StackBelow (MachineRegs.ofState s0A).sp capA ∗ interp (L := arm64V4Arch.logic) memA0))
    (hrunB : s0B.status = .Running) (hpcB : s0B.pc = plB.atomAddr unrolledKernelAtom.id)
    (hvaB : UserVaMappedMem s0B.mem) (hsigB : SigStateInvState s0B)
    (hspB : (MachineRegs.ofState s0B).sp.toNat % 16 = 0)
    (hdB : hB_pre.Disjoint hB_frame) (hmB : (hB_pre.union hB_frame).Matches s0B.mem)
    (hfrozenB : ∀ a, frozenDomB a = true →
      (s0B.mem.perm a = some Perm.rx ∨ s0B.mem.perm a = some Perm.ro) ∧
      s0B.mem.isLazyFree a = false)
    (hctxB : memPool s0B.mem frozenDomB ⊢ |==> ctxB)
    (hpreB : GroundHoldsAt s0B hB_pre
      (StackBelow (MachineRegs.ofState s0B).sp capB ∗ interp (L := arm64V4Arch.logic) memB0))
    (hIn : kernelRIn (readCallConvArgs kernelCc (MachineRegs.ofState s0A)) memA0
                     (readCallConvArgs kernelCc (MachineRegs.ofState s0B)) memB0) :
    ∃ (retsA : List Val) (memA' : MemState) (sA' : State) (hA_post : GroundHeap),
      Steps Program.pureMem s0A sA' ∧
      sA'.status = .Running ∧
      sA'.pc = (MachineRegs.ofState s0A).x30 ∧
      CalleeSavedPreservedFor .sysv (MachineRegs.ofState s0A) (MachineRegs.ofState sA') ∧
      readCallConvRets kernelCc (MachineRegs.ofState sA') = retsA ∧
      hA_post.Disjoint hA_frame ∧
      (hA_post.union hA_frame).Matches sA'.mem ∧
      GroundHoldsAt sA' hA_post
        (StackBelow (MachineRegs.ofState s0A).sp capA ∗ interp (L := arm64V4Arch.logic) memA') ∧
      StepReaches Program.pureMem (fun sB' =>
        ∃ (hB_post : GroundHeap) (memB' : MemState),
          sB'.status = .Running ∧
          sB'.pc = (MachineRegs.ofState s0B).x30 ∧
          CalleeSavedPreservedFor .sysv (MachineRegs.ofState s0B) (MachineRegs.ofState sB') ∧
          kernelROut retsA memA' (readCallConvRets kernelCc (MachineRegs.ofState sB')) memB' ∧
          hB_post.Disjoint hB_frame ∧
          (hB_post.union hB_frame).Matches sB'.mem ∧
          GroundHoldsAt sB' hB_post
            (StackBelow (MachineRegs.ofState s0B).sp capB ∗ interp (L := arm64V4Arch.logic) memB')) s0B := by
  have hLowerA := scalarKernel_abiLowerSoundTermNoTpidr plA ctxA envCtxA hCodeA hVenA
  have hLowerB := unrolledKernel_abiLowerSoundTermNoTpidr plB ctxB envCtxB hCodeB hVenB
  have hSimUnif :
      RelV4SimUniform arm64V4Arch envCtxA envCtxB { tlsBase := 0#64 } { tlsBase := 0#64 }
        (V4CalleeEval.empty arm64V4Arch envCtxA)
        (V4RawEval.empty arm64V4Arch { tlsBase := 0#64 })
        scalarKernelFn unrolledKernelFn (allocaRes unrolledKernelFn.allocas) (fun _ _ => False)
        kernelRIn kernelROut :=
    relV4SimUniform_of_relV4Sim_noAllocas (abA := fun _ => 0#64) (abB := fun _ => 0#64)
      (by decide) (by decide)
      (pilot3_v4_relSim_2to1 envCtxA envCtxB (fun _ => 0#64) (fun _ => 0#64) (fun _ _ => False))
  exact bigStep_syncKernel_v4_noTpidr
    hrunA hpcA hvaA hsigA hspA (Nat.zero_le capA) hdA hmA hfrozenA hctxA hpreA
    hrunB hpcB hvaB hsigB hspB (Nat.zero_le capB) hdB hmB hfrozenB hctxB hpreB
    hLowerA hLowerB hSimUnif hIn

end Equivalence.Testing.HybridV4KernelPilot
