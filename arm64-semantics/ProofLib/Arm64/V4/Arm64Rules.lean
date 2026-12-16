/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.L1.Sim
public import ProofLib.Arm64.V4.Arm64L0Machine
public import ProofLib.Arm64.V4.Arm64RulesAlu
public import ProofLib.Arm64.V4.Arm64RulesFlags
public import ProofLib.Arm64.V4.Arm64RulesMem
public import ProofLib.Arm64.V4.Arm64RulesCtrl
public import ProofLib.Arm64.V4.Arm64RulesSimdMem

import ProofLib.IPM.Dsl

/-!
# Unified AArch64 `L0 → L1` Instruction & Block Lowering Checker (`ProofLib.Arm64.V4.Arm64Rules`)

Combines the four semantic AArch64 rule modules into a unified, `decide +kernel`-reducible
instruction- and block-level lowering checker and proves `ProofLib.V4.L1.BlockSimOk` for both
`LeakModel.erased` and `LeakModel.traced`:

- `Arm64RulesAlu`: ALU, shifts, bitfields, move-wide, `MUL`/`MADD`/`MSUB`, `UDIV`/`SDIV`
  (emitting `.divOp` in traced mode), `NOP`/`HINT`/`BARRIER`, `MRS TPIDR_EL0` → `tlsBase`,
  and pure `Arm64Raw` islands (`.ditSafe`, `.leakInputs`, fail-closed `.varTime` in `.traced`).
- `Arm64RulesFlags`: exploded-flag ops (`ADDS`, `SUBS`, `CMP`, `CMN`, `ANDS`, `BICS`, `TST`,
  `ADC`/`ADCS`, `SBC`/`SBCS` with `boolNot` carry-polarity bridge, `CCMP`/`CCMN`) and
  branchless `CSEL`/`CSINC`/`CSINV`/`CSNEG`.
- `Arm64RulesMem`: scalar loads/stores, `LDP`/`STP`, `[sp + imm]` spill demotion (`allocaAddr`),
  multi-SP prologue/epilogue (`SUB`/`ADD SP, SP, #imm`), `LDXR` → `loadAtm`, `STXR` → `storeExcl`,
  `ADR`/`ADRP`, and fused 2-instruction `ADRP`+`ADD` → `symAddr`.
- `Arm64RulesCtrl`: `B`, `B.cond`, `CBZ`/`CBNZ`, `TBZ`/`TBNZ`, `RET`, `BRK`/`UDF` → `unreachable`,
  fallthrough `Term.br`, whitelisted `SVC #0` syscalls, and `BL`/`BLR`/tail-call rules.

- **Layer / Role**: AArch64 V4 L0 → L1 unified rules (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
-/

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1
open AtomSep.IPM

public section

namespace ProofLib.Arm64.V4

/-! ## 1. Unified Single-Instruction Lowering Checker -/

/-- Zero-assumption proof of `Arm64SimdBitcastOk` from `Arm64Raw` + `Arm64RawSimd` for all 8
    `.ditSafe` scalar↔`v128` bitcast `RawId`s (`0x100..0x107`). -/
theorem arm64SimdBitcastOk_proof : Arm64SimdBitcastOk where
  fromTable sz r h := by
    cases sz <;> simp only [v128FromRawId?, Option.some.injEq, reduceCtorEq] at h <;>
      subst h <;> exact ⟨.pureDet, rfl⟩
  fromRel cfg sz w r v hw hr := by
    cases sz <;> simp only [simdScalarW?, v128FromRawId?, Option.some.injEq, reduceCtorEq] at hw hr <;>
      subst hw hr
    · exact (arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr (arm64RawSimdRel_scalarToV128 .w8 v)
    · exact (arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr (arm64RawSimdRel_scalarToV128 .w16 v)
    · exact (arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr (arm64RawSimdRel_scalarToV128 .w32 v)
    · exact (arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr (arm64RawSimdRel_scalarToV128 .w64 v)
  toTable sz w r hw hr := by
    cases sz <;> simp only [simdScalarW?, v128ToRawId?, Option.some.injEq, reduceCtorEq] at hw hr <;>
      subst hw hr <;> exact ⟨.pureDet, rfl⟩
  toRel cfg sz w r v hw hr := by
    cases sz <;> simp only [simdScalarW?, v128ToRawId?, Option.some.injEq, reduceCtorEq] at hw hr <;>
      subst hw hr
    · exact (arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr (arm64RawSimdRel_v128ToScalar .w8 v)
    · exact (arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr (arm64RawSimdRel_v128ToScalar .w16 v)
    · exact (arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr (arm64RawSimdRel_v128ToScalar .w32 v)
    · exact (arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr (arm64RawSimdRel_v128ToScalar .w64 v)

/-- Decidable single-instruction AArch64 → V4 L1 checker dispatching across ALU/islands,
    exploded-flag/branchless-select, scalar memory/SP-adjust/PC-relative rules, and
    SIMD single-register loads/stores (`B8`/`H16`/`S32`/`D64`/`Q128`). -/
@[expose] def checkArm64Insn (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState) (ops : List Op) :
    Option Arm64StepState :=
  match checkArm64AluInsn lm cc insn st ops with
  | some st' => some st'
  | none =>
      match checkArm64FlagsInsn lm cc insn st ops with
      | some st' => some st'
      | none =>
          match checkArm64MemInsn lm cc pc insn st ops with
          | some st' => some st'
          | none => checkArm64SimdMemInsn lm cc insn st ops

/-- Parameterized soundness of `checkArm64Insn` over `arm64L0MachineOpt useTpidr`. -/
theorem checkArm64Insn_soundOpt (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (insn : Instr) (st st' : Arm64StepState)
    (ops : List Op)
    (hChk : checkArm64Insn lm cc pc insn st ops = some st')
    (hNoTp : useTpidr = false → insnUsesTpidr insn = false) :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) insn st st' ops := by
  unfold checkArm64Insn at hChk
  cases hAlu : checkArm64AluInsn lm cc insn st ops with
  | some st1 =>
      rw [hAlu] at hChk
      cases hChk
      exact checkArm64AluInsn_soundOpt useTpidr lm ctx cc pc insn st st' ops hAlu hNoTp
  | none =>
      rw [hAlu] at hChk
      cases hFlg : checkArm64FlagsInsn lm cc insn st ops with
      | some st2 =>
          rw [hFlg] at hChk
          cases hChk
          exact checkArm64FlagsInsn_soundOpt useTpidr lm ctx cc pc insn st st' ops hFlg
      | none =>
          rw [hFlg] at hChk
          cases hMem : checkArm64MemInsn lm cc pc insn st ops with
          | some st3 =>
              rw [hMem] at hChk
              cases hChk
              exact checkArm64MemInsn_soundOpt useTpidr lm ctx cc pc insn st st' ops hMem
          | none =>
              rw [hMem] at hChk
              exact checkArm64SimdMemInsn_soundOpt useTpidr lm ctx cc pc insn st st' ops
                arm64SimdBitcastOk_proof hChk

/-- Soundness of `checkArm64Insn`: every accepted instruction satisfies `Arm64InsnSimOk`. -/
theorem checkArm64Insn_sound (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64Insn lm cc pc insn st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) insn st st' ops :=
  checkArm64Insn_soundOpt true lm ctx cc pc insn st st' ops hChk (fun h => by cases h)

/-! ## 2. Greedy Prefix Splitter for Instruction-to-Op-Slice Partitioning -/

/-- Find the shortest prefix `ops1` of `revPref.reverse ++ rest` accepted by `checkArm64Insn`,
    returning `(st', ops1, ops2)` with `ops1 ++ ops2 = revPref.reverse ++ rest`. -/
@[expose] def findArm64InsnSplitAux (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState)
    (revPref : List Op) : List Op → Option (Arm64StepState × List Op × List Op)
  | [] =>
      let pref := revPref.reverse
      match checkArm64Insn lm cc pc insn st pref with
      | some st' => some (st', pref, [])
      | none => none
  | op :: more =>
      let pref := revPref.reverse
      match checkArm64Insn lm cc pc insn st pref with
      | some st' => some (st', pref, op :: more)
      | none => findArm64InsnSplitAux lm cc pc insn st (op :: revPref) more

/-- Top-level prefix splitter for `checkArm64Insn`. -/
@[expose] def findArm64InsnSplit (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState) (ops : List Op) :
    Option (Arm64StepState × List Op × List Op) :=
  findArm64InsnSplitAux lm cc pc insn st [] ops

private theorem findArm64InsnSplitAux_sound (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st st' : Arm64StepState)
    (revPref rest ops1 ops2 : List Op)
    (h : findArm64InsnSplitAux lm cc pc insn st revPref rest = some (st', ops1, ops2)) :
    checkArm64Insn lm cc pc insn st ops1 = some st' ∧ ops1 ++ ops2 = revPref.reverse ++ rest := by
  induction rest generalizing revPref with
  | nil =>
      unfold findArm64InsnSplitAux at h
      dsimp only at h
      cases hChk : checkArm64Insn lm cc pc insn st revPref.reverse with
      | none => rw [hChk] at h; cases h
      | some st1 =>
          rw [hChk] at h
          cases h
          exact ⟨hChk, rfl⟩
  | cons op more ih =>
      unfold findArm64InsnSplitAux at h
      dsimp only at h
      cases hChk : checkArm64Insn lm cc pc insn st revPref.reverse with
      | some st1 =>
          rw [hChk] at h
          cases h
          exact ⟨hChk, rfl⟩
      | none =>
          rw [hChk] at h
          have ⟨h1, h2⟩ := ih (op :: revPref) h
          refine ⟨h1, ?_⟩
          rw [h2]
          simp [List.reverse_cons, List.append_assoc]

theorem findArm64InsnSplit_sound (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st st' : Arm64StepState) (ops ops1 ops2 : List Op)
    (h : findArm64InsnSplit lm cc pc insn st ops = some (st', ops1, ops2)) :
    checkArm64Insn lm cc pc insn st ops1 = some st' ∧ ops1 ++ ops2 = ops :=
  findArm64InsnSplitAux_sound lm cc pc insn st st' [] ops ops1 ops2 h

/-! ## 3. Basic-Block Lowering Checker & `BlockSimOk` Proof -/

/-- Decidable recursive block-body checker walking `(pc, insn)` pairs from `curPc` against
    `remOps` and `term`:
    - Supports fused 2-instruction `ADRP`+`ADD` → `symAddr` (4-op guarded slice);
    - Supports all single-instruction ALU / flags / CSEL / memory / SP-adjust / `LDXR` /
      `MRS TPIDR_EL0` / pure `Arm64Raw` island rules via `findArm64InsnSplit`;
    - Supports all block terminators (`B`, `B.cond`, `CBZ`/`CBNZ`, `TBZ`/`TBNZ`, `RET`,
      `BRK`/`UDF`, exiting `SVC #0`) via `checkArm64Term`;
    - Supports fallthrough blocks (`Term.br` with 0 trailing branch insns) via
      `checkArm64Fallthrough`. -/
@[expose] def checkArm64BlockPairs (lm : LeakModel) (cc : CallConv Arm64Loc)
    (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (curPc : BitVec 64) (st : Arm64StepState) (remOps : List Op) (term : Term) :
    List (BitVec 64 × Instr) → Bool
  | [] =>
      checkArm64Fallthrough mcfg entryLocs blkSpOff blkSaved blkRetState curPc st remOps term
  | [(pc, insn)] =>
      if pc != curPc then false
      else if checkArm64Term cc mcfg entryLocs blkSpOff blkSaved blkRetState
          pc insn st remOps term then true
      else
        match findArm64InsnSplit lm cc pc insn st remOps with
        | none => false
        | some (st', _ops1, ops2) =>
            checkArm64Fallthrough mcfg entryLocs blkSpOff blkSaved blkRetState
              (pc + 4#64) st' ops2 term
  | (pc1, insn1) :: (pc2, insn2) :: rest =>
      if pc1 != curPc then false
      else
        match (if pc2 == pc1 + 4#64 then
                 checkArm64AdrpAddPair cc pc1 insn1 insn2 st (remOps.take 4)
               else none) with
        | some st' =>
            checkArm64BlockPairs lm cc mcfg entryLocs blkSpOff blkSaved blkRetState
              (pc1 + 8#64) st' (remOps.drop 4) term rest
        | none =>
            match findArm64InsnSplit lm cc pc1 insn1 st remOps with
            | none => false
            | some (st', _ops1, ops2) =>
                checkArm64BlockPairs lm cc mcfg entryLocs blkSpOff blkSaved blkRetState
                  (pc1 + 4#64) st' ops2 term ((pc2, insn2) :: rest)

/-- Decidable whole-block checker for a `(mb, blk)` pair in `mcfg`, verifying that:
    1. `mcfg.blocks[blkId]? == some mb` (so `arm64CfgCode mcfg` supplies `arm64BlockCode mb`),
    2. `mb.staticPcs.length == mb.insns.length`, and
    3. `checkArm64BlockPairs` accepts `(mb.staticPcs.zip mb.insns)` from the block's entry
       `Arm64StepState` (`entryLocs blkId`, `blkSpOff blkId`, `blkSaved blkId`,
       `blkRetState blkId`, `blkSpills blkId`). -/
@[expose] def checkArm64Block (lm : LeakModel) (cc : CallConv Arm64Loc)
    (mcfgCode mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkSpills : BlockId → List SpillSlotDesc)
    (blkId : BlockId) (mb : MachBlock Instr) (blk : V4Block) : Bool :=
  match mcfgCode.blocks[blkId]? with
  | none => false
  | some mbCode =>
      (mbCode.addr == mb.addr) &&
      (mbCode.staticPcs.length == mbCode.insns.length) &&
      checkArm64BlockPairs lm cc mcfg entryLocs blkSpOff blkSaved blkRetState
        mbCode.addr
        { locMap := entryLocs blkId
          spOffset := blkSpOff blkId
          savedMap := blkSaved blkId
          retState := blkRetState blkId
          spills := blkSpills blkId }
        blk.ops blk.term (mbCode.staticPcs.zip mbCode.insns)

/-- Helper resource folding decoded-instruction witnesses over a `(pc, insn)` list. -/
@[expose] def arm64PairsCode (ps : List (BitVec 64 × Instr)) : AtomSep.SepProp :=
  ps.foldr (fun p acc => arm64DecodedAt p.1 p.2 ∗ acc) AtomSep.emp

private theorem l1Ctx_dup_extract {lm : LeakModel} {ctx P : AtomSep.SepProp}
    (h : ctx ⊢ P) :
    l1Ctx arm64L0Machine lm ctx ⊢ (l1Ctx arm64L0Machine lm ctx ∗ P) := by
  dsimp only [l1Ctx]
  ipm enter as [hPers, hDit]
  have hDup : AtomSep.pers ctx ⊢ (AtomSep.pers ctx ∗ P) :=
    AtomSep.IPM.instIpmLogicAtomSep.entails_trans
      (AtomSep.IPM.IsPersistent.dup (L := AtomSep.IPM.instIpmLogicAtomSep)
        (hp := AtomSep.IPM.instIsPersistentPers (L := AtomSep.IPM.instIpmLogicAtomSep) ctx)
        (AtomSep.pers ctx))
      (AtomSep.IPM.instIpmLogicAtomSep.sepConj_mono
        (AtomSep.IPM.instIpmLogicAtomSep.entails_refl _)
        (AtomSep.IPM.instIpmLogicAtomSep.entails_trans
          (AtomSep.IPM.instIpmLogicAtomSep.pers_elim ctx) h))
  ipm have [hPers', hP] consuming hPers by hDup
  ipm frame!

private theorem arm64_sim_insn_append
    {lm : LeakModel} {ctx : AtomSep.SepProp} {cc : CallConv Arm64Loc}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fs : FrameState Arm64Loc}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : Instr} {st st' : Arm64StepState}
    {ops1 ops2 : List Op} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {k : List Val → AtomSep.SepProp}
    {cont : BitVec 64 → AtomSep.SepProp}
    (h1 : Arm64InsnSimOk lm ctx cc pc nextPc insn st st' ops1)
    (h2 : ∀ (s' : _root_.Arm64.State) (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      (l1Ctx arm64L0Machine lm ctx ∗
        L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops2 env' k) ⊢
      arm64L0Machine.wpAtEff onExit nextPc cont)
    (hMode : ctx ⊢ arm64ModeCtx lm)
    (hCode : ctx ⊢ arm64DecodedAt pc insn) :
    (l1Ctx arm64L0Machine lm ctx ∗
      L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit (ops1 ++ ops2) env k) ⊢
    arm64L0Machine.wpAtEff onExit pc cont := by
  refine sim_ops_append arm64L0Machine lm ctx envCtx cfg cc
    (fs.withSpOffset st.spOffset) (fs.withSpOffset st'.spOffset) rfl
    onExit pc nextPc st.locMap st'.locMap st.savedMap st'.savedMap st.retState st'.retState
    ops1 ops2 env tr s k cont ?_ h2
  have hStep :
      (l1Ctx arm64L0Machine lm ctx ∗
        arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
        L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
          st.locMap st.savedMap st.retState env tr s ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops1 env
          (fun env' => wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops2 env' k)) ⊢
      arm64L0Machine.wpAtEffAt onExit pc nextPc
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st'.spOffset)
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗
          wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops2 env' k) :=
    h1 envCtx cfg fs onExit env tr s
      (fun env' => wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops2 env' k)
  dsimp only [FrameState.withSpOffset]
  ipm enter as [hCtx, hRel, hWp]
  ipm have [hCtx1, hM] consuming hCtx by l1Ctx_dup_extract hMode
  ipm have [hCtx2, hD] consuming hCtx1 by l1Ctx_dup_extract hCode
  ipm goal apply by hStep
  ipm frame!
  ipm goal exact hRel

private theorem arm64_sim_pair_append
    {lm : LeakModel} {ctx : AtomSep.SepProp} {cc : CallConv Arm64Loc}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fs : FrameState Arm64Loc}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {insn1 insn2 : Instr} {st st' : Arm64StepState}
    {ops1 ops2 : List Op} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {k : List Val → AtomSep.SepProp}
    {cont : BitVec 64 → AtomSep.SepProp}
    (h1 : checkArm64AdrpAddPair cc pc insn1 insn2 st ops1 = some st')
    (h2 : ∀ (s' : _root_.Arm64.State) (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      (l1Ctx arm64L0Machine lm ctx ∗
        L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops2 env' k) ⊢
      arm64L0Machine.wpAtEff onExit (pc + 8#64) cont)
    (hMode : ctx ⊢ arm64ModeCtx lm)
    (hCode1 : ctx ⊢ arm64DecodedAt pc insn1)
    (hCode2 : ctx ⊢ arm64DecodedAt (pc + 4#64) insn2) :
    (l1Ctx arm64L0Machine lm ctx ∗
      L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit (ops1 ++ ops2) env k) ⊢
    arm64L0Machine.wpAtEff onExit pc cont := by
  refine sim_ops_append arm64L0Machine lm ctx envCtx cfg cc
    (fs.withSpOffset st.spOffset) (fs.withSpOffset st'.spOffset) rfl
    onExit pc (pc + 8#64) st.locMap st'.locMap st.savedMap st'.savedMap st.retState st'.retState
    ops1 ops2 env tr s k cont ?_ h2
  have hStep := checkArm64AdrpAddPair_sound lm ctx cc pc insn1 insn2 st st' ops1 h1
    envCtx cfg fs onExit env tr s
    (fun env' => wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops2 env' k)
  dsimp only [FrameState.withSpOffset]
  ipm enter as [hCtx, hRel, hWp]
  ipm have [hCtx1, hM] consuming hCtx by l1Ctx_dup_extract hMode
  ipm have [hCtx2, hD1] consuming hCtx1 by l1Ctx_dup_extract hCode1
  ipm have [hCtx3, hD2] consuming hCtx2 by l1Ctx_dup_extract hCode2
  ipm goal apply by hStep
  ipm frame!
  ipm goal exact hRel

private theorem arm64PairsCode_head {p : BitVec 64 × Instr} {rest : List (BitVec 64 × Instr)} :
    arm64PairsCode (p :: rest) ⊢ arm64DecodedAt p.1 p.2 := by
  dsimp only [arm64PairsCode, List.foldr]
  ipm enter as [h, _]
  ipm goal exact h

private theorem arm64PairsCode_tail {p : BitVec 64 × Instr} {rest : List (BitVec 64 × Instr)} :
    arm64PairsCode (p :: rest) ⊢ arm64PairsCode rest := by
  dsimp only [arm64PairsCode, List.foldr]
  ipm enter as [_, h]
  ipm goal exact h

private theorem checkArm64BlockPairs_sound
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkId : BlockId) (term : Term)
    (hMode : ctx ⊢ arm64ModeCtx lm)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (jump : BlockId → List Val → AtomSep.SepProp) (cont : BitVec 64 → AtomSep.SepProp)
    (hJump : ∀ (tgt : BlockId) (tgtArgs : List Val) (tgtMb : MachBlock Instr)
        (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
      tgt ∈ termTargets term →
      mcfg.blocks[tgt]? = some tgtMb →
      (l1Ctx arm64L0Machine lm ctx ∗
        L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset (blkSpOff tgt))
          (entryLocs tgt) (blkSaved tgt) (blkRetState tgt) tgtArgs.reverse tr' s' ∗
        jump tgt tgtArgs) ⊢
      arm64L0Machine.wpAtEff onExit tgtMb.addr cont)
    (hExit : ∀ pc', L1ExitRel arm64L0Machine lm cfg cc fs post tailPost pc' ⊢ cont pc') :
    ∀ (ps : List (BitVec 64 × Instr)) (curPc : BitVec 64) (st : Arm64StepState)
      (remOps : List Op) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
      (s : _root_.Arm64.State),
      (ctx ⊢ arm64PairsCode ps) →
      checkArm64BlockPairs lm cc mcfg entryLocs blkSpOff blkSaved blkRetState
        curPc st remOps term ps = true →
      (l1Ctx arm64L0Machine lm ctx ∗
        L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
          st.locMap st.savedMap st.retState env tr s ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit remOps env fun env' =>
          wpTerm arm64V4Arch lm envCtx blkId jump post tailPost term env') ⊢
      arm64L0Machine.wpAtEff onExit curPc cont := by
  intro ps
  suffices hAll : ∀ (n : Nat) (ps : List (BitVec 64 × Instr)), ps.length ≤ n →
      ∀ (curPc : BitVec 64) (st : Arm64StepState)
        (remOps : List Op) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
        (s : _root_.Arm64.State),
        (ctx ⊢ arm64PairsCode ps) →
        checkArm64BlockPairs lm cc mcfg entryLocs blkSpOff blkSaved blkRetState
          curPc st remOps term ps = true →
        (l1Ctx arm64L0Machine lm ctx ∗
          L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
            st.locMap st.savedMap st.retState env tr s ∗
          wpOps arm64V4Arch lm envCtx cfg fs.ab onExit remOps env fun env' =>
            wpTerm arm64V4Arch lm envCtx blkId jump post tailPost term env') ⊢
        arm64L0Machine.wpAtEff onExit curPc cont from
    hAll ps.length ps (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
      intro ps hLe curPc st remOps env tr s _hCode hChk
      cases ps with
      | nil =>
          simp only [checkArm64BlockPairs] at hChk
          exact checkArm64Fallthrough_sound lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
            blkId curPc st remOps term hChk envCtx cfg fs post tailPost onExit jump cont
            env tr s hJump
      | cons _ _ => simp at hLe
  | succ n ih =>
    intro ps hLe curPc st remOps env tr s hCode hChk
    match ps with
    | [] =>
        simp only [checkArm64BlockPairs] at hChk
        exact checkArm64Fallthrough_sound lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
          blkId curPc st remOps term hChk envCtx cfg fs post tailPost onExit jump cont
          env tr s hJump
    | [(pc, insn)] =>
        simp only [checkArm64BlockPairs] at hChk
        by_cases hPc : pc = curPc
        · subst hPc
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hChk
          by_cases hTerm : checkArm64Term cc mcfg entryLocs blkSpOff blkSaved blkRetState
              pc insn st remOps term = true
          · have hTermSim := checkArm64Term_sound lm ctx cc mcfg entryLocs blkSpOff blkSaved
              blkRetState blkId pc insn st remOps term hTerm
              envCtx cfg fs post tailPost onExit jump cont env tr s hJump hExit
            have hCodeHead : ctx ⊢ arm64DecodedAt pc insn :=
              AtomSep.IPM.instIpmLogicAtomSep.entails_trans hCode arm64PairsCode_head
            ipm enter as [hCtx, hRel, hWp]
            ipm have [hCtx1, hM] consuming hCtx by l1Ctx_dup_extract hMode
            ipm have [hCtx2, hD] consuming hCtx1 by l1Ctx_dup_extract hCodeHead
            ipm goal apply by hTermSim
            ipm frame!
          · simp only [hTerm, Bool.false_eq_true, ↓reduceIte] at hChk
            cases hSplit : findArm64InsnSplit lm cc pc insn st remOps with
            | none => rw [hSplit] at hChk; cases hChk
            | some r =>
                rcases r with ⟨st', ops1, ops2⟩
                rw [hSplit] at hChk
                have ⟨hInsn, hApp⟩ := findArm64InsnSplit_sound lm cc pc insn st st' remOps ops1 ops2 hSplit
                rw [← hApp]
                have hCodeHead : ctx ⊢ arm64DecodedAt pc insn :=
                  AtomSep.IPM.instIpmLogicAtomSep.entails_trans hCode arm64PairsCode_head
                exact arm64_sim_insn_append
                  (checkArm64Insn_sound lm ctx cc pc insn st st' ops1 hInsn)
                  (fun s' env' tr' =>
                    checkArm64Fallthrough_sound lm ctx cc mcfg entryLocs blkSpOff blkSaved
                      blkRetState blkId (pc + 4#64) st' ops2 term hChk
                      envCtx cfg fs post tailPost onExit jump cont env' tr' s' hJump)
                  hMode hCodeHead
        · have hNe : (pc != curPc) = true := bne_iff_ne.mpr hPc
          simp [hNe] at hChk
    | (pc1, insn1) :: (pc2, insn2) :: rest =>
        simp only [checkArm64BlockPairs] at hChk
        by_cases hPc : pc1 = curPc
        · subst hPc
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hChk
          have hCode1 : ctx ⊢ arm64DecodedAt pc1 insn1 :=
            AtomSep.IPM.instIpmLogicAtomSep.entails_trans hCode arm64PairsCode_head
          have hCodeTail1 : ctx ⊢ arm64PairsCode ((pc2, insn2) :: rest) :=
            AtomSep.IPM.instIpmLogicAtomSep.entails_trans hCode arm64PairsCode_tail
          cases hPair : (if pc2 == pc1 + 4#64 then
              checkArm64AdrpAddPair cc pc1 insn1 insn2 st (remOps.take 4) else none) with
          | some st' =>
              rw [hPair] at hChk
              have hPc2 : pc2 = pc1 + 4#64 := by
                by_cases h : pc2 == pc1 + 4#64
                · exact eq_of_beq h
                · simp [h] at hPair
              subst hPc2
              simp only [beq_self_eq_true, ↓reduceIte] at hPair
              have hCode2 : ctx ⊢ arm64DecodedAt (pc1 + 4#64) insn2 :=
                AtomSep.IPM.instIpmLogicAtomSep.entails_trans hCodeTail1 arm64PairsCode_head
              have hCodeTail2 : ctx ⊢ arm64PairsCode rest :=
                AtomSep.IPM.instIpmLogicAtomSep.entails_trans hCodeTail1 arm64PairsCode_tail
              have hApp : remOps.take 4 ++ remOps.drop 4 = remOps := List.take_append_drop 4 remOps
              rw [← hApp]
              exact arm64_sim_pair_append hPair
                (fun s' env' tr' =>
                  ih rest (by simp only [List.length_cons] at hLe; omega)
                    (pc1 + 8#64) st' (remOps.drop 4) env' tr' s' hCodeTail2 hChk)
                hMode hCode1 hCode2
          | none =>
              rw [hPair] at hChk
              cases hSplit : findArm64InsnSplit lm cc pc1 insn1 st remOps with
              | none => rw [hSplit] at hChk; cases hChk
              | some r =>
                  rcases r with ⟨st', ops1, ops2⟩
                  rw [hSplit] at hChk
                  have ⟨hInsn, hApp⟩ :=
                    findArm64InsnSplit_sound lm cc pc1 insn1 st st' remOps ops1 ops2 hSplit
                  rw [← hApp]
                  exact arm64_sim_insn_append
                    (checkArm64Insn_sound lm ctx cc pc1 insn1 st st' ops1 hInsn)
                    (fun s' env' tr' =>
                      ih ((pc2, insn2) :: rest) (by simp only [List.length_cons] at hLe ⊢; omega)
                        (pc1 + 4#64) st' ops2 env' tr' s' hCodeTail1 hChk)
                    hMode hCode1
        · have hNe : (pc1 != curPc) = true := bne_iff_ne.mpr hPc
          simp [hNe] at hChk

/-- Main block-simulation soundness theorem: whenever `checkArm64Block` returns `true` for a
    block `(blkId, mb, blk)` in `mcfg`, `BlockSimOk` holds over `arm64L0Machine` with context
    `arm64CfgCtx lm mcfg` in both `LeakModel.erased` and `LeakModel.traced`. -/
theorem checkArm64Block_sound (lm : LeakModel) (cc : CallConv Arm64Loc)
    (mcfgCode mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkSpills : BlockId → List SpillSlotDesc)
    (blkId : BlockId) (mb : MachBlock Instr) (blk : V4Block)
    (hChk : checkArm64Block lm cc mcfgCode mcfg entryLocs blkSpOff blkSaved blkRetState blkSpills
      blkId mb blk = true) :
    BlockSimOk arm64L0Machine lm (arm64CfgCtx lm mcfgCode) cc mcfg
      entryLocs blkSpOff blkSaved blkRetState blkId mb blk := by
  unfold checkArm64Block at hChk
  cases hMb : mcfgCode.blocks[blkId]? with
  | none => rw [hMb] at hChk; cases hChk
  | some mbCode =>
      rw [hMb] at hChk
      simp only [Bool.and_eq_true, beq_iff_eq] at hChk
      rcases hChk with ⟨⟨hAddr, _hLen⟩, hPairs⟩
      intro envCtx cfg fs post tailPost onExit jump cont args tr s hJump hExit
      rw [← hAddr]
      refine sim_blockEntry arm64L0Machine lm (arm64CfgCtx lm mcfgCode) cfg cc
        (fs.withSpOffset (blkSpOff blkId)) (entryLocs blkId) (blkSaved blkId) (blkRetState blkId)
        args.reverse tr s blkId rfl
        (wpOps arm64V4Arch lm envCtx cfg fs.ab onExit blk.ops args.reverse fun env' =>
          wpTerm arm64V4Arch lm envCtx blkId jump post tailPost blk.term env')
        onExit mbCode.addr cont ?_
      have hMode : arm64CfgCtx lm mcfgCode ⊢ arm64ModeCtx lm := by
        dsimp only [arm64CfgCtx]
        ipm enter as [hM, _]
        ipm goal exact hM
      have hCode : arm64CfgCtx lm mcfgCode ⊢ arm64PairsCode (mbCode.staticPcs.zip mbCode.insns) := by
        dsimp only [arm64CfgCtx, arm64PairsCode]
        ipm enter as [_, hCfg]
        ipm goal apply by arm64CfgCode_extract_block hMb
        ipm goal exact hCfg
      exact checkArm64BlockPairs_sound lm (arm64CfgCtx lm mcfgCode) cc mcfg
        entryLocs blkSpOff blkSaved blkRetState blkId blk.term
        hMode envCtx cfg fs post tailPost onExit jump cont hJump hExit
        (mbCode.staticPcs.zip mbCode.insns) mbCode.addr
        { locMap := entryLocs blkId
          spOffset := blkSpOff blkId
          savedMap := blkSaved blkId
          retState := blkRetState blkId
          spills := blkSpills blkId }
        blk.ops args.reverse tr s hCode hPairs

/-! ## 4. Non-Exiting `SVC #0` Block Checker (`onExit = fun _ _ => False`) -/

/-- Single-instruction checker extending `checkArm64Insn` with non-exiting Linux syscalls
    (`SVC #0` → `[.syscall nrVar sysArgs]`) for subroutine verification (`onExit = False`). -/
@[expose] def checkArm64NoExitInsn (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState) (ops : List Op) :
    Option Arm64StepState :=
  match checkArm64Insn lm cc pc insn st ops with
  | some st' => some st'
  | none =>
      match insn, ops with
      | .system false 0#16, [.syscall nrVar sysArgs] =>
          let lm' := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) Arm64Loc.x0 0
          let stNext : Arm64StepState := { st with locMap := lm' }
          if checkArm64SvcNoExitInsn cc insn st stNext [.syscall nrVar sysArgs] then some stNext
          else none
      | _, _ => none

theorem checkArm64NoExitInsn_sound (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64NoExitInsn lm cc pc insn st ops = some st')
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp) :
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab (fun _ _ => False) ops env k) ⊢
    arm64L0Machine.wpAtEffAt (fun _ _ => False) pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        k env') := by
  unfold checkArm64NoExitInsn at hChk
  cases hBase : checkArm64Insn lm cc pc insn st ops with
  | some st1 =>
      rw [hBase] at hChk
      cases hChk
      exact checkArm64Insn_sound lm ctx cc pc insn st st' ops hBase
        envCtx cfg fs (fun _ _ => False) env tr s k
  | none =>
      rw [hBase] at hChk
      dsimp only at hChk
      split at hChk
      · rename_i nrVar sysArgs
        split at hChk
        · rename_i hSvc
          cases hChk
          exact checkArm64SvcNoExitInsn_sound lm ctx cc pc
            (.system false 0#16) st _ [.syscall nrVar sysArgs] hSvc
            envCtx cfg fs env tr s k
        · cases hChk
      · cases hChk

end ProofLib.Arm64.V4

end
