/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.L1.Machine
public import ProofLib.Core.V4.L1.StateRel
public import ProofLib.Core.V4.L1.Prologue
public import ProofLib.Core.V4.L1.IslandCheck
public import ProofLib.Core.V4.L1.Sim
public import ProofLib.Core.V4.L1.Cert1
public import ProofLib.Core.Testing.V4.CiscFixture
public import ProofLib.Core.Testing.V4.L1CiscMachine

/-!
# ProofLib V4 Generic `L0 → L1` & Cert 1 End-to-End Regression Suite (`ProofLib.Core.Testing.V4.L1Tests`)

- **Layer / Role**: ISA-agnostic regression suite (`prooflib-core`, `Role::Testing`, zero
  target-ISA imports).
- **Coverage**:
  1. Pure-only `Op.isaRaw` island checking (`checkIsaIslandOp` + `checkIsaIslandOp_sound`) on
     `CiscFixture` across all 3 `RawTiming` classes (`.ditSafe`, `.leakInputs`, fail-closed
     `.varTime`) and both `RawEffect` classes (`.pureDet`, `.pureUndef`).
  2. Block-static PC skeletons, dynamic `LeakEvent` interleaving (`interleaveBlockTrace`),
     `ctTrace?` preservation, and zero-overhead `.erased` vs. persistent `ditOwn .discarded true`
     `.traced` contexts.
  3. First-class location-kill (`sim_killLoc`, `sim_killLocs`, `envMatches_killAll_writes`) and
     demonic untracked reads (`sim_readUntracked`, `sim_undefVal`).
  4. Multi-SP-adjust prologue carving & reclamation (`prologueShapeWf`, `applySpAdjusts_of_wf`,
     `carve_allocas_from_frame`, `reclaim_allocas_to_frame`), mid-prologue and settled spill
     demotion (`checkSpillDemote`, `evalCorePureOp_allocaAddr_eq_sp_disp`), and `retSlotRes`.
  5. End-to-end Cert 1 `L0 → L1` simulation on ALL 8 `CiscFixture` adversarial shapes plus the
     `Term.switch` / `Op.storeExcl` / `Term.unreachable` bonus shape across BOTH `LeakModel.erased`
     and `LeakModel.traced`, including:
     - Single-file `decide +kernel` certificates (`l0ToL1_sound_of_check_acyclic`);
     - Balanced sharded `ListForall2.append_zipIdx` certificates (`l0ToL1_sound_of_blocks_fuel`
       for cyclic `shape4_repMovsq`, `l0ToL1_sound_of_blocks_acyclic` for forward-acyclic
       `shape_switch_and_storeExcl`);
     - Full `L0 → L1 → L2` composition chaining Cert 1 with `shape2_insertBits_fold_refines`;
     - Fail-closed negative Cert 1 rejection of `.varTime` islands in `.traced` mode.
-/

set_option autoImplicit false

public section

namespace ProofLib.Core.Testing.V4.L1Tests

open AtomSep AtomSep.IPM ProofLib.V4 ProofLib.V4.L1
open ProofLib.Core.Testing.V4.CiscFixture ProofLib.Core.Testing.V4.L1CiscMachine

local instance (priority := high) : DecidableEq CiscLoc := ciscLocDecEq
local instance (priority := high) {Prop_ : Type} {L : IpmLogic Prop_} :
    DecidableEq (ciscArch L).Loc := ciscLocDecEq

/-! ## 1. Pure-Only `Op.isaRaw` Island Checker & Soundness (`ciscMachIslandSpec`) -/

/-- `.ditSafe` / `.pureDet` `aesRound` passes `checkIsaIslandOp` in BOTH `.erased` and `.traced`. -/
theorem island_aesRound_check (lm : LeakModel) :
    checkIsaIslandOp ciscMachIslandSpec lm
      (.island (.aesRound .xmm0 .xmm1))
      (LocMap.ofParams [.reg .xmm0, .reg .xmm1])
      (.isaRaw rawAesRound [1, 0]) =
    some (LocMap.pushLocs (LocMap.ofParams [.reg .xmm0, .reg .xmm1]) [.reg .xmm0]) := by
  cases lm <;> decide

/-- `.leakInputs` / `.pureDet` `div128Step` passes `checkIsaIslandOp` in BOTH `.erased` and `.traced`. -/
theorem island_div128Step_check (lm : LeakModel) :
    checkIsaIslandOp ciscMachIslandSpec lm
      (.island (.div128Step .rcx))
      (LocMap.ofParams [.reg .rdx, .reg .rax, .reg .rcx])
      (.isaRaw rawDiv128Step [2, 1, 0]) =
    some (LocMap.pushLocs (LocMap.ofParams [.reg .rdx, .reg .rax, .reg .rcx])
      [.reg .rax, .reg .rdx]) := by
  cases lm <;> decide

/-- `.ditSafe` / `.pureUndef` `bsfUndef` passes `checkIsaIslandOp` in BOTH `.erased` and `.traced`. -/
theorem island_bsfUndef_check (lm : LeakModel) :
    checkIsaIslandOp ciscMachIslandSpec lm
      (.island (.bsfUndef .rax .rdi))
      (LocMap.ofParams [.reg .rdi])
      (.isaRaw rawBsfUndef [0]) =
    some (LocMap.pushLocs (LocMap.ofParams [.reg .rdi]) [.reg .rax]) := by
  cases lm <;> decide

/-- `.varTime` / `.pureDet` `fpAdd` passes `checkIsaIslandOp` in `.erased` mode... -/
theorem island_fpAdd_check_erased :
    checkIsaIslandOp ciscMachIslandSpec .erased
      (.island (.fpAdd .xmm0 .xmm1))
      (LocMap.ofParams [.reg .xmm0, .reg .xmm1])
      (.isaRaw rawFpAdd [1, 0]) =
    some (LocMap.pushLocs (LocMap.ofParams [.reg .xmm0, .reg .xmm1]) [.reg .xmm0]) := by
  decide

/-- ...and fails closed (`none`) in `.traced` mode (both by `decide` and by generic theorem). -/
theorem island_fpAdd_rejects_traced :
    checkIsaIslandOp ciscMachIslandSpec .traced
      (.island (.fpAdd .xmm0 .xmm1))
      (LocMap.ofParams [.reg .xmm0, .reg .xmm1])
      (.isaRaw rawFpAdd [1, 0]) = none :=
  checkIsaIslandOp_rejects_varTime_traced ciscMachIslandSpec
    (r := rawFpAdd) (inLocs := [.reg .xmm0, .reg .xmm1]) (outLocs := [.reg .xmm0])
    (eff := .pureDet) (retTys := [.v128]) rfl rfl _ _

/-- Ineligible `rsp` operand is rejected by `checkIsaIslandOp` in both modes. -/
theorem island_rejects_rsp (lm : LeakModel) :
    checkIsaIslandOp ciscMachIslandSpec lm
      (.island (.div128Step .rsp))
      (LocMap.ofParams [.reg .rdx, .reg .rax, .reg .rsp])
      (.isaRaw rawDiv128Step [2, 1, 0]) = none := by
  cases lm <;> decide

/-- End-to-end polymorphic `checkIsaIslandOp_sound` on `aesRound`, `div128Step`, and `bsfUndef`
    across BOTH `.erased` and `.traced`, and on `fpAdd` in `.erased`. -/
theorem island_aesRound_sound {Prop_ : Type} (L : IpmLogic Prop_) (H : CiscMachineHooks Prop_ L)
    (B : IslandMachineBridge (ciscL0Machine L H) ciscMachIslandSpec)
    (lm : LeakModel) (ctx : Prop_) (envCtx : CiscEnvCtx Prop_) (cfg : CiscCallCfg)
    (cc : CallConv CiscLoc) (fs : FrameState CiscLoc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (pc nextPc : BitVec 64) (env : List Val) (tr : List (AsmCore.Effect CiscDivW))
    (s : CiscState) (k : List Val → Prop_)
    (hPres : cc.preservedLocs = ciscPreservedLocs)
    (hCond : B.stepCond lm ctx cfg pc nextPc (.island (.aesRound .xmm0 .xmm1)) s) :
    L.Entails
      (L.sepConj (l1Ctx (ciscL0Machine L H) lm ctx)
        (L.sepConj
          (L1StepRel (ciscL0Machine L H) lm cfg cc fs
            (LocMap.ofParams [.reg .xmm0, .reg .xmm1])
            (PreservedMap.allInReg (.reg .rsp) cc) .inReg env tr s)
          (wpOp (ciscArch L) lm envCtx cfg fs.ab onExit (.isaRaw rawAesRound [1, 0]) env k)))
      ((ciscL0Machine L H).wpAtEffAt onExit pc nextPc
        (L.sepExistsT fun s' => L.sepExistsT fun env' => L.sepExistsT fun tr' =>
          L.sepConj
            (L1StepRel (ciscL0Machine L H) lm cfg cc fs
              (LocMap.pushLocs (LocMap.ofParams [.reg .xmm0, .reg .xmm1]) [.reg .xmm0])
              (PreservedMap.allInReg (.reg .rsp) cc) .inReg env' tr' s')
            (k env'))) :=
  checkIsaIslandOp_sound (ciscL0Machine L H) ciscMachIslandSpec B lm ctx envCtx cfg cc fs onExit
    pc nextPc (.island (.aesRound .xmm0 .xmm1)) _ _
    (PreservedMap.allInReg (.reg .rsp) cc) .inReg (.isaRaw rawAesRound [1, 0]) env tr s k
    (island_aesRound_check lm)
    (by
      intro r inLocs outLocs hCls
      simp only [ciscMachIslandSpec, ciscClassifyDec, ciscIsXmm, Bool.and_self, ↓reduceIte] at hCls
      cases hCls
      refine ⟨?_, by cases hSlot : cc.callerReturnSlot <;> simp [retAddrDisjoint, ciscL0Machine, hSlot]⟩
      simp only [PreservedMap.allInReg, hPres]
      rfl)
    hCond

theorem island_bsfUndef_sound {Prop_ : Type} (L : IpmLogic Prop_) (H : CiscMachineHooks Prop_ L)
    (B : IslandMachineBridge (ciscL0Machine L H) ciscMachIslandSpec)
    (lm : LeakModel) (ctx : Prop_) (envCtx : CiscEnvCtx Prop_) (cfg : CiscCallCfg)
    (cc : CallConv CiscLoc) (fs : FrameState CiscLoc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (pc nextPc : BitVec 64) (env : List Val) (tr : List (AsmCore.Effect CiscDivW))
    (s : CiscState) (k : List Val → Prop_)
    (hPres : cc.preservedLocs = ciscPreservedLocs)
    (hCond : B.stepCond lm ctx cfg pc nextPc (.island (.bsfUndef .rax .rdi)) s) :
    L.Entails
      (L.sepConj (l1Ctx (ciscL0Machine L H) lm ctx)
        (L.sepConj
          (L1StepRel (ciscL0Machine L H) lm cfg cc fs (LocMap.ofParams [.reg .rdi])
            (PreservedMap.allInReg (.reg .rsp) cc) .inReg env tr s)
          (wpOp (ciscArch L) lm envCtx cfg fs.ab onExit (.isaRaw rawBsfUndef [0]) env k)))
      ((ciscL0Machine L H).wpAtEffAt onExit pc nextPc
        (L.sepExistsT fun s' => L.sepExistsT fun env' => L.sepExistsT fun tr' =>
          L.sepConj
            (L1StepRel (ciscL0Machine L H) lm cfg cc fs
              (LocMap.pushLocs (LocMap.ofParams [.reg .rdi]) [.reg .rax])
              (PreservedMap.allInReg (.reg .rsp) cc) .inReg env' tr' s')
            (k env'))) :=
  checkIsaIslandOp_sound (ciscL0Machine L H) ciscMachIslandSpec B lm ctx envCtx cfg cc fs onExit
    pc nextPc (.island (.bsfUndef .rax .rdi)) _ _
    (PreservedMap.allInReg (.reg .rsp) cc) .inReg (.isaRaw rawBsfUndef [0]) env tr s k
    (island_bsfUndef_check lm)
    (by
      intro r inLocs outLocs hCls
      simp only [ciscMachIslandSpec, ciscClassifyDec, ciscRegIdx, ciscIsXmm,
        show (0 != 7) = true by decide, show (5 != 7) = true by decide,
        Bool.not_false, Bool.and_self, ↓reduceIte] at hCls
      cases hCls
      refine ⟨?_, by cases hSlot : cc.callerReturnSlot <;> simp [retAddrDisjoint, ciscL0Machine, hSlot]⟩
      simp only [PreservedMap.allInReg, hPres]
      rfl)
    hCond

theorem island_fpAdd_sound_erased {Prop_ : Type} (L : IpmLogic Prop_) (H : CiscMachineHooks Prop_ L)
    (B : IslandMachineBridge (ciscL0Machine L H) ciscMachIslandSpec)
    (ctx : Prop_) (envCtx : CiscEnvCtx Prop_) (cfg : CiscCallCfg)
    (cc : CallConv CiscLoc) (fs : FrameState CiscLoc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (pc nextPc : BitVec 64) (env : List Val) (tr : List (AsmCore.Effect CiscDivW))
    (s : CiscState) (k : List Val → Prop_)
    (hPres : cc.preservedLocs = ciscPreservedLocs)
    (hCond : B.stepCond .erased ctx cfg pc nextPc (.island (.fpAdd .xmm0 .xmm1)) s) :
    L.Entails
      (L.sepConj (l1Ctx (ciscL0Machine L H) .erased ctx)
        (L.sepConj
          (L1StepRel (ciscL0Machine L H) .erased cfg cc fs
            (LocMap.ofParams [.reg .xmm0, .reg .xmm1])
            (PreservedMap.allInReg (.reg .rsp) cc) .inReg env tr s)
          (wpOp (ciscArch L) .erased envCtx cfg fs.ab onExit (.isaRaw rawFpAdd [1, 0]) env k)))
      ((ciscL0Machine L H).wpAtEffAt onExit pc nextPc
        (L.sepExistsT fun s' => L.sepExistsT fun env' => L.sepExistsT fun tr' =>
          L.sepConj
            (L1StepRel (ciscL0Machine L H) .erased cfg cc fs
              (LocMap.pushLocs (LocMap.ofParams [.reg .xmm0, .reg .xmm1]) [.reg .xmm0])
              (PreservedMap.allInReg (.reg .rsp) cc) .inReg env' tr' s')
            (k env'))) :=
  checkIsaIslandOp_sound (ciscL0Machine L H) ciscMachIslandSpec B .erased ctx envCtx cfg cc fs onExit
    pc nextPc (.island (.fpAdd .xmm0 .xmm1)) _ _
    (PreservedMap.allInReg (.reg .rsp) cc) .inReg (.isaRaw rawFpAdd [1, 0]) env tr s k
    island_fpAdd_check_erased
    (by
      intro r inLocs outLocs hCls
      simp only [ciscMachIslandSpec, ciscClassifyDec, ciscIsXmm, Bool.and_self, ↓reduceIte] at hCls
      cases hCls
      refine ⟨?_, by cases hSlot : cc.callerReturnSlot <;> simp [retAddrDisjoint, ciscL0Machine, hSlot]⟩
      simp only [PreservedMap.allInReg, hPres]
      rfl)
    hCond

/-! ## 2. Block-Static PC Skeleton, Dynamic `LeakEvent` Interleaving, & Persistent `ditOwn` -/

/-- Pure `ditSafe` block trace equals its static PC skeleton and preserves `ctTrace?`. -/
theorem pure_block_trace_eq_static_pcs :
    let pcs : List (BitVec 64) := [0x401000#64, 0x401004#64, 0x401008#64]
    interleaveBlockTrace (DivW := CiscDivW) pcs [[], [], []] =
      [.pc 0x401000#64, .pc 0x401004#64, .pc 0x401008#64] ∧
    AsmCore.ctTrace? (interleaveBlockTrace (DivW := CiscDivW) pcs [[], [], []]) =
      some [.pc 0x401000#64, .pc 0x401004#64, .pc 0x401008#64] := by
  decide

/-- Mixed block interleaves static PCs with translated `memRead`/`divOp`/`memWrite` events and
    stays CT-safe via `ctTrace?_interleaveBlockTrace`. -/
theorem mixed_block_interleave_ctSafe (addr a b : BitVec 64) :
    let pcs := [0x402000#64, 0x402003#64, 0x402007#64]
    let dyns :=
      [ ciscTranslateLeak (.memRead addr .w32),
        ciscTranslateLeak (.divOp .w64 false a b),
        ciscTranslateLeak (.memWrite addr .w32) ]
    AsmCore.ctTrace? (interleaveBlockTrace pcs dyns) = some (interleaveBlockTrace pcs dyns) := by
  apply ctTrace?_interleaveBlockTrace
  intro dyn hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact ctSafe_defaultTranslateLeakEvent ciscDivWOf ciscRawInputsEffs ciscRawInputsEffs_ctSafe
      (LeakEvent.preservesCT_memRead addr .w32)
  · exact ctSafe_defaultTranslateLeakEvent ciscDivWOf ciscRawInputsEffs ciscRawInputsEffs_ctSafe rfl
  · exact ctSafe_defaultTranslateLeakEvent ciscDivWOf ciscRawInputsEffs ciscRawInputsEffs_ctSafe
      (LeakEvent.preservesCT_memWrite addr .w32)

/-- In `.traced` mode, `l1Ctx` persists `ditOwn .discarded true`; in `.erased` mode, both
    `ditCtx` and `leakRes` collapse definitionally to `emp`. -/
theorem ditCtx_and_leakRes_modes {Prop_ : Type} (L : IpmLogic Prop_)
    (H : CiscMachineHooks Prop_ L) (ctx : Prop_) (tr : List (AsmCore.Effect CiscDivW)) :
    L.Persistent (l1Ctx (ciscL0Machine L H) .traced ctx) ∧
    (ciscL0Machine L H).ditCtx .traced = H.ditOwn .discarded true ∧
    (ciscL0Machine L H).ditCtx .erased = L.emp ∧
    (ciscL0Machine L H).leakRes .erased tr = L.emp :=
  ⟨l1Ctx_pers (ciscL0Machine L H) .traced ctx, rfl, rfl, rfl⟩

/-! ## 3. First-Class Location-Kill & Demonic Untracked Reads (`Op.undef`) -/

/-- Killing `ciscSyscallContract.killedLocs` (`[rcx, r11]`) preserves `EnvMatches` under
    arbitrary clobber writes to `rcx` and `r11`. -/
theorem syscall_kill_clobber_sound {Prop_ : Type} (L : IpmLogic Prop_)
    (H : CiscMachineHooks Prop_ L) (s : CiscState) (env : List Val)
    (m : LocMap CiscLoc) (clobRcx clobR11 : BitVec 64)
    (hMatch : LocMap.EnvMatches ciscReadLoc m env s) :
    LocMap.EnvMatches ciscReadLoc
      (LocMap.killAll m ciscSyscallContract.killedLocs) env
      ((ciscL0Machine L H).writeLocs s
        [(.reg .rcx, .int .w64 clobRcx), (.reg .r11, .int .w64 clobR11)]) := by
  refine LocMap.envMatches_killAll_writes (ciscL0Machine L H) hMatch
    ciscSyscallContract.killedLocs _ ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)

/-- Demonic untracked read (`sim_readUntracked`) binds an untracked flag `CiscFlag.cf` to SSA
    `VarId 0` using `Op.undef .bool` with zero machine steps. -/
theorem demonic_untracked_flag_read {Prop_ : Type} (L : IpmLogic Prop_)
    (H : CiscMachineHooks Prop_ L) (lm : LeakModel) (ctx : Prop_)
    (envCtx : CiscEnvCtx Prop_) (cfg : CiscCallCfg) (cc : CallConv CiscLoc)
    (fs : FrameState CiscLoc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (locMap : LocMap CiscLoc) (savedMap : PreservedMap CiscLoc) (retState : SavedLocState)
    (env : List Val) (tr : List (AsmCore.Effect CiscDivW))
    (s : CiscState) (rest : List Op) (k : List Val → Prop_) (Q : Prop_)
    (hCont : L.Entails
      (L.sepConj (l1Ctx (ciscL0Machine L H) lm ctx)
        (L.sepConj
          (L1StepRel (ciscL0Machine L H) lm cfg cc fs
            (LocMap.set (LocMap.shift locMap 1) (.flag .cf) 0) savedMap retState
            (ciscReadLoc s (.flag .cf) :: env) tr s)
          (wpOps (ciscArch L) lm envCtx cfg fs.ab onExit rest
            (ciscReadLoc s (.flag .cf) :: env) k)))
      Q) :
    L.Entails
      (L.sepConj (l1Ctx (ciscL0Machine L H) lm ctx)
        (L.sepConj (L1StepRel (ciscL0Machine L H) lm cfg cc fs locMap savedMap retState env tr s)
          (wpOps (ciscArch L) lm envCtx cfg fs.ab onExit (.undef .bool :: rest) env k)))
      Q :=
  sim_readUntracked (ciscL0Machine L H) lm ctx envCtx cfg cc fs onExit locMap savedMap retState
    env tr s (.flag .cf) .bool rfl rest k Q hCont

/-! ## 4. Multi-SP-Adjust Prologue, Frame Carving, & Spill Demotion -/

/-- 7-step multi-SP prologue (6 pre-indexed `-16` pushes + bulk `-128` `sub sp`, total 224 bytes). -/
@[expose] def multiSpPrologueFixture : PrologueShape where
  spAdjusts :=
    [ { insnOffset := 0, delta := -16 },
      { insnOffset := 1, delta := -16 },
      { insnOffset := 2, delta := -16 },
      { insnOffset := 3, delta := -16 },
      { insnOffset := 4, delta := -16 },
      { insnOffset := 5, delta := -16 },
      { insnOffset := 6, delta := -128 } ]
  totalFrameBytes := 224

theorem multiSpPrologueFixture_wf : prologueShapeWf multiSpPrologueFixture = true := by decide

theorem multiSpPrologueFixture_sp_and_epilogue (sp0 : BitVec 64) :
    applySpAdjusts sp0 multiSpPrologueFixture.spAdjusts = sp0 - 224#64 ∧
    applySpAdjusts sp0 multiSpPrologueFixture.spAdjusts + 224#64 = sp0 :=
  ⟨applySpAdjusts_of_wf sp0 multiSpPrologueFixture multiSpPrologueFixture_wf,
   epilogue_restores_sp sp0 multiSpPrologueFixture multiSpPrologueFixture_wf⟩

/-- Carve 2 allocas (`64B` + `64B`) + `96B` callee-saved spill slack out of the 224B multi-SP
    frame and reclaim them cleanly in any `IpmLogic Prop_`. -/
theorem multiSpPrologue_carve_and_reclaim {Prop_ : Type} (L : IpmLogic Prop_)
    (frameBase : BitVec 64) :
    let allocas : List AllocaSlot := [{ size := 64, align := 16 }, { size := 64, align := 16 }]
    let ab := packedAllocaBase frameBase allocas
    L.ptsToUninit frameBase 224 =
      L.sepConj (allocasUninit L ab allocas 0)
        (L.ptsToUninit (frameBase + BitVec.ofNat 64 128) 96) :=
  carve_allocas_from_frame L frameBase
    (packedAllocaBase frameBase [{ size := 64, align := 16 }, { size := 64, align := 16 }])
    [{ size := 64, align := 16 }, { size := 64, align := 16 }]
    224 96 rfl (by decide) (packedAllocaBase_layout frameBase _)

/-- Spill demotion checks by `decide` both mid-prologue (`spOffset = -48`) and with settled SP
    (`spOffset = -224`), and `evalCorePureOp_allocaAddr_eq_sp_disp` equates `allocaAddr` to `[sp + imm]`. -/
@[expose] def fixtureSpillSlot : SpillSlotDesc where
  slot := 0
  offsetFromEntrySp := -224
  size := 64

theorem spillDemote_midPrologue_ok :
    checkSpillDemote fixtureSpillSlot (-48) (-168) 8 .w64 = true := by decide

theorem spillDemote_settled_ok :
    checkSpillDemote fixtureSpillSlot (-224) 8 8 .w64 = true := by decide

theorem spillDemote_settled_addr_eq {Prop_ : Type} (L : IpmLogic Prop_)
    (H : CiscMachineHooks Prop_ L) (envCtx : CiscEnvCtx Prop_) (cfg : CiscCallCfg)
    (fs : FrameState CiscLoc) (s : CiscState)
    (hOff : fs.spOffset = -224)
    (hSp : s.gpr .rsp = fs.currentSp)
    (hAb : fs.ab 0 = fs.entrySp + intToBv64 (-224)) :
    evalCorePureOp (envCtx.symAddr) fs.ab cfg.tlsBase (.allocaAddr 0 8) [] =
      .int .w64 (s.gpr .rsp + intToBv64 8) :=
  evalCorePureOp_allocaAddr_eq_sp_disp (ciscL0Machine L H) envCtx cfg fs s
    fixtureSpillSlot 8 8 .w64 hSp hAb (by rw [hOff]; exact spillDemote_settled_ok)

/-- Return-slot ownership switches cleanly between CISC (`callerReturnSlot = true`) and RISC
    (`callerReturnSlot = false`). -/
theorem retSlotRes_cisc_vs_risc {Prop_ : Type} (L : IpmLogic Prop_)
    (entrySp retAddr : BitVec 64) :
    retSlotRes L
      { argLocs := [.reg .rdi], retLocs := [.reg .rax], preservedLocs := ciscPreservedLocs,
        argTys := [.int .w64], retTys := [.int .w64], callerReturnSlot := true }
      entrySp retAddr = L.ptsTo entrySp .full (Val.encodeLE .w64 (.int .w64 retAddr)) ∧
    retSlotRes L
      { argLocs := [.reg .rdi], retLocs := [.reg .rax], preservedLocs := ciscPreservedLocs,
        argTys := [.int .w64], retTys := [.int .w64], callerReturnSlot := false }
      entrySp retAddr = L.emp :=
  ⟨retSlotRes_implicitStack L _ entrySp retAddr .full rfl,
   retSlotRes_linkReg L _ entrySp retAddr .full rfl⟩

/-! ## 5. End-to-End Cert 1 `L0 → L1` Simulation on All CISC Fixture Shapes (`.erased` & `.traced`) -/

/-- Helper constructing a decoded `MachCFG CiscMachInsn` for a 1-block CISC fixture shape. -/
@[expose] def mkSingleBlockMachCfg (basePc : BitVec 64) (tag : Nat) : MachCFG CiscMachInsn where
  entry := 0
  blocks := [{ addr := basePc, insns := [.shapeBlock tag], staticPcs := [basePc] }]

/-- 3-block decoded `MachCFG` for cyclic `CiscFixture.shape4_repMovsq`. -/
@[expose] def shape4_machCfg : MachCFG CiscMachInsn where
  entry := 0
  blocks :=
    [ { addr := 0x404000#64, insns := [.shapeBlock 40], staticPcs := [0x404000#64] },
      { addr := 0x404010#64, insns := [.shapeBlock 41], staticPcs := [0x404010#64] },
      { addr := 0x404030#64, insns := [.shapeBlock 42], staticPcs := [0x404030#64] } ]

/-- 3-block decoded `MachCFG` for forward-acyclic `CiscFixture.shape_switch_and_storeExcl`. -/
@[expose] def shapeSwitch_machCfg : MachCFG CiscMachInsn where
  entry := 0
  blocks :=
    [ { addr := 0x409000#64, insns := [.shapeBlock 90], staticPcs := [0x409000#64] },
      { addr := 0x409010#64, insns := [.shapeBlock 91], staticPcs := [0x409010#64] },
      { addr := 0x409030#64, insns := [.shapeBlock 92], staticPcs := [0x409030#64] } ]

/-- Single-file Cert 1 `decide +kernel` checks across ALL 8 single-block CISC shapes in BOTH
    `LeakModel.erased` and `LeakModel.traced`. -/
theorem cert1_single_shapes_ok (lm : LeakModel) :
    checkL0L1 (ciscCheckData lm) (mkSingleBlockMachCfg 0x401000#64 1) shape1_addMem32 = true ∧
    checkL0L1 (ciscCheckData lm) (mkSingleBlockMachCfg 0x402000#64 2) shape2_movAlBl_lo = true ∧
    checkL0L1 (ciscCheckData lm) (mkSingleBlockMachCfg 0x403000#64 3) shape3_flagTriState = true ∧
    checkL0L1 (ciscCheckData lm) (mkSingleBlockMachCfg 0x405000#64 5) shape5_implicitStackCall = true ∧
    checkL0L1 (ciscCheckData lm) (mkSingleBlockMachCfg 0x406000#64 60) shape6_div128By64 = true ∧
    checkL0L1 (ciscCheckData lm) (mkSingleBlockMachCfg 0x406100#64 61) shape6_coreUdiv64 = true ∧
    checkL0L1 (ciscCheckData lm) (mkSingleBlockMachCfg 0x407000#64 7) shape7_alignedVecLoad128 = true ∧
    checkL0L1 (ciscCheckData lm) (mkSingleBlockMachCfg 0x408000#64 8) shape8_syscallKillAndTls = true := by
  cases lm
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- End-to-end Cert 1 + Cert 2 (`L0 → L1` + `FnRefines`) composition on `shape2_movAlBl`:
    proves machine-level `wpAtEff` from the L2-canonicalized `shape2_movAlBl_hi` across BOTH
    `LeakModel.erased` and `LeakModel.traced`! -/
theorem shape2_endToEnd_l0_l1_l2 {Prop_ : Type} (L : IpmLogic Prop_)
    (H : CiscMachineHooks Prop_ L) (lm : LeakModel) (ctx : Prop_) (hPers : L.Persistent ctx)
    (hBlockSim : ∀ (mcfg : MachCFG CiscMachInsn) (fn : V4Fn) (cc : CallConv CiscLoc)
      (blkId : BlockId) (mb : MachBlock CiscMachInsn) (blk : V4Block),
      ciscCallConvTable.lookup fn.cc = some cc →
      ciscCheckBlockCore lm mb blk = true →
      BlockSimOk (ciscL0Machine L H) lm ctx cc mcfg (ciscEntryLocs mcfg fn) (fun _ => 0)
        (ciscBlkSaved mcfg fn) (fun _ => .inReg) blkId mb blk)
    (envCtx : CiscEnvCtx Prop_) (cfg : CiscCallCfg) (fs : FrameState CiscLoc)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect CiscDivW)) (s0 : CiscState) :
    L.Entails
      (L.sepConj (l1Ctx (ciscL0Machine L H) lm ctx)
        (L.sepConj
          (L1EntryRel (ciscL0Machine L H) lm cfg
            { argLocs := [.reg .rdi, .reg .rsi], retLocs := [.reg .rax],
              preservedLocs := ciscPreservedLocs, argTys := [.int .w64, .int .w64],
              retTys := [.int .w64], stackAlign := 16, callerReturnSlot := true }
            fs entryArgs tr0 s0)
          (wpFn (ciscArch L) lm envCtx cfg shape2_movAlBl_hi fs.ab post tailPost onExit entryArgs)))
      ((ciscL0Machine L H).wpAtEff onExit 0x402000#64
        (L1ExitRel (ciscL0Machine L H) lm cfg
          { argLocs := [.reg .rdi, .reg .rsi], retLocs := [.reg .rax],
            preservedLocs := ciscPreservedLocs, argTys := [.int .w64, .int .w64],
            retTys := [.int .w64], stackAlign := 16, callerReturnSlot := true }
          fs post tailPost)) := by
  letI : IpmLogic Prop_ := L
  let C := mkCiscCert1Checker L H lm ctx hBlockSim
  have hCert1 : checkL0L1 C.data (mkSingleBlockMachCfg 0x402000#64 2) shape2_movAlBl_lo = true :=
    (cert1_single_shapes_ok lm).2.1
  have hAcyc : fnIsForwardAcyclic shape2_movAlBl_lo = true := by decide
  have hL0L1 := l0ToL1_sound_of_check_acyclic C
    (mkSingleBlockMachCfg 0x402000#64 2) shape2_movAlBl_lo hAcyc hCert1
    { argLocs := [.reg .rdi, .reg .rsi], retLocs := [.reg .rax],
      preservedLocs := ciscPreservedLocs, argTys := [.int .w64, .int .w64],
      retTys := [.int .w64], stackAlign := 16, callerReturnSlot := true }
    rfl envCtx cfg fs post tailPost onExit entryArgs tr0 s0
    { addr := 0x402000#64, insns := [.shapeBlock 2], staticPcs := [0x402000#64] } rfl
  have hRef := shape2_insertBits_fold_refines (ciscArch L) lm ctx hPers
    envCtx cfg fs.ab post tailPost onExit entryArgs
  -- Duplicate persistent `l1Ctx` to supply `□ctx` to `hRef` (`L1 ← L2`) and keep `l1Ctx` for `hL0L1`.
  have hCtxDup : L.Entails (l1Ctx (ciscL0Machine L H) lm ctx)
      (L.sepConj (l1Ctx (ciscL0Machine L H) lm ctx) (L.pers ctx)) := by
    have hPersCtx := l1Ctx_pers (ciscL0Machine L H) lm ctx
    have heq : l1Ctx (ciscL0Machine L H) lm ctx = L.pers (l1Ctx (ciscL0Machine L H) lm ctx) :=
      (L.pers_eq_self _ hPersCtx).symm
    have hdup : l1Ctx (ciscL0Machine L H) lm ctx =
        L.sepConj (l1Ctx (ciscL0Machine L H) lm ctx) (l1Ctx (ciscL0Machine L H) lm ctx) := by
      calc l1Ctx (ciscL0Machine L H) lm ctx
          = L.pers (l1Ctx (ciscL0Machine L H) lm ctx) := heq
        _ = L.sepConj (L.pers (l1Ctx (ciscL0Machine L H) lm ctx))
              (L.pers (l1Ctx (ciscL0Machine L H) lm ctx)) := L.pers_dup_box _
        _ = L.sepConj (l1Ctx (ciscL0Machine L H) lm ctx)
              (l1Ctx (ciscL0Machine L H) lm ctx) := by rw [← heq]
    exact L.entails_trans (IpmLogic.entails_of_eq hdup)
      (IpmLogic.sepConj_mono_right _ (L.sepConj_elim_left _ _))
  refine L.entails_trans ?_ hL0L1
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ hCtxDup) ?_
  rw [L.sepConj_assoc (l1Ctx (ciscL0Machine L H) lm ctx) (L.pers ctx)]
  apply IpmLogic.sepConj_mono_right
  rw [IpmLogic.sepConj_left_comm (L.pers ctx)]
  exact IpmLogic.sepConj_mono_right _ hRef

/-- Sharded Cert 1 composition on cyclic 3-block `CiscFixture.shape4_repMovsq` (Shard 0 = block 0,
    Shard 1 = blocks 1..2, composed via balanced `ListForall2.append_zipIdx 1` +
    `l0ToL1_sound_of_blocks_fuel`) across BOTH `.erased` and `.traced`. -/
theorem shape4_repMovsq_sharded_cert1_sound {Prop_ : Type} (L : IpmLogic Prop_)
    (H : CiscMachineHooks Prop_ L) (lm : LeakModel) (ctx : Prop_)
    (hBlockSim : ∀ (mcfg : MachCFG CiscMachInsn) (fn : V4Fn) (cc : CallConv CiscLoc)
      (blkId : BlockId) (mb : MachBlock CiscMachInsn) (blk : V4Block),
      ciscCallConvTable.lookup fn.cc = some cc →
      ciscCheckBlockCore lm mb blk = true →
      BlockSimOk (ciscL0Machine L H) lm ctx cc mcfg (ciscEntryLocs mcfg fn) (fun _ => 0)
        (ciscBlkSaved mcfg fn) (fun _ => .inReg) blkId mb blk)
    (envCtx : CiscEnvCtx Prop_) (cfg : CiscCallCfg) (fs : FrameState CiscLoc)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect CiscDivW)) (s0 : CiscState)
    (fuel : Nat) :
    L.Entails
      (L.sepConj (l1Ctx (ciscL0Machine L H) lm ctx)
        (L.sepConj
          (L1EntryRel (ciscL0Machine L H) lm cfg
            { argLocs := [.reg .rdi, .reg .rsi, .reg .rcx], retLocs := [.reg .rax],
              preservedLocs := ciscPreservedLocs,
              argTys := [.int .w64, .int .w64, .int .w64],
              retTys := [.int .w64], stackAlign := 16, callerReturnSlot := true }
            fs entryArgs tr0 s0)
          (wpFn (ciscArch L) lm envCtx cfg shape4_repMovsq fs.ab post tailPost onExit entryArgs)))
      ((ciscL0Machine L H).wpAtEff onExit 0x404000#64
        (L1FuelPost (ciscL0Machine L H) lm cfg
          { argLocs := [.reg .rdi, .reg .rsi, .reg .rcx], retLocs := [.reg .rax],
            preservedLocs := ciscPreservedLocs,
            argTys := [.int .w64, .int .w64, .int .w64],
            retTys := [.int .w64], stackAlign := 16, callerReturnSlot := true }
          shape4_machCfg fs (ciscEntryLocs shape4_machCfg shape4_repMovsq) (fun _ => 0)
          (ciscBlkSaved shape4_machCfg shape4_repMovsq) (fun _ => .inReg)
          post tailPost)) := by
  let C := mkCiscCert1Checker L H lm ctx hBlockSim
  have hEntry : (ciscCheckData lm).checkEntry shape4_machCfg shape4_repMovsq = true := by
    cases lm <;> decide +kernel
  have hShard0 : checkL0L1Slice (ciscCheckData lm) shape4_machCfg shape4_repMovsq 0 1 = true := by
    cases lm <;> decide +kernel
  have hShard1 : checkL0L1Slice (ciscCheckData lm) shape4_machCfg shape4_repMovsq 1 2 = true := by
    cases lm <;> decide +kernel
  have hBlocks : L0L1BlocksOk C.data shape4_machCfg shape4_repMovsq :=
    ListForall2.append_zipIdx 1
      (l0L1Slice_ok (ciscCheckData lm) shape4_machCfg shape4_repMovsq 0 1 hShard0)
      (l0L1Slice_ok (ciscCheckData lm) shape4_machCfg shape4_repMovsq 1 2 hShard1)
  exact l0ToL1_sound_of_blocks_fuel C shape4_machCfg shape4_repMovsq hEntry hBlocks
    { argLocs := [.reg .rdi, .reg .rsi, .reg .rcx], retLocs := [.reg .rax],
      preservedLocs := ciscPreservedLocs,
      argTys := [.int .w64, .int .w64, .int .w64],
      retTys := [.int .w64], stackAlign := 16, callerReturnSlot := true }
    rfl envCtx cfg fs post tailPost onExit entryArgs tr0 s0
    { addr := 0x404000#64, insns := [.shapeBlock 40], staticPcs := [0x404000#64] } rfl fuel

/-- Sharded Cert 1 total-correctness composition on forward-acyclic 3-block
    `CiscFixture.shape_switch_and_storeExcl` (Shard 0 = blocks 0..1, Shard 1 = block 2, composed
    via `ListForall2.append_zipIdx 2` + `l0ToL1_sound_of_blocks_acyclic`) yielding pure `L1ExitRel`
    across BOTH `.erased` and `.traced`. -/
theorem shape_switch_sharded_cert1_acyclic_sound {Prop_ : Type} (L : IpmLogic Prop_)
    (H : CiscMachineHooks Prop_ L) (lm : LeakModel) (ctx : Prop_)
    (hBlockSim : ∀ (mcfg : MachCFG CiscMachInsn) (fn : V4Fn) (cc : CallConv CiscLoc)
      (blkId : BlockId) (mb : MachBlock CiscMachInsn) (blk : V4Block),
      ciscCallConvTable.lookup fn.cc = some cc →
      ciscCheckBlockCore lm mb blk = true →
      BlockSimOk (ciscL0Machine L H) lm ctx cc mcfg (ciscEntryLocs mcfg fn) (fun _ => 0)
        (ciscBlkSaved mcfg fn) (fun _ => .inReg) blkId mb blk)
    (envCtx : CiscEnvCtx Prop_) (cfg : CiscCallCfg) (fs : FrameState CiscLoc)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect CiscDivW)) (s0 : CiscState) :
    L.Entails
      (L.sepConj (l1Ctx (ciscL0Machine L H) lm ctx)
        (L.sepConj
          (L1EntryRel (ciscL0Machine L H) lm cfg
            { argLocs := [.reg .rdi, .reg .rsi], retLocs := [.reg .rax],
              preservedLocs := ciscPreservedLocs, argTys := [.int .w64, .int .w64],
              retTys := [.int .w64], stackAlign := 16, callerReturnSlot := true }
            fs entryArgs tr0 s0)
          (wpFn (ciscArch L) lm envCtx cfg shape_switch_and_storeExcl
            fs.ab post tailPost onExit entryArgs)))
      ((ciscL0Machine L H).wpAtEff onExit 0x409000#64
        (L1ExitRel (ciscL0Machine L H) lm cfg
          { argLocs := [.reg .rdi, .reg .rsi], retLocs := [.reg .rax],
            preservedLocs := ciscPreservedLocs, argTys := [.int .w64, .int .w64],
            retTys := [.int .w64], stackAlign := 16, callerReturnSlot := true }
          fs post tailPost)) := by
  let C := mkCiscCert1Checker L H lm ctx hBlockSim
  have hAcyc : fnIsForwardAcyclic shape_switch_and_storeExcl = true := by decide
  have hEntry : (ciscCheckData lm).checkEntry shapeSwitch_machCfg shape_switch_and_storeExcl = true := by
    cases lm <;> decide +kernel
  have hShard0 : checkL0L1Slice (ciscCheckData lm) shapeSwitch_machCfg shape_switch_and_storeExcl 0 2 = true := by
    cases lm <;> decide +kernel
  have hShard1 : checkL0L1Slice (ciscCheckData lm) shapeSwitch_machCfg shape_switch_and_storeExcl 2 1 = true := by
    cases lm <;> decide +kernel
  have hBlocks : L0L1BlocksOk C.data shapeSwitch_machCfg shape_switch_and_storeExcl :=
    ListForall2.append_zipIdx 2
      (l0L1Slice_ok (ciscCheckData lm) shapeSwitch_machCfg shape_switch_and_storeExcl 0 2 hShard0)
      (l0L1Slice_ok (ciscCheckData lm) shapeSwitch_machCfg shape_switch_and_storeExcl 2 1 hShard1)
  exact l0ToL1_sound_of_blocks_acyclic C shapeSwitch_machCfg shape_switch_and_storeExcl
    hAcyc hEntry hBlocks
    { argLocs := [.reg .rdi, .reg .rsi], retLocs := [.reg .rax],
      preservedLocs := ciscPreservedLocs, argTys := [.int .w64, .int .w64],
      retTys := [.int .w64], stackAlign := 16, callerReturnSlot := true }
    rfl envCtx cfg fs post tailPost onExit entryArgs tr0 s0
    { addr := 0x409000#64, insns := [.shapeBlock 90], staticPcs := [0x409000#64] } rfl

/-- Negative Cert 1 CT test: a function containing a `.varTime` `rawFpAdd` island passes
    `checkL0L1` in `LeakModel.erased` (`true`) and fails closed in `LeakModel.traced` (`false`). -/
@[expose] def fnWithVarTimeIsland : V4Fn where
  cc := 3
  entry := 0
  blocks :=
    [ { params := [.int .w64]
        ops :=
          [ .pure (.const128 0#128) [],
            .isaRaw rawFpAdd [0, 0] ]
        term := .ret [0] } ]

theorem cert1_varTime_island_erased_vs_traced :
    let mcfg := mkSingleBlockMachCfg 0x40a000#64 99
    checkL0L1 (ciscCheckData .erased) mcfg fnWithVarTimeIsland = true ∧
    checkL0L1 (ciscCheckData .traced) mcfg fnWithVarTimeIsland = false := by
  decide +kernel

/-! ## 6. Concrete Zero-Assumption `BlockSimOk` Proofs (`sim_*` + `checkIsaIslandOp_sound`) -/

/-- Concrete `BlockSimOk` proof for the trap arm (`blocks[2]`, `Term.unreachable`) of
    `shape_switch_and_storeExcl` using `sim_blockEntry` + `sim_unreachable` with ZERO extra
    machine-step hypotheses across BOTH `.erased` and `.traced`. -/
theorem concrete_blockSim_unreachable_trap {Prop_ : Type} (L : IpmLogic Prop_)
    (H : CiscMachineHooks Prop_ L) (lm : LeakModel) (ctx : Prop_) (cc : CallConv CiscLoc) :
    BlockSimOk (ciscL0Machine L H) lm ctx cc shapeSwitch_machCfg
      (ciscEntryLocs shapeSwitch_machCfg shape_switch_and_storeExcl) (fun _ => 0)
      (ciscBlkSaved shapeSwitch_machCfg shape_switch_and_storeExcl) (fun _ => .inReg)
      2 { addr := 0x409030#64, insns := [.shapeBlock 92], staticPcs := [0x409030#64] }
      { params := [], ops := [], term := .unreachable } := by
  intro envCtx cfg fs post tailPost onExit jump cont args tr s _ _
  refine sim_blockEntry (ciscL0Machine L H) lm ctx cfg cc (fs.withSpOffset 0) _ _ _ _ tr s 2 rfl
    _ onExit 0x409030#64 cont ?_
  dsimp only [wpOps]
  exact sim_unreachable (ciscL0Machine L H) lm ctx envCtx cfg cc (fs.withSpOffset 0)
    2 jump post tailPost _ _ _ _ tr s _

/-- Concrete end-to-end op-sequence simulation of `shape6_div128By64` (`const`, `cmp ne`,
    `Op.assert (divisor ≠ 0)`, `cmp ult`, `Op.assert (hi <u divisor)`, and `Op.isaRaw
    rawDiv128Step`) chaining `sim_blockEntry` → `sim_ghostPure` → `sim_assert` →
    `checkIsaIslandOp_sound` across BOTH `LeakModel.erased` and `LeakModel.traced`. -/
theorem concrete_shape6_div128_ops_sim {Prop_ : Type} (L : IpmLogic Prop_)
    (H : CiscMachineHooks Prop_ L)
    (B : IslandMachineBridge (ciscL0Machine L H) ciscMachIslandSpec)
    (lm : LeakModel) (ctx : Prop_) (envCtx : CiscEnvCtx Prop_) (cfg : CiscCallCfg)
    (cc : CallConv CiscLoc) (hPres : cc.preservedLocs = ciscPreservedLocs)
    (fs : FrameState CiscLoc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (pc nextPc : BitVec 64)
    (args : List Val) (tr : List (AsmCore.Effect CiscDivW)) (s : CiscState)
    (k : List Val → Prop_)
    (hCond : B.stepCond lm ctx cfg pc nextPc (.island (.div128Step .rcx)) s) :
    let initLocs : LocMap CiscLoc := LocMap.ofParams [.reg .rdx, .reg .rax, .reg .rcx]
    let outLocs : LocMap CiscLoc :=
      LocMap.pushLocs (LocMap.shift initLocs 3) [.reg .rax, .reg .rdx]
    L.Entails
      (L.sepConj (l1Ctx (ciscL0Machine L H) lm ctx)
        (L.sepConj
          (L1StepRel (ciscL0Machine L H) lm cfg cc fs initLocs
            (PreservedMap.allInReg (.reg .rsp) cc) .inReg args.reverse tr s)
          (L.sepConj ((ciscArch L).emitLeak lm (.blockEntry 0))
            (wpOps (ciscArch L) lm envCtx cfg fs.ab onExit
              (shape6_div128By64.blocks[0]!).ops args.reverse k))))
      ((ciscL0Machine L H).wpAtEffAt onExit pc nextPc
        (L.sepExistsT fun s' => L.sepExistsT fun env' => L.sepExistsT fun tr' =>
          L.sepConj
            (L1StepRel (ciscL0Machine L H) lm cfg cc fs outLocs
              (PreservedMap.allInReg (.reg .rsp) cc) .inReg env' tr' s')
            (k env'))) := by
  intro initLocs outLocs
  refine sim_blockEntry (ciscL0Machine L H) lm ctx cfg cc fs initLocs
    (PreservedMap.allInReg (.reg .rsp) cc) .inReg args.reverse tr s 0 rfl
    _ onExit pc _ ?_
  dsimp only [shape6_div128By64, List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero,
    Option.getD_some]
  -- 1. `.pure (.const .w64 0#64) []`
  refine sim_ghostPure (ciscL0Machine L H) lm ctx envCtx cfg cc fs onExit _ _ _ _ tr s
    (.const .w64 0#64) [] (Or.inr rfl) _ k _ ?_
  -- 2. `.pure (.cmp .ne .w64) [1, 0]`
  refine sim_ghostPure (ciscL0Machine L H) lm ctx envCtx cfg cc fs onExit _ _ _ _ tr s
    (.cmp .ne .w64) [1, 0] (Or.inr rfl) _ k _ ?_
  -- 3. `.assert 0` (divisor ≠ 0)
  refine sim_assert (ciscL0Machine L H) lm ctx envCtx cfg cc fs onExit _ _ _ _ tr s 0 _ k _ fun _hDivNz => ?_
  -- 4. `.pure (.cmp .ult .w64) [4, 2]`
  refine sim_ghostPure (ciscL0Machine L H) lm ctx envCtx cfg cc fs onExit _ _ _ _ tr s
    (.cmp .ult .w64) [4, 2] (Or.inr rfl) _ k _ ?_
  -- 5. `.assert 0` (hi <u divisor)
  refine sim_assert (ciscL0Machine L H) lm ctx envCtx cfg cc fs onExit _ _ _ _ tr s 0 _ k _ fun _hNoOvf => ?_
  -- 6. `.isaRaw rawDiv128Step [5, 4, 3]` via `checkIsaIslandOp_sound`
  dsimp only [wpOps]
  have hIslandChk :
      checkIsaIslandOp ciscMachIslandSpec lm
        (.island (.div128Step .rcx))
        (LocMap.shift (LocMap.shift (LocMap.shift initLocs 1) 1) 1)
        (.isaRaw rawDiv128Step [5, 4, 3]) = some outLocs := by
    cases lm <;> decide
  exact checkIsaIslandOp_sound (ciscL0Machine L H) ciscMachIslandSpec B lm ctx envCtx cfg cc fs
    onExit pc nextPc (.island (.div128Step .rcx))
    (LocMap.shift (LocMap.shift (LocMap.shift initLocs 1) 1) 1) outLocs
    (PreservedMap.allInReg (.reg .rsp) cc) .inReg
    (.isaRaw rawDiv128Step [5, 4, 3]) _ tr s k hIslandChk
    (by
      intro r inLocs outs hCls
      simp only [ciscMachIslandSpec, ciscClassifyDec, ciscRegIdx, ciscIsXmm,
        show (2 != 7) = true by decide, Bool.not_false, Bool.and_self, ↓reduceIte] at hCls
      cases hCls
      refine ⟨?_, by cases hSlot : cc.callerReturnSlot <;> simp [retAddrDisjoint, ciscL0Machine, hSlot]⟩
      simp only [PreservedMap.allInReg, hPres]
      rfl)
    hCond

/-! ## 7. Zero-Assumption End-to-End `Term.ret` Tests (Implicit-Stack CISC, Link-Register RISC, & Spill/Reload) -/

/-- Prologue spill + body clobber + epilogue reload round-trip on BOTH a callee-saved register
    (`.reg .rbx`) in `PreservedMap` and a link register (`.reg .r10`) in `retAddrRes`. -/
theorem preservedMap_and_lr_spill_reload_roundtrip {Prop_ : Type} (L : IpmLogic Prop_)
    (H : CiscMachineHooks Prop_ L) (fs : FrameState CiscLoc) (s0 : CiscState)
    (clobRbx clobLr : BitVec 64)
    (hPres : PreservedMatch ciscReadLoc (.reg .rsp)
      { argLocs := [.reg .rdi], retLocs := [.reg .rax], preservedLocs := ciscPreservedLocs,
        argTys := [.int .w64], retTys := [.int .w64], callerReturnSlot := false }
      fs.savedPreserved s0)
    (hLr0 : ciscReadLoc s0 (.reg .r10) = .int .w64 fs.retAddr) :
    let M := ciscL0Machine L H (some (.reg .r10))
    let cc : CallConv CiscLoc :=
      { argLocs := [.reg .rdi], retLocs := [.reg .rax], preservedLocs := ciscPreservedLocs,
        argTys := [.int .w64], retTys := [.int .w64], callerReturnSlot := false }
    let pm0 := PreservedMap.allInReg (.reg .rsp) cc
    let pmSpilled := PreservedMap.setState pm0 (.reg .rbx) (.spilled (-8) .w64)
    let sBody := M.writeLoc (M.writeLoc s0 (.reg .rbx) (.int .w64 clobRbx)) (.reg .r10) (.int .w64 clobLr)
    let sRestored := M.writeLoc (M.writeLoc sBody (.reg .rbx) (fs.savedPreserved (.reg .rbx)))
      (.reg .r10) (.int .w64 fs.retAddr)
    -- 1. Overwriting spilled `.reg .rbx` and `.reg .r10` preserves both `PreservedMap.interp` and `retAddrRes`.
    PreservedMap.interp M fs pmSpilled sBody = PreservedMap.interp M fs pmSpilled s0 ∧
    retAddrRes M cc fs (.spilled (-16) .w64) sBody = retAddrRes M cc fs (.spilled (-16) .w64) s0 ∧
    -- 2. Full spill → body clobber → reload returns `PreservedMap.allInReg`, `retAddrRes .inReg`,
    --    and releases both stack spill slots for epilogue reclamation.
    L.Entails
      (L.sepConj
        (L.ptsTo (fs.entrySp + intToBv64 (-8)) .full (Val.encodeLE .w64 (M.readLoc s0 (.reg .rbx))))
        (L.ptsTo (fs.entrySp + intToBv64 (-16)) .full (Val.encodeLE .w64 (M.readLoc s0 (.reg .r10)))))
      (L.sepConj
        (L.sepConj (PreservedMap.interp M fs pm0 sRestored) (retAddrRes M cc fs .inReg sRestored))
        (L.sepConj
          (L.ptsTo (fs.entrySp + intToBv64 (-8)) .full (Val.encodeLE .w64 (fs.savedPreserved (.reg .rbx))))
          (L.ptsTo (fs.entrySp + intToBv64 (-16)) .full (Val.encodeLE .w64 (.int .w64 fs.retAddr))))) := by
  letI : IpmLogic Prop_ := L
  intro M cc pm0 pmSpilled sBody sRestored
  have hBodyPres : PreservedMap.interp M fs pmSpilled sBody = PreservedMap.interp M fs pmSpilled s0 :=
    (PreservedMap.interp_writeLoc_eq M fs pmSpilled _ (.reg .r10) _ rfl).trans
      (PreservedMap.interp_writeLoc_eq M fs pmSpilled s0 (.reg .rbx) _ rfl)
  have hBodyRet :
      retAddrRes M cc fs (.spilled (-16) .w64) sBody = retAddrRes M cc fs (.spilled (-16) .w64) s0 :=
    rfl
  refine ⟨hBodyPres, hBodyRet, ?_⟩
  have hRbxReload : M.readLoc sRestored (.reg .rbx) = fs.savedPreserved (.reg .rbx) := by
    have hTyRbx : (fs.savedPreserved (.reg .rbx)).ty = M.locTy (.reg .rbx) := by
      have hEq : ciscReadLoc s0 (.reg .rbx) = fs.savedPreserved (.reg .rbx) :=
        hPres (.reg .rbx) (List.Mem.head _) (by intro h; cases h)
      rw [← hEq]
      exact M.readLoc_ty s0 (.reg .rbx)
    dsimp only [sRestored]
    rw [M.readLoc_writeLoc_ne _ (.reg .r10) (.reg .rbx) _ (by intro h; cases h),
      M.readLoc_writeLoc_eq _ (.reg .rbx) _ hTyRbx]
  have hLrReload : M.readLoc sRestored (.reg .r10) = .int .w64 fs.retAddr := by
    dsimp only [sRestored]
    exact M.readLoc_writeLoc_eq _ (.reg .r10) _ rfl
  have hSpilledEq : PreservedMap.interp M fs pmSpilled sRestored = PreservedMap.interp M fs pmSpilled s0 :=
    ((PreservedMap.interp_writeLoc_eq M fs pmSpilled _ (.reg .r10) _ rfl).trans
      (PreservedMap.interp_writeLoc_eq M fs pmSpilled sBody (.reg .rbx) _ rfl)).trans hBodyPres
  have hSetBack : PreservedMap.setState pmSpilled (.reg .rbx) .inReg = pm0 := rfl
  -- Spill `rbx` and `lr`, transport across `sBody` to `sRestored`, then reload both.
  have hSpillRbx : L.Entails
      (L.ptsTo (fs.entrySp + intToBv64 (-8)) .full (Val.encodeLE .w64 (M.readLoc s0 (.reg .rbx))))
      (L.sepConj (PreservedMap.interp M fs pm0 sRestored)
        (L.ptsTo (fs.entrySp + intToBv64 (-8)) .full (Val.encodeLE .w64 (fs.savedPreserved (.reg .rbx))))) := by
    refine L.entails_trans (IpmLogic.entails_of_eq (L.emp_sepConj _).symm) ?_
    refine L.entails_trans
      (IpmLogic.sepConj_mono_left _ (PreservedMap.of_preservedMatch M cc fs s0 hPres)) ?_
    refine L.entails_trans (PreservedMap.spill M fs pm0 (.reg .rbx) (-8) .w64 s0 rfl) ?_
    change L.Entails (PreservedMap.interp M fs pmSpilled s0) _
    rw [← hSpilledEq]
    have hRel := PreservedMap.reload M fs pmSpilled (.reg .rbx) (-8) .w64 sRestored rfl hRbxReload
    exact hRel
  have hSpillLr : L.Entails
      (L.ptsTo (fs.entrySp + intToBv64 (-16)) .full (Val.encodeLE .w64 (M.readLoc s0 (.reg .r10))))
      (L.sepConj (retAddrRes M cc fs .inReg sRestored)
        (L.ptsTo (fs.entrySp + intToBv64 (-16)) .full (Val.encodeLE .w64 (.int .w64 fs.retAddr)))) := by
    refine L.entails_trans (IpmLogic.entails_of_eq (L.emp_sepConj _).symm) ?_
    refine L.entails_trans
      (IpmLogic.sepConj_mono_left _ (L.pure_intro hLr0)) ?_
    refine L.entails_trans (retAddrRes_spill M cc fs (.reg .r10) (-16) .w64 s0 rfl rfl) ?_
    exact retAddrRes_reload M cc fs (.reg .r10) (-16) .w64 sRestored rfl rfl hLrReload
  refine L.entails_trans (L.sepConj_mono hSpillRbx hSpillLr) ?_
  -- Rearrange `(A ∗ B) ∗ (C ∗ D)` → `(A ∗ C) ∗ (B ∗ D)`.
  rw [L.sepConj_assoc (PreservedMap.interp M fs pm0 sRestored)]
  rw [IpmLogic.sepConj_left_comm (L.ptsTo (fs.entrySp + intToBv64 (-8)) _ _) (retAddrRes M cc fs .inReg sRestored)]
  rw [← L.sepConj_assoc (PreservedMap.interp M fs pm0 sRestored) (retAddrRes M cc fs .inReg sRestored)]
  exact L.entails_refl _

private theorem rearr_cisc_erased {Prop_ : Type} (L : IpmLogic Prop_) (C S P R K : Prop_) :
    L.Entails
      (L.sepConj (L.sepConj C L.emp) (L.sepConj (L.sepConj S (L.sepConj L.emp (L.sepConj P R))) K))
      (L.sepConj (L.sepConj C (L.sepConj S (L.sepConj L.emp R)))
        (L.sepConj L.emp (L.sepConj L.emp (L.sepConj P K)))) := by
  letI : IpmLogic Prop_ := L
  rw [IpmLogic.sepConj_emp C, L.emp_sepConj, L.emp_sepConj, L.emp_sepConj, L.emp_sepConj]
  rw [L.sepConj_assoc S (L.sepConj P R) K]
  rw [L.sepConj_assoc P R K]
  rw [IpmLogic.sepConj_left_comm P R]
  rw [← L.sepConj_assoc S R (L.sepConj P K)]
  rw [← L.sepConj_assoc C (L.sepConj S R) (L.sepConj P K)]
  exact L.entails_refl _

private theorem rearr_cisc_traced {Prop_ : Type} (L : IpmLogic Prop_) (C D S T I P R K : Prop_) :
    L.Entails
      (L.sepConj (L.sepConj C D) (L.sepConj (L.sepConj S (L.sepConj (L.sepConj T I) (L.sepConj P R))) K))
      (L.sepConj (L.sepConj C (L.sepConj S (L.sepConj T R)))
        (L.sepConj D (L.sepConj I (L.sepConj P K)))) := by
  letI : IpmLogic Prop_ := L
  rw [L.sepConj_assoc C D]
  rw [IpmLogic.sepConj_left_comm D (L.sepConj S _)]
  rw [L.sepConj_assoc T I (L.sepConj P R)]
  -- Move `R` up next to `T`: `I ∗ (P ∗ R)` → `R ∗ (I ∗ P)`.
  have hInner :
      L.sepConj I (L.sepConj P R) = L.sepConj R (L.sepConj I P) := by
    rw [L.sepConj_comm P R, IpmLogic.sepConj_left_comm I R P]
  rw [hInner]
  rw [← L.sepConj_assoc T R (L.sepConj I P)]
  rw [← L.sepConj_assoc S (L.sepConj T R) (L.sepConj I P)]
  rw [L.sepConj_assoc (L.sepConj S (L.sepConj T R)) (L.sepConj I P) (L.sepConj D K)]
  rw [← L.sepConj_assoc C (L.sepConj S (L.sepConj T R))]
  apply IpmLogic.sepConj_mono_right
  rw [IpmLogic.sepConj_left_comm (L.sepConj I P) D K]
  apply IpmLogic.sepConj_mono_right
  rw [L.sepConj_assoc I P K]
  exact L.entails_refl _

private theorem rearr_lr_erased {Prop_ : Type} (L : IpmLogic Prop_) (C S P K : Prop_) :
    L.Entails
      (L.sepConj (L.sepConj C L.emp) (L.sepConj S (L.sepConj L.emp (L.sepConj P K))))
      (L.sepConj (L.sepConj C (L.sepConj S L.emp)) (L.sepConj L.emp (L.sepConj L.emp (L.sepConj P K)))) := by
  letI : IpmLogic Prop_ := L
  rw [IpmLogic.sepConj_emp C, IpmLogic.sepConj_emp S,
    L.emp_sepConj, L.emp_sepConj, ← L.sepConj_assoc C S]
  exact L.entails_refl _

private theorem rearr_lr_traced {Prop_ : Type} (L : IpmLogic Prop_) (C D S T I P K : Prop_) :
    L.Entails
      (L.sepConj (L.sepConj C D) (L.sepConj S (L.sepConj (L.sepConj T I) (L.sepConj P K))))
      (L.sepConj (L.sepConj C (L.sepConj S T)) (L.sepConj D (L.sepConj I (L.sepConj P K)))) := by
  letI : IpmLogic Prop_ := L
  rw [L.sepConj_assoc C D]
  rw [IpmLogic.sepConj_left_comm D S]
  rw [L.sepConj_assoc T I]
  rw [IpmLogic.sepConj_left_comm D T]
  rw [← L.sepConj_assoc S T]
  rw [← L.sepConj_assoc C (L.sepConj S T)]
  exact L.entails_refl _

private theorem rearr_post_cisc {Prop_ : Type} (L : IpmLogic Prop_) (S T R D I P K : Prop_) :
    L.Entails
      (L.sepConj (L.sepConj S (L.sepConj T R)) (L.sepConj D (L.sepConj I (L.sepConj P K))))
      (L.sepConj S (L.sepConj (L.sepConj T (L.sepConj D I)) (L.sepConj P (L.sepConj R K)))) := by
  letI : IpmLogic Prop_ := L
  rw [L.sepConj_assoc S]
  apply IpmLogic.sepConj_mono_right
  rw [L.sepConj_assoc T R]
  rw [IpmLogic.sepConj_left_comm R D]
  rw [IpmLogic.sepConj_left_comm R I]
  rw [IpmLogic.sepConj_left_comm R P]
  rw [← L.sepConj_assoc D I (L.sepConj P (L.sepConj R K))]
  rw [← L.sepConj_assoc T (L.sepConj D I) (L.sepConj P (L.sepConj R K))]
  exact L.entails_refl _

private theorem rearr_post_lr {Prop_ : Type} (L : IpmLogic Prop_) (S T D I P K : Prop_) :
    L.Entails
      (L.sepConj (L.sepConj S T) (L.sepConj D (L.sepConj I (L.sepConj P K))))
      (L.sepConj S (L.sepConj (L.sepConj T (L.sepConj D I)) (L.sepConj P K))) := by
  letI : IpmLogic Prop_ := L
  rw [L.sepConj_assoc S]
  apply IpmLogic.sepConj_mono_right
  rw [← L.sepConj_assoc D I (L.sepConj P K)]
  rw [← L.sepConj_assoc T (L.sepConj D I) (L.sepConj P K)]
  exact L.entails_refl _

/-- Concrete **zero-assumption** end-to-end `L1EntryRel → L1StepRel → L1RetRel` simulation on
    `shape6_div128By64` (`callerReturnSlot = true`, non-empty `preservedLocs = [rbx, rbp, rsp]`)
    across BOTH `LeakModel.erased` and `LeakModel.traced`:
    proves `BlockSimOk` directly from `concrete_shape6_div128_ops_sim` plus the concrete CISC `ret`
    instruction step rule (reading `[entrySp] = retAddr`, bumping `rsp := entrySp + 8`), and composes
    through `l0ToL1_sound_acyclic` to `L1ExitRel` (`L1RetRel`) with ZERO assumed `BlockSimOk`! -/
theorem concrete_shape6_div128_endToEnd_ret {Prop_ : Type} (L : IpmLogic Prop_)
    (H : CiscMachineHooks Prop_ L)
    (B : IslandMachineBridge (ciscL0Machine L H) ciscMachIslandSpec)
    (lm : LeakModel) (ctx : Prop_)
    (envCtx : CiscEnvCtx Prop_) (cfg : CiscCallCfg) (fs : FrameState CiscLoc)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect CiscDivW)) (s0 : CiscState)
    (hDivCond : ∀ cfg' s, B.stepCond lm ctx cfg' 0x406000#64 0x406004#64 (.island (.div128Step .rcx)) s)
    -- Concrete single-instruction CISC `ret` rule at `0x406004`: pops `[rsp] = retAddr`, sets
    -- `rsp := rsp + 8`, jumps to `retAddr`, and appends `[.pc 0x406004]` to the CT trace.
    (hRetStep : ∀ (onExit' : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
      (entrySp retAddr : BitVec 64) (s : CiscState) (tr : List (AsmCore.Effect CiscDivW)),
      s.gpr .rsp = entrySp →
      L.Entails
        (L.sepConj (l1Ctx (ciscL0Machine L H) lm ctx)
          (L.sepConj (H.stateOwn s)
            (L.sepConj (ctTraceMode (ciscL0Machine L H) lm tr)
              (L.ptsTo entrySp .full (Val.encodeLE .w64 (.int .w64 retAddr))))))
        ((ciscL0Machine L H).wpAtEffAt onExit' 0x406004#64 retAddr
          (L.sepConj (H.stateOwn (ciscWriteOneLocDec s (.reg .rsp) (.int .w64 (entrySp + 8#64))))
            (L.sepConj (ctTraceMode (ciscL0Machine L H) lm (tr ++ [.pc 0x406004#64]))
              (L.ptsTo entrySp .full (Val.encodeLE .w64 (.int .w64 retAddr))))))) :
    let cc6 : CallConv CiscLoc :=
      { argLocs := [.reg .rdx, .reg .rax, .reg .rcx],
        retLocs := [.reg .rax, .reg .rdx],
        preservedLocs := ciscPreservedLocs,
        argTys := [.int .w64, .int .w64, .int .w64],
        retTys := [.int .w64, .int .w64],
        stackAlign := 16, callerReturnSlot := true }
    L.Entails
      (L.sepConj (l1Ctx (ciscL0Machine L H) lm ctx)
        (L.sepConj (L1EntryRel (ciscL0Machine L H) lm cfg cc6 fs entryArgs tr0 s0)
          (wpFn (ciscArch L) lm envCtx cfg shape6_div128By64 fs.ab post tailPost onExit entryArgs)))
      ((ciscL0Machine L H).wpAtEff onExit 0x406000#64
        (L1ExitRel (ciscL0Machine L H) lm cfg cc6 fs post tailPost)) := by
  letI : IpmLogic Prop_ := L
  intro cc6
  let M := ciscL0Machine L H
  let mcfg : MachCFG CiscMachInsn :=
    { entry := 0,
      blocks := [{ addr := 0x406000#64, insns := [.island (.div128Step .rcx)], staticPcs := [0x406000#64] }] }
  let entryLocs : BlockId → LocMap CiscLoc := fun _ => LocMap.ofParams cc6.argLocs
  let blkSaved : BlockId → PreservedMap CiscLoc := fun _ => PreservedMap.allInReg (.reg .rsp) cc6
  have hCtxDup : L.Entails (l1Ctx M lm ctx) (L.sepConj (l1Ctx M lm ctx) (l1Ctx M lm ctx)) := by
    have hPers := l1Ctx_pers M lm ctx
    have heq : l1Ctx M lm ctx = L.pers (l1Ctx M lm ctx) := (L.pers_eq_self _ hPers).symm
    have hdup : l1Ctx M lm ctx = L.sepConj (l1Ctx M lm ctx) (l1Ctx M lm ctx) := by
      calc l1Ctx M lm ctx = L.pers (l1Ctx M lm ctx) := heq
        _ = L.sepConj (L.pers (l1Ctx M lm ctx)) (L.pers (l1Ctx M lm ctx)) := L.pers_dup_box _
        _ = L.sepConj (l1Ctx M lm ctx) (l1Ctx M lm ctx) := by rw [← heq]
    exact IpmLogic.entails_of_eq hdup
  have hAll : AllBlocksSimOk M lm ctx cc6 mcfg shape6_div128By64 entryLocs (fun _ => 0) blkSaved (fun _ => .inReg) := by
    refine ⟨rfl, ?_⟩
    intro blkId mb blk hmb hblk
    cases blkId with
    | succ _ => cases hmb
    | zero =>
        simp only [mcfg, shape6_div128By64, List.getElem?_cons_zero, Option.some.injEq] at hmb hblk
        subst hmb; subst hblk
        intro envCtx' cfg' fs' post' tailPost' onExit' jump cont args tr s _ hExitCont
        -- Duplicate `l1Ctx` for ops (`0x406000 → 0x406004`) and `ret` (`0x406004 → fs'.retAddr`).
        refine L.entails_trans (IpmLogic.sepConj_mono_left _ hCtxDup) ?_
        rw [L.sepConj_assoc (l1Ctx M lm ctx) (l1Ctx M lm ctx)]
        have hOps := concrete_shape6_div128_ops_sim L H B lm ctx envCtx' cfg' cc6 rfl
          (fs'.withSpOffset 0) onExit' 0x406000#64 0x406004#64 args tr s
          (fun env' => wpTerm (ciscArch L) lm envCtx' 0 jump post' tailPost' (.ret [1, 0]) env')
          (hDivCond cfg' s)
        refine L.entails_trans (IpmLogic.sepConj_mono_right (l1Ctx M lm ctx) hOps) ?_
        rw [L.sepConj_comm (l1Ctx M lm ctx)]
        refine L.entails_trans (M.wpAtEffAt_frame (l1Ctx M lm ctx) (L.entails_refl _)) ?_
        let midP : BitVec 64 → Prop_ := fun pc' =>
          L.sepConj (L.pure (pc' = 0x406004#64))
            (L.sepConj
              (L.sepExistsT fun s' => L.sepExistsT fun env' => L.sepExistsT fun tr' =>
                L.sepConj
                  (L1StepRel M lm cfg' cc6 (fs'.withSpOffset 0)
                    (LocMap.pushLocs (LocMap.shift (LocMap.ofParams [.reg .rdx, .reg .rax, .reg .rcx]) 3)
                      [.reg .rax, .reg .rdx])
                    (PreservedMap.allInReg (.reg .rsp) cc6) .inReg env' tr' s')
                  (wpTerm (ciscArch L) lm envCtx' 0 jump post' tailPost' (.ret [1, 0]) env'))
              (l1Ctx M lm ctx))
        change L.Entails (M.wpAtEff onExit' 0x406000#64 midP) (M.wpAtEff onExit' 0x406000#64 cont)
        rw [← IpmLogic.sepConj_emp (M.wpAtEff onExit' 0x406000#64 midP)]
        refine L.entails_trans ?_ (M.wpAtEff_bind (mid := midP) (Q := cont))
        apply IpmLogic.sepConj_mono_right
        apply L.sepForallT_intro; intro pc'
        apply L.sepImp_intro
        rw [L.emp_sepConj]
        apply L.pure_sepConj_elim_left; intro hpc; subst hpc
        rw [L.sepExistsT_sepConj_left]; apply L.sepExistsT_elim; intro s'
        rw [L.sepExistsT_sepConj_left]; apply L.sepExistsT_elim; intro env'
        rw [L.sepExistsT_sepConj_left]; apply L.sepExistsT_elim; intro tr'
        rw [L.sepConj_comm _ (l1Ctx M lm ctx)]
        -- Now execute CISC `ret` at `0x406004#64` and discharge `L1RetRel`.
        dsimp only [L1StepRel, wpTerm, retAddrRes, cc6]
        change L.Entails
          (L.sepConj (l1Ctx M lm ctx)
            (L.sepConj
              (L.sepConj (L.pure _)
                (L.sepConj (H.stateOwn s')
                  (L.sepConj (M.leakRes lm tr')
                    (L.sepConj (PreservedMap.interp M (fs'.withSpOffset 0) (PreservedMap.allInReg (.reg .rsp) cc6) s')
                      (L.ptsTo fs'.entrySp .full (Val.encodeLE .w64 (.int .w64 fs'.retAddr)))))))
              (post' (envGetList env' [1, 0]))))
          (M.wpAtEff onExit' 0x406004#64 cont)
        rw [L.sepConj_assoc (L.pure _), IpmLogic.sepConj_left_comm (l1Ctx M lm ctx) (L.pure _)]
        apply L.pure_sepConj_elim_left
        rintro ⟨hMatch, hSp, hTls⟩
        have hSpEq : s'.gpr .rsp = fs'.entrySp := by
          simpa [M, ciscL0Machine, FrameState.withSpOffset, FrameState.currentSp, intToBv64] using hSp
        have hRetVals : cc6.retLocs.map (ciscReadLoc s') = envGetList env' [1, 0] := by
          have hRes :
              resolveLocs
                (LocMap.pushLocs (LocMap.shift (LocMap.ofParams [.reg .rdx, .reg .rax, .reg .rcx]) 3)
                  [.reg .rax, .reg .rdx])
                cc6.retLocs = some [1, 0] := rfl
          exact (resolveLocs_envMatches hMatch hRes).symm
        let retSlot : Prop_ := L.ptsTo fs'.entrySp .full (Val.encodeLE .w64 (.int .w64 fs'.retAddr))
        let pmRes : Prop_ := PreservedMap.interp M (fs'.withSpOffset 0) (PreservedMap.allInReg (.reg .rsp) cc6) s'
        let postP : Prop_ := post' (envGetList env' [1, 0])
        -- Split `l1Ctx` into `l1Ctx` (for `hRetStep`) + `M.ditCtx lm` (for `leakInv_pc`),
        -- and group `(stateOwn s' ∗ ctTraceMode tr' ∗ retSlot)` for `hRetStep`.
        have hPre :
            L.Entails
              (L.sepConj (l1Ctx M lm ctx)
                (L.sepConj
                  (L.sepConj (H.stateOwn s')
                    (L.sepConj (M.leakRes lm tr') (L.sepConj pmRes retSlot)))
                  postP))
              (L.sepConj
                (L.sepConj (l1Ctx M lm ctx)
                  (L.sepConj (H.stateOwn s')
                    (L.sepConj (ctTraceMode M lm tr') retSlot)))
                (L.sepConj (M.ditCtx lm)
                  (L.sepConj (leakInvMode M lm tr')
                    (L.sepConj pmRes postP)))) := by
          refine L.entails_trans (IpmLogic.sepConj_mono_left _ hCtxDup) ?_
          have hDit : L.Entails (l1Ctx M lm ctx) (M.ditCtx lm) := IpmLogic.sepConj_elim_right _ _
          refine L.entails_trans
            (IpmLogic.sepConj_mono_left _ (IpmLogic.sepConj_mono_right _ hDit)) ?_
          cases lm with
          | erased => exact rearr_cisc_erased L _ _ _ _ _
          | traced => exact rearr_cisc_traced L _ _ _ _ _ _ _ _
        let sRet : CiscState := ciscWriteOneLocDec s' (.reg .rsp) (.int .w64 (fs'.entrySp + 8#64))
        have hStep := hRetStep onExit' fs'.entrySp fs'.retAddr s' tr' hSpEq
        let retPost : Prop_ :=
          L.sepConj (H.stateOwn sRet)
            (L.sepConj (M.leakRes lm (tr' ++ [.pc 0x406004#64]))
              (L.sepConj pmRes (L.sepConj retSlot postP)))
        have hRetWp :
            L.Entails
              (L.sepConj (l1Ctx M lm ctx)
                (L.sepConj
                  (L.sepConj (H.stateOwn s')
                    (L.sepConj (M.leakRes lm tr') (L.sepConj pmRes retSlot)))
                  postP))
              (M.wpAtEffAt onExit' 0x406004#64 fs'.retAddr retPost) := by
          refine M.wpAtEffAt_conseq_bupd hPre (M.wpAtEffAt_frame _ hStep) ?_
          have hLeakUpd :
              L.Entails
                (L.sepConj (ctTraceMode M lm (tr' ++ [.pc 0x406004#64]))
                  (L.sepConj (M.ditCtx lm) (leakInvMode M lm tr')))
                (L.bupd (M.leakRes lm (tr' ++ [.pc 0x406004#64]))) := by
            cases lm with
            | erased =>
                simp only [ctTraceMode, leakInvMode, L0Machine.leakRes, M.ditCtx_erased]
                exact L.entails_trans (IpmLogic.affine_elim _) (L.bupd_intro _)
            | traced =>
                simp only [ctTraceMode, leakInvMode]
                rw [IpmLogic.sepConj_left_comm (M.ctTraceOwn _) (M.ditCtx .traced)]
                exact M.leakRes_advance_pc .traced 0x406004#64 tr'
          refine L.entails_trans (rearr_post_cisc L _ _ _ _ _ _ _) ?_
          refine L.entails_trans
            (IpmLogic.sepConj_mono_right (H.stateOwn sRet)
              (IpmLogic.sepConj_mono_left _ hLeakUpd)) ?_
          refine L.entails_trans
            (IpmLogic.sepConj_mono_right (H.stateOwn sRet) (L.bupd_frame_r _ _)) ?_
          exact IpmLogic.bupd_frame_l (H.stateOwn sRet) _
        refine L.entails_trans hRetWp (M.wpAtEff_mono (fun pc'' => ?_))
        -- Postcondition: `pc'' = fs'.retAddr` → `L1RetRel` → `L1ExitRel` → `cont pc''`.
        apply L.pure_sepConj_elim_left; intro hPcEq
        refine L.entails_trans ?_ (hExitCont pc'')
        refine L.entails_trans ?_ (L.sepOr_intro_left _ _)
        have hPmSRet : pmRes = PreservedMap.interp M fs' (PreservedMap.allInReg (.reg .rsp) cc6) sRet := by
          change PreservedMap.interp M fs' (PreservedMap.allInReg (.reg .rsp) cc6) s' =
            PreservedMap.interp M fs' (PreservedMap.allInReg (.reg .rsp) cc6)
              (M.writeLoc s' (.reg .rsp) (.int .w64 (fs'.entrySp + 8#64)))
          exact (PreservedMap.interp_writeLoc_eq M fs' (PreservedMap.allInReg (.reg .rsp) cc6)
            s' (.reg .rsp) (.int .w64 (fs'.entrySp + 8#64)) rfl).symm
        have hRetsSRet : cc6.retLocs.map (M.readLoc sRet) = envGetList env' [1, 0] := by
          rw [← hRetVals]
          dsimp only [cc6, M, ciscL0Machine, sRet, List.map]
          rw [ciscReadLoc_writeOneLocDec_ne s' (.reg .rsp) (.reg .rax) _ (by intro h; cases h),
            ciscReadLoc_writeOneLocDec_ne s' (.reg .rsp) (.reg .rdx) _ (by intro h; cases h)]
        have hSpSRet : M.readSp sRet = (if cc6.callerReturnSlot then fs'.entrySp + 8#64 else fs'.entrySp) := rfl
        have hTlsSRet : M.readTls sRet = (ciscArch L).tlsBase cfg' :=
          (ciscWriteOneLocDec_preserves_tls s' (.reg .rsp) (.int .w64 (fs'.entrySp + 8#64))).trans hTls
        dsimp only [retPost]
        rw [hPmSRet]
        exact l1RetRel_intro M lm cfg' cc6 fs' post' pc'' sRet
          (envGetList env' [1, 0]) (tr' ++ [.pc 0x406004#64]) hPcEq hRetsSRet hSpSRet hTlsSRet
  exact l0ToL1_sound_acyclic M lm ctx cc6 mcfg shape6_div128By64 entryLocs (fun _ => 0)
    blkSaved (fun _ => .inReg) (by decide) rfl rfl rfl rfl rfl (ciscLocsNodup_sound _ rfl) hAll
    envCtx cfg fs post tailPost onExit entryArgs tr0 s0
    { addr := 0x406000#64, insns := [.island (.div128Step .rcx)], staticPcs := [0x406000#64] } rfl

/-- Minimal 1-block function for testing link-register calling conventions (`callerReturnSlot = false`,
    `M.lrLoc? = some (.reg .r10)`): runs `bsfUndef .rax .rdi` and returns `[0]`. -/
@[expose] def fnLinkRegBsf : V4Fn where
  cc := 0
  entry := 0
  blocks :=
    [ { params := [.int .w64]
        ops := [.isaRaw rawBsfUndef [0]]
        term := .ret [0] } ]

/-- Concrete **zero-assumption** end-to-end `L1EntryRel → L1StepRel → L1RetRel` simulation for a
    **link-register** calling convention (`callerReturnSlot = false`, `M.lrLoc? = some (.reg .r10)`,
    non-empty `preservedLocs = [rbx, rbp, rsp]`) across BOTH `LeakModel.erased` and `LeakModel.traced`:
    verifies that `L1EntryRel` binds `M.readLoc s0 (.reg .r10) = .int .w64 fs.retAddr`,
    `checkIsaIslandOp_sound` preserves both `PreservedMap` and `retAddrRes` across `bsfUndef .rax .rdi`,
    and the concrete link-register `ret` (jumping to `s.gpr .r10`) lands at `fs.retAddr` with
    `PreservedMatch` and `sp = entrySp` proved via `l0ToL1_sound_acyclic`! -/
theorem concrete_linkReg_endToEnd_ret {Prop_ : Type} (L : IpmLogic Prop_)
    (H : CiscMachineHooks Prop_ L)
    (B : IslandMachineBridge (ciscL0Machine L H (some (.reg .r10))) ciscMachIslandSpec)
    (lm : LeakModel) (ctx : Prop_)
    (envCtx : CiscEnvCtx Prop_) (cfg : CiscCallCfg) (fs : FrameState CiscLoc)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect CiscDivW)) (s0 : CiscState)
    (hBsfCond : ∀ cfg' s, B.stepCond lm ctx cfg' 0x40b000#64 0x40b004#64 (.island (.bsfUndef .rax .rdi)) s)
    -- Concrete single-instruction link-register `ret` at `0x40b004`: jumps directly to `s.gpr .r10`
    -- without touching `s`, appending `[.pc 0x40b004]` to the CT trace.
    (hLrRetStep : ∀ (onExit' : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
      (s : CiscState) (tr : List (AsmCore.Effect CiscDivW)),
      L.Entails
        (L.sepConj (l1Ctx (ciscL0Machine L H (some (.reg .r10))) lm ctx)
          (L.sepConj (H.stateOwn s)
            (ctTraceMode (ciscL0Machine L H (some (.reg .r10))) lm tr)))
        ((ciscL0Machine L H (some (.reg .r10))).wpAtEffAt onExit' 0x40b004#64 (s.gpr .r10)
          (L.sepConj (H.stateOwn s)
            (ctTraceMode (ciscL0Machine L H (some (.reg .r10))) lm (tr ++ [.pc 0x40b004#64]))))) :
    let M := ciscL0Machine L H (some (.reg .r10))
    let ccLr : CallConv CiscLoc :=
      { argLocs := [.reg .rdi],
        retLocs := [.reg .rax],
        preservedLocs := ciscPreservedLocs,
        argTys := [.int .w64],
        retTys := [.int .w64],
        stackAlign := 16, callerReturnSlot := false }
    L.Entails
      (L.sepConj (l1Ctx M lm ctx)
        (L.sepConj (L1EntryRel M lm cfg ccLr fs entryArgs tr0 s0)
          (wpFn (ciscArch L) lm envCtx cfg fnLinkRegBsf fs.ab post tailPost onExit entryArgs)))
      (M.wpAtEff onExit 0x40b000#64 (L1ExitRel M lm cfg ccLr fs post tailPost)) := by
  letI : IpmLogic Prop_ := L
  intro M ccLr
  let mcfg : MachCFG CiscMachInsn :=
    { entry := 0,
      blocks := [{ addr := 0x40b000#64, insns := [.island (.bsfUndef .rax .rdi)], staticPcs := [0x40b000#64] }] }
  let entryLocs : BlockId → LocMap CiscLoc := fun _ => LocMap.ofParams ccLr.argLocs
  let blkSaved : BlockId → PreservedMap CiscLoc := fun _ => PreservedMap.allInReg (.reg .rsp) ccLr
  have hCtxDup : L.Entails (l1Ctx M lm ctx) (L.sepConj (l1Ctx M lm ctx) (l1Ctx M lm ctx)) := by
    have hPers := l1Ctx_pers M lm ctx
    have heq : l1Ctx M lm ctx = L.pers (l1Ctx M lm ctx) := (L.pers_eq_self _ hPers).symm
    have hdup : l1Ctx M lm ctx = L.sepConj (l1Ctx M lm ctx) (l1Ctx M lm ctx) := by
      calc l1Ctx M lm ctx = L.pers (l1Ctx M lm ctx) := heq
        _ = L.sepConj (L.pers (l1Ctx M lm ctx)) (L.pers (l1Ctx M lm ctx)) := L.pers_dup_box _
        _ = L.sepConj (l1Ctx M lm ctx) (l1Ctx M lm ctx) := by rw [← heq]
    exact IpmLogic.entails_of_eq hdup
  have hAll : AllBlocksSimOk M lm ctx ccLr mcfg fnLinkRegBsf entryLocs (fun _ => 0) blkSaved (fun _ => .inReg) := by
    refine ⟨rfl, ?_⟩
    intro blkId mb blk hmb hblk
    cases blkId with
    | succ _ => cases hmb
    | zero =>
        simp only [mcfg, fnLinkRegBsf, List.getElem?_cons_zero, Option.some.injEq] at hmb hblk
        subst hmb; subst hblk
        intro envCtx' cfg' fs' post' tailPost' onExit' jump cont args tr s _ hExitCont
        refine sim_blockEntry M lm ctx cfg' ccLr (fs'.withSpOffset 0) _ _ _ _ tr s 0 rfl
          _ onExit' 0x40b000#64 cont ?_
        dsimp only [wpOps]
        refine L.entails_trans (IpmLogic.sepConj_mono_left _ hCtxDup) ?_
        rw [L.sepConj_assoc (l1Ctx M lm ctx) (l1Ctx M lm ctx)]
        have hIsland := checkIsaIslandOp_sound M ciscMachIslandSpec B lm ctx envCtx' cfg' ccLr
          (fs'.withSpOffset 0) onExit' 0x40b000#64 0x40b004#64
          (.island (.bsfUndef .rax .rdi))
          (LocMap.ofParams [.reg .rdi])
          (LocMap.pushLocs (LocMap.ofParams [.reg .rdi]) [.reg .rax])
          (PreservedMap.allInReg (.reg .rsp) ccLr) .inReg
          (.isaRaw rawBsfUndef [0]) args.reverse tr s
          (fun env' => wpTerm (ciscArch L) lm envCtx' 0 jump post' tailPost' (.ret [0]) env')
          (island_bsfUndef_check lm)
          (by
            intro r inLocs outs hCls
            simp only [ciscMachIslandSpec, ciscClassifyDec, ciscRegIdx, ciscIsXmm,
              show (0 != 7) = true by decide, show (5 != 7) = true by decide,
              Bool.not_false, Bool.and_self, ↓reduceIte] at hCls
            cases hCls
            exact ⟨rfl, rfl⟩)
          (hBsfCond cfg' s)
        refine L.entails_trans (IpmLogic.sepConj_mono_right (l1Ctx M lm ctx) hIsland) ?_
        rw [L.sepConj_comm (l1Ctx M lm ctx)]
        refine L.entails_trans (M.wpAtEffAt_frame (l1Ctx M lm ctx) (L.entails_refl _)) ?_
        let midP : BitVec 64 → Prop_ := fun pc' =>
          L.sepConj (L.pure (pc' = 0x40b004#64))
            (L.sepConj
              (L.sepExistsT fun s' => L.sepExistsT fun env' => L.sepExistsT fun tr' =>
                L.sepConj
                  (L1StepRel M lm cfg' ccLr (fs'.withSpOffset 0)
                    (LocMap.pushLocs (LocMap.ofParams [.reg .rdi]) [.reg .rax])
                    (PreservedMap.allInReg (.reg .rsp) ccLr) .inReg env' tr' s')
                  (wpTerm (ciscArch L) lm envCtx' 0 jump post' tailPost' (.ret [0]) env'))
              (l1Ctx M lm ctx))
        change L.Entails (M.wpAtEff onExit' 0x40b000#64 midP) (M.wpAtEff onExit' 0x40b000#64 cont)
        rw [← IpmLogic.sepConj_emp (M.wpAtEff onExit' 0x40b000#64 midP)]
        refine L.entails_trans ?_ (M.wpAtEff_bind (mid := midP) (Q := cont))
        apply IpmLogic.sepConj_mono_right
        apply L.sepForallT_intro; intro pc'
        apply L.sepImp_intro
        rw [L.emp_sepConj]
        apply L.pure_sepConj_elim_left; intro hpc; subst hpc
        rw [L.sepExistsT_sepConj_left]; apply L.sepExistsT_elim; intro s'
        rw [L.sepExistsT_sepConj_left]; apply L.sepExistsT_elim; intro env'
        rw [L.sepExistsT_sepConj_left]; apply L.sepExistsT_elim; intro tr'
        rw [L.sepConj_comm _ (l1Ctx M lm ctx)]
        -- Extract `s'.gpr .r10 = fs'.retAddr` from `retAddrRes` inside `L1StepRel`!
        dsimp only [L1StepRel, wpTerm, retAddrRes, ccLr]
        change L.Entails
          (L.sepConj (l1Ctx M lm ctx)
            (L.sepConj
              (L.sepConj (L.pure _)
                (L.sepConj (H.stateOwn s')
                  (L.sepConj (M.leakRes lm tr')
                    (L.sepConj (PreservedMap.interp M (fs'.withSpOffset 0) (PreservedMap.allInReg (.reg .rsp) ccLr) s')
                      (L.pure (ciscReadLoc s' (.reg .r10) = .int .w64 fs'.retAddr))))))
              (post' (envGetList env' [0]))))
          (M.wpAtEff onExit' 0x40b004#64 cont)
        rw [L.sepConj_assoc (L.pure _), IpmLogic.sepConj_left_comm (l1Ctx M lm ctx) (L.pure _)]
        apply L.pure_sepConj_elim_left
        rintro ⟨hMatch, hSp, hTls⟩
        -- Extract `ciscReadLoc s' (.reg .r10) = .int .w64 fs'.retAddr` from `retAddrRes`.
        let pmRes : Prop_ := PreservedMap.interp M (fs'.withSpOffset 0) (PreservedMap.allInReg (.reg .rsp) ccLr) s'
        let postP : Prop_ := post' (envGetList env' [0])
        change L.Entails
          (L.sepConj (l1Ctx M lm ctx)
            (L.sepConj
              (L.sepConj (H.stateOwn s')
                (L.sepConj (M.leakRes lm tr')
                  (L.sepConj pmRes (L.pure (ciscReadLoc s' (.reg .r10) = .int .w64 fs'.retAddr)))))
              postP))
          (M.wpAtEff onExit' 0x40b004#64 cont)
        rw [L.sepConj_assoc (H.stateOwn s')]
        rw [L.sepConj_assoc (M.leakRes lm tr')]
        rw [L.sepConj_assoc pmRes (L.pure _)]
        rw [IpmLogic.sepConj_left_comm pmRes (L.pure _)]
        rw [IpmLogic.sepConj_left_comm (M.leakRes lm tr') (L.pure _)]
        rw [IpmLogic.sepConj_left_comm (H.stateOwn s') (L.pure _)]
        rw [IpmLogic.sepConj_left_comm (l1Ctx M lm ctx) (L.pure _)]
        apply L.pure_sepConj_elim_left
        intro hLrEq
        have hLrBv : s'.gpr .r10 = fs'.retAddr := by
          simp only [ciscReadLoc, ciscIsXmm, Bool.false_eq_true, ↓reduceIte, Val.int.injEq] at hLrEq
          exact eq_of_heq hLrEq.2
        have hSpEq : M.readSp s' = (if ccLr.callerReturnSlot then fs'.entrySp + 8#64 else fs'.entrySp) := by
          simpa [M, ciscL0Machine, ccLr, FrameState.withSpOffset, FrameState.currentSp, intToBv64] using hSp
        have hRetVals : ccLr.retLocs.map (M.readLoc s') = envGetList env' [0] := by
          have hRes :
              resolveLocs (LocMap.pushLocs (LocMap.ofParams [.reg .rdi]) [.reg .rax]) ccLr.retLocs =
                some [0] := rfl
          exact (resolveLocs_envMatches hMatch hRes).symm
        -- Split `l1Ctx` and frame across `hLrRetStep`.
        have hPre :
            L.Entails
              (L.sepConj (l1Ctx M lm ctx)
                (L.sepConj (H.stateOwn s')
                  (L.sepConj (M.leakRes lm tr') (L.sepConj pmRes postP))))
              (L.sepConj
                (L.sepConj (l1Ctx M lm ctx)
                  (L.sepConj (H.stateOwn s') (ctTraceMode M lm tr')))
                (L.sepConj (M.ditCtx lm)
                  (L.sepConj (leakInvMode M lm tr') (L.sepConj pmRes postP)))) := by
          refine L.entails_trans (IpmLogic.sepConj_mono_left _ hCtxDup) ?_
          have hDit : L.Entails (l1Ctx M lm ctx) (M.ditCtx lm) := IpmLogic.sepConj_elim_right _ _
          refine L.entails_trans
            (IpmLogic.sepConj_mono_left _ (IpmLogic.sepConj_mono_right _ hDit)) ?_
          cases lm with
          | erased => exact rearr_lr_erased L _ _ _ _
          | traced => exact rearr_lr_traced L _ _ _ _ _ _ _
        have hStep := hLrRetStep onExit' s' tr'
        rw [hLrBv] at hStep
        let retPost : Prop_ :=
          L.sepConj (H.stateOwn s')
            (L.sepConj (M.leakRes lm (tr' ++ [.pc 0x40b004#64]))
              (L.sepConj pmRes postP))
        have hRetWp :
            L.Entails
              (L.sepConj (l1Ctx M lm ctx)
                (L.sepConj (H.stateOwn s')
                  (L.sepConj (M.leakRes lm tr') (L.sepConj pmRes postP))))
              (M.wpAtEffAt onExit' 0x40b004#64 fs'.retAddr retPost) := by
          refine M.wpAtEffAt_conseq_bupd hPre (M.wpAtEffAt_frame _ hStep) ?_
          have hLeakUpd :
              L.Entails
                (L.sepConj (ctTraceMode M lm (tr' ++ [.pc 0x40b004#64]))
                  (L.sepConj (M.ditCtx lm) (leakInvMode M lm tr')))
                (L.bupd (M.leakRes lm (tr' ++ [.pc 0x40b004#64]))) := by
            cases lm with
            | erased =>
                simp only [ctTraceMode, leakInvMode, L0Machine.leakRes, M.ditCtx_erased]
                exact L.entails_trans (IpmLogic.affine_elim _) (L.bupd_intro _)
            | traced =>
                simp only [ctTraceMode, leakInvMode]
                rw [IpmLogic.sepConj_left_comm (M.ctTraceOwn _) (M.ditCtx .traced)]
                exact M.leakRes_advance_pc .traced 0x40b004#64 tr'
          refine L.entails_trans (rearr_post_lr L _ _ _ _ _ _) ?_
          refine L.entails_trans
            (IpmLogic.sepConj_mono_right (H.stateOwn s') (IpmLogic.sepConj_mono_left _ hLeakUpd)) ?_
          refine L.entails_trans
            (IpmLogic.sepConj_mono_right (H.stateOwn s') (L.bupd_frame_r _ _)) ?_
          exact IpmLogic.bupd_frame_l (H.stateOwn s') _
        refine L.entails_trans hRetWp (M.wpAtEff_mono (fun pc'' => ?_))
        apply L.pure_sepConj_elim_left; intro hPcEq
        refine L.entails_trans ?_ (hExitCont pc'')
        refine L.entails_trans ?_ (L.sepOr_intro_left _ _)
        dsimp only [retPost]
        refine L.entails_trans ?_
          (l1RetRel_intro M lm cfg' ccLr fs' post' pc'' s'
            (envGetList env' [0]) (tr' ++ [.pc 0x40b004#64]) hPcEq hRetVals hSpEq hTls)
        apply IpmLogic.sepConj_mono_right
        apply IpmLogic.sepConj_mono_right
        apply IpmLogic.sepConj_mono_right
        refine L.entails_trans (IpmLogic.entails_of_eq (L.emp_sepConj postP).symm) ?_
        exact IpmLogic.sepConj_mono_left postP (L.pure_intro hLrEq)
  exact l0ToL1_sound_acyclic M lm ctx ccLr mcfg fnLinkRegBsf entryLocs (fun _ => 0)
    blkSaved (fun _ => .inReg) (by decide) rfl rfl rfl rfl rfl (ciscLocsNodup_sound _ rfl) hAll
    envCtx cfg fs post tailPost onExit entryArgs tr0 s0
    { addr := 0x40b000#64, insns := [.island (.bsfUndef .rax .rdi)], staticPcs := [0x40b000#64] } rfl

end ProofLib.Core.Testing.V4.L1Tests
