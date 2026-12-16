/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.L1.Cert1
public import ProofLib.Arm64.V4.Arm64Rules

/-!
# AArch64 V4 Cert 1 Block Checker & `L0 → L1` Soundness Bridge (`ProofLib.Arm64.V4.Arm64Cert1`)

Instantiates `ProofLib.V4.L1.L1BlockChecker` (`arm64L1BlockChecker`) over `arm64L0Machine`,
`arm64V4Arch`, and `arm64DefaultCallConvTable`, and exports whole-function Cert 1 soundness
theorems in both `LeakModel.erased` and `LeakModel.traced`:

- `arm64_l0ToL1_sound_of_check_fuel`: fuel-bounded whole-function soundness (supports loops)
  from a single `decide +kernel` check `checkL0L1 (arm64CheckData lm ccTable hints mcfg) mcfg fn = true`.
- `arm64_l0ToL1_sound_of_check_acyclic`: fuel-free whole-function soundness for forward-acyclic
  CFGs (`fnIsForwardAcyclic fn = true`).
- `arm64_l0ToL1_sound_of_blocks_fuel` / `arm64_l0ToL1_sound_of_blocks_acyclic`: sharded
  balanced-`ListForall2` variants for large functions verified in parallel block slices.

- **Layer / Role**: AArch64 V4 Cert 1 bridge (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
-/

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1

public section

namespace ProofLib.Arm64.V4

/-! ## 1. Per-Block Lifting Hints & Decidable Entry/Block Checker Data -/

/-- Static per-block lifting annotations supplied by the AArch64 lifter for Cert 1 checking. -/
structure Arm64BlockHints where
  /-- Symbolic location map at each block's entry (indexed by block parameter variables). -/
  entryLocs : BlockId → LocMap Arm64Loc
  /-- Stack-pointer offset relative to `entrySp` at each block's entry. -/
  blkSpOff : BlockId → Int := fun _ => 0
  /-- Callee-saved register state (`inReg` vs. `spilled`) at each block's entry. -/
  blkSaved : BlockId → PreservedMap Arm64Loc
  /-- Return-address state (`inReg` vs. `spilled`) at each block's entry. -/
  blkRetState : BlockId → SavedLocState := fun _ => .inReg
  /-- Optional stack spill-slot descriptors for `[sp + imm]` → `allocaAddr` demotion. -/
  blkSpills : BlockId → List SpillSlotDesc := fun _ => []

/-- Convenience hints for a single-block (or uniform-frame) function under calling convention `cc`
    with entry parameters `cc.argLocs`, `spOffset = 0`, all callee-saved registers in-register,
    return address in `x30`, and optional spill-slot descriptors `spills`. -/
@[expose] def arm64DefaultHints (cc : CallConv Arm64Loc)
    (extraLocs : BlockId → LocMap Arm64Loc := fun _ => [])
    (extraSpOff : BlockId → Int := fun _ => 0)
    (spills : List SpillSlotDesc := []) : Arm64BlockHints where
  entryLocs := fun bid =>
    if bid == 0 then @LocMap.ofParams Arm64Loc arm64LocDecEq cc.argLocs else extraLocs bid
  blkSpOff := fun bid => if bid == 0 then 0 else extraSpOff bid
  blkSaved := fun _ => @PreservedMap.allInReg Arm64Loc arm64LocDecEq Arm64Loc.sp cc
  blkRetState := fun _ => .inReg
  blkSpills := fun _ => spills

/-- Kernel-reducible entry-condition check for AArch64 Cert 1. -/
@[expose] def arm64CheckEntry (ccTable : CallConvTable Arm64Loc) (hints : Arm64BlockHints)
    (mcfg : MachCFG Instr) (fn : V4Fn) : Bool :=
  match ccTable.lookup fn.cc with
  | none => false
  | some cc =>
      (mcfg.entry == fn.entry) &&
      arm64LocMapEq (hints.entryLocs fn.entry)
        (@LocMap.ofParams Arm64Loc arm64LocDecEq cc.argLocs) &&
      decide (hints.blkSpOff fn.entry = 0) &&
      arm64SavedMapEq (hints.blkSaved fn.entry)
        (@PreservedMap.allInReg Arm64Loc arm64LocDecEq Arm64Loc.sp cc) &&
      SavedLocState.beq (hints.blkRetState fn.entry) .inReg &&
      arm64LocsNodup cc.argLocs &&
      (mcfg.blocks.length == fn.blocks.length)

/-- Pure computable `L1CheckData Instr` for AArch64 Cert 1 checking, suitable for
    `decide +kernel` in both `LeakModel.erased` and `LeakModel.traced`. -/
@[expose] def arm64CheckData (lm : LeakModel) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64BlockHints) (mcfgCode : MachCFG Instr) : L1CheckData Instr where
  checkEntry := arm64CheckEntry ccTable hints
  checkBlock := fun mcfg fn blkId mb blk =>
    match ccTable.lookup fn.cc with
    | none => false
    | some cc =>
        checkArm64Block lm cc mcfgCode mcfg hints.entryLocs hints.blkSpOff hints.blkSaved
          hints.blkRetState hints.blkSpills blkId mb blk

/-! ## 2. Kernel-Reducible Equality Soundness Helpers -/

private theorem arm64LocEq_eq {a b : Arm64Loc} (h : arm64LocEq a b = true) : a = b :=
  arm64LocIdx_inj (eq_of_beq h)

private theorem arm64LocMapEq_eq :
    ∀ {m1 m2 : LocMap Arm64Loc}, arm64LocMapEq m1 m2 = true → m1 = m2
  | [], [], _ => rfl
  | (l1, v1) :: r1, (l2, v2) :: r2, h => by
      simp only [arm64LocMapEq, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨hl, hv⟩, hr⟩
      rw [arm64LocEq_eq hl, hv, arm64LocMapEq_eq hr]
  | [], _ :: _, h => by simp [arm64LocMapEq] at h
  | _ :: _, [], h => by simp [arm64LocMapEq] at h

private theorem savedLocState_beq_eq {a b : SavedLocState} (h : SavedLocState.beq a b = true) :
    a = b := by
  cases a <;> cases b <;> simp [SavedLocState.beq] at h
  · rfl
  · rename_i o1 w1 o2 w2
    rcases h with ⟨ho, hw⟩
    subst ho
    cases w1 <;> cases w2 <;> simp [memWEq] at hw <;> rfl

private theorem arm64SavedMapEq_eq :
    ∀ {m1 m2 : PreservedMap Arm64Loc}, arm64SavedMapEq m1 m2 = true → m1 = m2
  | [], [], _ => rfl
  | (l1, s1) :: r1, (l2, s2) :: r2, h => by
      simp only [arm64SavedMapEq, Bool.and_eq_true] at h
      rcases h with ⟨⟨hl, hs⟩, hr⟩
      rw [arm64LocEq_eq hl, savedLocState_beq_eq hs, arm64SavedMapEq_eq hr]
  | [], _ :: _, h => by simp [arm64SavedMapEq] at h
  | _ :: _, [], h => by simp [arm64SavedMapEq] at h

private theorem arm64CheckEntry_sound (ccTable : CallConvTable Arm64Loc) (hints : Arm64BlockHints)
    (mcfg : MachCFG Instr) (fn : V4Fn)
    (h : arm64CheckEntry ccTable hints mcfg fn = true) :
    ∃ cc,
      ccTable.lookup fn.cc = some cc ∧
      mcfg.entry = fn.entry ∧
      hints.entryLocs fn.entry = @LocMap.ofParams Arm64Loc arm64LocDecEq cc.argLocs ∧
      hints.blkSpOff fn.entry = 0 ∧
      hints.blkSaved fn.entry = @PreservedMap.allInReg Arm64Loc arm64LocDecEq Arm64Loc.sp cc ∧
      hints.blkRetState fn.entry = .inReg ∧
      cc.argLocs.Nodup ∧
      mcfg.blocks.length = fn.blocks.length := by
  unfold arm64CheckEntry at h
  cases hCc : ccTable.lookup fn.cc with
  | none => rw [hCc] at h; cases h
  | some cc =>
      rw [hCc] at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨hEntry, hLocs⟩, hSp⟩, hSaved⟩, hRet⟩, hNodup⟩, hLen⟩
      exact ⟨cc, rfl, hEntry, arm64LocMapEq_eq hLocs, hSp, arm64SavedMapEq_eq hSaved,
        savedLocState_beq_eq hRet, arm64LocsNodup_sound cc.argLocs hNodup, hLen⟩

/-! ## 3. `arm64L1BlockChecker` & Whole-Function Cert 1 Soundness Theorems -/

/-- Concrete AArch64 `L1BlockChecker` instance connecting `arm64CheckData`, `arm64L0Machine`,
    `arm64V4Arch`, and `arm64CfgCtx lm mcfgCode` for both `LeakModel.erased` and
    `LeakModel.traced`. -/
def arm64L1BlockChecker (lm : LeakModel) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64BlockHints) (mcfgCode : MachCFG Instr) :
    L1BlockChecker AtomSep.SepProp arm64V4Arch Instr arm64L0Machine lm (arm64CfgCtx lm mcfgCode) where
  data := arm64CheckData lm ccTable hints mcfgCode
  ccTable := ccTable
  entryLocs := fun _ _ => hints.entryLocs
  blkSpOff := fun _ _ => hints.blkSpOff
  blkSaved := fun _ _ => hints.blkSaved
  blkRetState := fun _ _ => hints.blkRetState
  checkEntry_sound := fun mcfg fn h => arm64CheckEntry_sound ccTable hints mcfg fn h
  checkBlock_sound := fun mcfg fn cc blkId mb blk hCc hBlk => by
    dsimp only [arm64CheckData] at hBlk
    rw [hCc] at hBlk
    exact checkArm64Block_sound lm cc mcfgCode mcfg hints.entryLocs hints.blkSpOff hints.blkSaved
      hints.blkRetState hints.blkSpills blkId mb blk hBlk

/-- Fuel-bounded whole-function AArch64 `L0 → L1` Cert 1 soundness theorem (supports cyclic CFGs
    / loops) from a single `decide +kernel` check, valid in both `.erased` and `.traced` modes. -/
theorem arm64_l0ToL1_sound_of_check_fuel
    (lm : LeakModel) (ccTable : CallConvTable Arm64Loc) (hints : Arm64BlockHints)
    (mcfg : MachCFG Instr) (fn : V4Fn)
    (hChk : checkL0L1 (arm64CheckData lm ccTable hints mcfg) mcfg fn = true)
    (cc : CallConv Arm64Loc) (hcc : ccTable.lookup fn.cc = some cc)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect RegWidth)) (s0 : _root_.Arm64.State)
    (entryMb : MachBlock Instr) (hEntryMb : mcfg.blocks[mcfg.entry]? = some entryMb)
    (fuel : Nat) :
    (l1Ctx arm64L0Machine lm (arm64CfgCtx lm mcfg) ∗
      L1EntryRel arm64L0Machine lm cfg cc fs entryArgs tr0 s0 ∗
      wpFn arm64V4Arch lm envCtx cfg fn fs.ab post tailPost onExit entryArgs) ⊢
    arm64L0Machine.wpAtEff onExit entryMb.addr
      (L1FuelPost arm64L0Machine lm cfg cc mcfg fs hints.entryLocs hints.blkSpOff
        hints.blkSaved hints.blkRetState post tailPost) :=
  l0ToL1_sound_of_check_fuel (arm64L1BlockChecker lm ccTable hints mcfg)
    mcfg fn hChk cc hcc envCtx cfg fs post tailPost onExit entryArgs tr0 s0 entryMb hEntryMb fuel

/-- Fuel-free whole-function AArch64 `L0 → L1` Cert 1 soundness theorem for forward-acyclic CFGs
    from a single `decide +kernel` check, valid in both `.erased` and `.traced` modes. -/
theorem arm64_l0ToL1_sound_of_check_acyclic
    (lm : LeakModel) (ccTable : CallConvTable Arm64Loc) (hints : Arm64BlockHints)
    (mcfg : MachCFG Instr) (fn : V4Fn)
    (hAcyc : fnIsForwardAcyclic fn = true)
    (hChk : checkL0L1 (arm64CheckData lm ccTable hints mcfg) mcfg fn = true)
    (cc : CallConv Arm64Loc) (hcc : ccTable.lookup fn.cc = some cc)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect RegWidth)) (s0 : _root_.Arm64.State)
    (entryMb : MachBlock Instr) (hEntryMb : mcfg.blocks[mcfg.entry]? = some entryMb) :
    (l1Ctx arm64L0Machine lm (arm64CfgCtx lm mcfg) ∗
      L1EntryRel arm64L0Machine lm cfg cc fs entryArgs tr0 s0 ∗
      wpFn arm64V4Arch lm envCtx cfg fn fs.ab post tailPost onExit entryArgs) ⊢
    arm64L0Machine.wpAtEff onExit entryMb.addr
      (L1ExitRel arm64L0Machine lm cfg cc fs post tailPost) :=
  l0ToL1_sound_of_check_acyclic (arm64L1BlockChecker lm ccTable hints mcfg)
    mcfg fn hAcyc hChk cc hcc envCtx cfg fs post tailPost onExit entryArgs tr0 s0 entryMb hEntryMb

/-- Sharded balanced-`ListForall2` fuel-bounded AArch64 `L0 → L1` Cert 1 soundness theorem for
    large functions checked across parallel block slices (`checkL0L1Slice`). -/
theorem arm64_l0ToL1_sound_of_blocks_fuel
    (lm : LeakModel) (ccTable : CallConvTable Arm64Loc) (hints : Arm64BlockHints)
    (mcfg : MachCFG Instr) (fn : V4Fn)
    (hEntry : arm64CheckEntry ccTable hints mcfg fn = true)
    (hBlocks : L0L1BlocksOk (arm64CheckData lm ccTable hints mcfg) mcfg fn)
    (cc : CallConv Arm64Loc) (hcc : ccTable.lookup fn.cc = some cc)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect RegWidth)) (s0 : _root_.Arm64.State)
    (entryMb : MachBlock Instr) (hEntryMb : mcfg.blocks[mcfg.entry]? = some entryMb)
    (fuel : Nat) :
    (l1Ctx arm64L0Machine lm (arm64CfgCtx lm mcfg) ∗
      L1EntryRel arm64L0Machine lm cfg cc fs entryArgs tr0 s0 ∗
      wpFn arm64V4Arch lm envCtx cfg fn fs.ab post tailPost onExit entryArgs) ⊢
    arm64L0Machine.wpAtEff onExit entryMb.addr
      (L1FuelPost arm64L0Machine lm cfg cc mcfg fs hints.entryLocs hints.blkSpOff
        hints.blkSaved hints.blkRetState post tailPost) :=
  l0ToL1_sound_of_blocks_fuel (arm64L1BlockChecker lm ccTable hints mcfg)
    mcfg fn hEntry hBlocks cc hcc envCtx cfg fs post tailPost onExit entryArgs tr0 s0
    entryMb hEntryMb fuel

/-- Sharded balanced-`ListForall2` fuel-free AArch64 `L0 → L1` Cert 1 soundness theorem for
    large forward-acyclic functions checked across parallel block slices (`checkL0L1Slice`). -/
theorem arm64_l0ToL1_sound_of_blocks_acyclic
    (lm : LeakModel) (ccTable : CallConvTable Arm64Loc) (hints : Arm64BlockHints)
    (mcfg : MachCFG Instr) (fn : V4Fn)
    (hAcyc : fnIsForwardAcyclic fn = true)
    (hEntry : arm64CheckEntry ccTable hints mcfg fn = true)
    (hBlocks : L0L1BlocksOk (arm64CheckData lm ccTable hints mcfg) mcfg fn)
    (cc : CallConv Arm64Loc) (hcc : ccTable.lookup fn.cc = some cc)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect RegWidth)) (s0 : _root_.Arm64.State)
    (entryMb : MachBlock Instr) (hEntryMb : mcfg.blocks[mcfg.entry]? = some entryMb) :
    (l1Ctx arm64L0Machine lm (arm64CfgCtx lm mcfg) ∗
      L1EntryRel arm64L0Machine lm cfg cc fs entryArgs tr0 s0 ∗
      wpFn arm64V4Arch lm envCtx cfg fn fs.ab post tailPost onExit entryArgs) ⊢
    arm64L0Machine.wpAtEff onExit entryMb.addr
      (L1ExitRel arm64L0Machine lm cfg cc fs post tailPost) :=
  l0ToL1_sound_of_blocks_acyclic (arm64L1BlockChecker lm ccTable hints mcfg)
    mcfg fn hAcyc hEntry hBlocks cc hcc envCtx cfg fs post tailPost onExit entryArgs tr0 s0
    entryMb hEntryMb

/-- Fuel-free cyclic total-correctness whole-function AArch64 `L0 → L1` Cert 1 soundness theorem
    from a single `decide +kernel` check, valid in both `.erased` and `.traced` modes. -/
theorem arm64_l0ToL1_sound_of_check_term
    (lm : LeakModel) (ccTable : CallConvTable Arm64Loc) (hints : Arm64BlockHints)
    (mcfg : MachCFG Instr) (fn : V4Fn)
    (hChk : checkL0L1 (arm64CheckData lm ccTable hints mcfg) mcfg fn = true)
    (cc : CallConv Arm64Loc) (hcc : ccTable.lookup fn.cc = some cc)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect RegWidth)) (s0 : _root_.Arm64.State)
    (entryMb : MachBlock Instr) (hEntryMb : mcfg.blocks[mcfg.entry]? = some entryMb) :
    (l1Ctx arm64L0Machine lm (arm64CfgCtx lm mcfg) ∗
      L1EntryRel arm64L0Machine lm cfg cc fs entryArgs tr0 s0 ∗
      wpFnTerm arm64V4Arch lm envCtx cfg fn fs.ab post tailPost onExit entryArgs) ⊢
    arm64L0Machine.wpAtEff onExit entryMb.addr
      (L1ExitRel arm64L0Machine lm cfg cc fs post tailPost) :=
  l0ToL1_sound_of_check_term (arm64L1BlockChecker lm ccTable hints mcfg)
    mcfg fn hChk cc hcc envCtx cfg fs post tailPost onExit entryArgs tr0 s0 entryMb hEntryMb

/-- Sharded balanced-`ListForall2` fuel-free cyclic total-correctness AArch64 `L0 → L1` Cert 1
    soundness theorem for large functions checked across parallel block slices. -/
theorem arm64_l0ToL1_sound_of_blocks_term
    (lm : LeakModel) (ccTable : CallConvTable Arm64Loc) (hints : Arm64BlockHints)
    (mcfg : MachCFG Instr) (fn : V4Fn)
    (hEntry : arm64CheckEntry ccTable hints mcfg fn = true)
    (hBlocks : L0L1BlocksOk (arm64CheckData lm ccTable hints mcfg) mcfg fn)
    (cc : CallConv Arm64Loc) (hcc : ccTable.lookup fn.cc = some cc)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect RegWidth)) (s0 : _root_.Arm64.State)
    (entryMb : MachBlock Instr) (hEntryMb : mcfg.blocks[mcfg.entry]? = some entryMb) :
    (l1Ctx arm64L0Machine lm (arm64CfgCtx lm mcfg) ∗
      L1EntryRel arm64L0Machine lm cfg cc fs entryArgs tr0 s0 ∗
      wpFnTerm arm64V4Arch lm envCtx cfg fn fs.ab post tailPost onExit entryArgs) ⊢
    arm64L0Machine.wpAtEff onExit entryMb.addr
      (L1ExitRel arm64L0Machine lm cfg cc fs post tailPost) :=
  l0ToL1_sound_of_blocks_term (arm64L1BlockChecker lm ccTable hints mcfg)
    mcfg fn hEntry hBlocks cc hcc envCtx cfg fs post tailPost onExit entryArgs tr0 s0
    entryMb hEntryMb

end ProofLib.Arm64.V4

end
