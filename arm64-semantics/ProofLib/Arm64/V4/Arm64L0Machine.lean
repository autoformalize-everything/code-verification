/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.Syntax
public import Arm64.Trusted.ISA.State
public import ProofLib.Core.V4.L1.Machine
public import ProofLib.Core.V4.L1.StateRel
public import ProofLib.Core.V4.L1.Prologue
public import ProofLib.Core.V4.L1.IslandCheck
public import ProofLib.Arm64.V4.Arm64Loc
public import ProofLib.Arm64.V4.Arm64Raw
public import ProofLib.Arm64.V4.Arm64CallConv
public import ProofLib.Arm64.V4.Arm64Syscall
public import ProofLib.Arm64.V4.Arm64V4Arch
public import ProofLib.Effects.Hoare
public import ProofLib.BV.EvalPure
public import ProofLib.BV.MemEval
public import ProofLib.BV.Atomics

import ProofLib.Effects.Theory
import ProofLib.Logic.World
import ProofLib.IPM.Dsl

/-!
# Concrete AArch64 `L0Machine` & `IslandMachineBridge` (`ProofLib.Arm64.V4.Arm64L0Machine`)

Instantiates `ProofLib.V4.L1.L0Machine` (`arm64L0Machine`) and `ProofLib.V4.L1.IslandMachineBridge`
(`arm64IslandMachineBridge`) connecting `Arm64.Trusted.ISA.Eval` (`AtomSep.ExecAtEff` /
`AtomSep.Effects.WpAtEff`) with `arm64V4Arch`, `Arm64Loc`, `arm64IslandSpec`,
`arm64DefaultCallConvTable`, and `arm64SyscallContract`.

- **Layer / Role**: AArch64 V4 L0 → L1 machine carrier (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
- **Dual Leakage Mode**:
  - `LeakModel.erased`: zero trace or `ditOwn` overhead (`ditCtx = emp`, `leakRes = emp`).
  - `LeakModel.traced`: persistent `ditOwn .discarded true` in `□ctx`, `ctTraceOwn tr`, and
    fail-closed `⌜AsmCore.ctTrace? tr = some tr⌝` trace validity.
-/

namespace ProofLib.Arm64.V4

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1

public section

/-! ## 1. Cross-Module Kernel-Reducible `DecidableEq Arm64Loc` & `Nodup` -/

/-- Bijective natural index for `Arm64Loc` (`0..67`, kernel-reducible across `module` boundaries). -/
@[expose] def arm64LocIdx : Arm64Loc → Nat
  | .x n => n.val
  | .sp => 31
  | .v n => 32 + n.val
  | .flagN => 64
  | .flagZ => 65
  | .flagC => 66
  | .flagV => 67

theorem arm64LocIdx_inj {a b : Arm64Loc} (h : arm64LocIdx a = arm64LocIdx b) : a = b := by
  cases a with
  | x n =>
    cases b with
    | x m => simp only [arm64LocIdx] at h; exact congrArg Arm64Loc.x (Fin.ext h)
    | sp => simp only [arm64LocIdx] at h; omega
    | v m => simp only [arm64LocIdx] at h; omega
    | flagN | flagZ | flagC | flagV => simp only [arm64LocIdx] at h; omega
  | sp =>
    cases b with
    | x m => simp only [arm64LocIdx] at h; omega
    | sp => rfl
    | v m => simp only [arm64LocIdx] at h; omega
    | flagN | flagZ | flagC | flagV => simp only [arm64LocIdx] at h; omega
  | v n =>
    cases b with
    | x m => simp only [arm64LocIdx] at h; omega
    | sp => simp only [arm64LocIdx] at h; omega
    | v m => simp only [arm64LocIdx] at h; exact congrArg Arm64Loc.v (Fin.ext (by omega))
    | flagN | flagZ | flagC | flagV => simp only [arm64LocIdx] at h; omega
  | flagN => cases b <;> simp only [arm64LocIdx] at h <;> first | rfl | omega
  | flagZ => cases b <;> simp only [arm64LocIdx] at h <;> first | rfl | omega
  | flagC => cases b <;> simp only [arm64LocIdx] at h <;> first | rfl | omega
  | flagV => cases b <;> simp only [arm64LocIdx] at h <;> first | rfl | omega

/-- Exposed kernel-reducible `DecidableEq Arm64Loc` for fast `decide +kernel` Cert 1 checking. -/
@[expose] def arm64LocDecEq (a b : Arm64Loc) : Decidable (a = b) :=
  if h : arm64LocIdx a = arm64LocIdx b then isTrue (arm64LocIdx_inj h)
  else isFalse fun heq => h (congrArg arm64LocIdx heq)

/-- Kernel-reducible duplicate check on `List Arm64Loc`. -/
@[expose] def arm64LocsNodup : List Arm64Loc → Bool
  | [] => true
  | l :: rest => !rest.any (fun x => arm64LocIdx x == arm64LocIdx l) && arm64LocsNodup rest

theorem arm64LocsNodup_sound : ∀ ls : List Arm64Loc, arm64LocsNodup ls = true → ls.Nodup
  | [], _ => List.nodup_nil
  | l :: rest, h => by
    simp only [arm64LocsNodup, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq] at h
    refine List.nodup_cons.mpr ⟨?_, arm64LocsNodup_sound rest h.2⟩
    intro hmem
    exact h.1 l hmem rfl

/-! ## 2. Concrete AArch64 `L0Machine` Instance (`arm64L0Machine`) -/

/-- Dynamic concrete effects emitted for `.leakInputs` raw islands (`nonDit` operand words). -/
@[expose] def arm64RawInputsEffs (_id : RawId) (ins : List Val) :
    List (AsmCore.Effect RegWidth) :=
  [.nonDit (ins.flatMap arm64ValToWord64s)]

theorem arm64RawInputsEffs_ctSafe (id : RawId) (ins : List Val) :
    CtSafeEffects (arm64RawInputsEffs id ins) := by
  intro e he
  simp only [arm64RawInputsEffs, List.mem_singleton] at he
  subst he
  rfl

/-- Concrete `LeakEvent` → `List (AsmCore.Effect RegWidth)` translator for AArch64. -/
@[expose] def arm64TranslateLeak : LeakEvent → List (AsmCore.Effect RegWidth) :=
  defaultTranslateLeakEvent arm64DivWidth arm64RawInputsEffs

/-- Optional discarded `tpidrOwn` ownership controlled by `useTpidr`:
    `true` yields `tpidrOwn .discarded tp` (definitionally identical to `arm64StateOwn`);
    `false` yields `emp` (zero `tpidrOwn` obligations for `MRS TPIDR_EL0`-free / `SVC #0`-free code). -/
@[expose] def arm64TpidrOwnOpt (useTpidr : Bool) (tp : BitVec 64) : AtomSep.SepProp :=
  if useTpidr then AtomSep.tpidrOwn .discarded tp else AtomSep.emp

/-- Parameterized architectural state ownership (`regsOwn` + optional discarded `tpidrOwn`). -/
@[expose] def arm64StateOwnOpt (useTpidr : Bool) (s : _root_.Arm64.State) : AtomSep.SepProp :=
  AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0

/-- Full architectural state ownership (`regsOwn` + discarded `tpidrOwn`) for `arm64L0Machine`.
    Definitionally equal to `arm64StateOwnOpt true`. -/
@[expose] def arm64StateOwn (s : _root_.Arm64.State) : AtomSep.SepProp :=
  AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ AtomSep.tpidrOwn .discarded s.tpidrEl0

/-- True iff `insn` directly reads or threads `TPIDR_EL0` (`MRS Xt, TPIDR_EL0` or `SVC #0`). -/
@[expose] def insnUsesTpidr : Instr → Bool
  | .sysReg true 0x5e82#15 _ => true
  | .system false 0#16 => true
  | _ => false

/-- True iff `insn` directly reads `TPIDR_EL0` (`MRS Xt, TPIDR_EL0`). Unlike `insnUsesTpidr`,
    returns `false` for `SVC #0`. -/
@[expose] def insnReadsTpidr : Instr → Bool
  | .sysReg true 0x5e82#15 _ => true
  | _ => false

theorem insnUsesTpidr_of_insnReadsTpidr {insn : Instr} (h : insnReadsTpidr insn = true) :
    insnUsesTpidr insn = true := by
  cases insn with
  | sysReg isRead sysCode rt =>
      cases isRead with
      | false => simp [insnReadsTpidr] at h
      | true =>
          by_cases hc : sysCode = 0x5e82#15
          · subst hc; rfl
          · simp [insnReadsTpidr, hc] at h
  | _ => simp [insnReadsTpidr] at h

theorem insnReadsTpidr_false_of_insnUsesTpidr_false {insn : Instr}
    (h : insnUsesTpidr insn = false) : insnReadsTpidr insn = false := by
  cases hR : insnReadsTpidr insn with
  | false => rfl
  | true => exact absurd (insnUsesTpidr_of_insnReadsTpidr hR) (by rw [h]; decide)

/-- Concrete traced-mode trace invariant certifying every accumulated effect is CT-admissible. -/
@[expose] def arm64LeakInv (tr : List (AsmCore.Effect RegWidth)) : AtomSep.SepProp :=
  AtomSep.pure (AsmCore.ctTrace? tr = some tr)

theorem arm64_leakInv_pc_proof (pc : BitVec 64) (tr : List (AsmCore.Effect RegWidth)) :
    (AtomSep.ditOwn .discarded true ∗ arm64LeakInv tr) ⊢
      AtomSep.bupd (arm64LeakInv (tr ++ [.pc pc])) := by
  dsimp only [arm64LeakInv]
  ipm enter as [_, pure htr]
  ipm update intro
  ipm goal pure
  exact ctTrace?_append htr (ctTrace?_pc pc)

theorem arm64_leakInv_event_proof (ev : LeakEvent) (tr : List (AsmCore.Effect RegWidth)) :
    (arm64EmitLeak .traced ev ∗ arm64LeakInv tr) ⊢
      AtomSep.bupd (arm64LeakInv (tr ++ arm64TranslateLeak ev)) := by
  dsimp only [arm64LeakInv]
  cases ev with
  | rawVarTime id =>
    simp only [arm64EmitLeak]
    ipm enter as [pure hF, _]
    exact False.elim hF
  | blockEntry _ | branch _ _ | switchArm _ _ | memRead _ _ | memWrite _ _
  | divOp _ _ _ _ | indTarget _ | rawInputs _ _ | syscallObs _ _ =>
    ipm enter as [_, pure htr]
    ipm update intro
    ipm goal pure
    exact ctTrace?_append htr
      (ctTrace?_defaultTranslateLeakEvent arm64DivWidth arm64RawInputsEffs
        arm64RawInputsEffs_ctSafe rfl)

/-- Parameterized concrete AArch64 `L0Machine` connecting `AtomSep.ExecAtEff` /
    `AtomSep.Effects.WpAtEff`, `arm64V4Arch`, `Arm64Loc`, `arm64DefaultCallConvTable`, and
    `arm64SyscallContract`. `useTpidr = true` is definitionally identical to `arm64L0Machine`;
    `useTpidr = false` omits `tpidrOwn .discarded` from `stateOwn`. -/
@[expose] def arm64L0MachineOpt (useTpidr : Bool) :
    L0Machine AtomSep.SepProp arm64V4Arch _root_.Arm64.Instr where
  State := _root_.Arm64.State
  locDecEq := arm64LocDecEq
  execAtEff := AtomSep.ExecAtEff
  execAtEff_mono := fun pc h => AtomSep.ExecAtEff.mono h pc
  execAtEff_bupd := fun _ _ => AtomSep.ExecAtEff.bupd
  stateOwn := arm64StateOwnOpt useTpidr
  locTy := Arm64Loc.ty
  readLoc := Arm64Loc.readLoc
  readLoc_ty := Arm64Loc.readLoc_ty
  writeLoc := Arm64Loc.writeLoc
  readLoc_writeLoc_eq := Arm64Loc.readLoc_writeLoc_same
  readLoc_writeLoc_ne := fun s _ _ v hne => Arm64Loc.readLoc_writeLoc_other s hne.symm v
  spLoc := Arm64Loc.sp
  lrLoc? := some Arm64Loc.x30
  readSp := fun s => s.sp
  readLoc_sp := fun _ => rfl
  readTls := fun s => s.tpidrEl0
  ctTraceOwn := AtomSep.ctTraceOwn
  ditOwn := AtomSep.ditOwn
  ditOwn_discarded_pers := fun b => AtomSep.sepPersistent_ditOwn_discarded b
  leakInv := arm64LeakInv
  divWOf := arm64DivWidth
  translateLeak := arm64TranslateLeak
  leakInv_pc := arm64_leakInv_pc_proof
  leakInv_event := arm64_leakInv_event_proof

/-- Concrete AArch64 `L0Machine` connecting `AtomSep.ExecAtEff` / `AtomSep.Effects.WpAtEff`,
    `arm64V4Arch`, `Arm64Loc`, `arm64DefaultCallConvTable`, and `arm64SyscallContract`.
    Definitionally equal to `arm64L0MachineOpt true`. -/
@[expose] def arm64L0Machine : L0Machine AtomSep.SepProp arm64V4Arch _root_.Arm64.Instr where
  State := _root_.Arm64.State
  locDecEq := arm64LocDecEq
  execAtEff := AtomSep.ExecAtEff
  execAtEff_mono := fun pc h => AtomSep.ExecAtEff.mono h pc
  execAtEff_bupd := fun _ _ => AtomSep.ExecAtEff.bupd
  stateOwn := arm64StateOwn
  locTy := Arm64Loc.ty
  readLoc := Arm64Loc.readLoc
  readLoc_ty := Arm64Loc.readLoc_ty
  writeLoc := Arm64Loc.writeLoc
  readLoc_writeLoc_eq := Arm64Loc.readLoc_writeLoc_same
  readLoc_writeLoc_ne := fun s _ _ v hne => Arm64Loc.readLoc_writeLoc_other s hne.symm v
  spLoc := Arm64Loc.sp
  lrLoc? := some Arm64Loc.x30
  readSp := fun s => s.sp
  readLoc_sp := fun _ => rfl
  readTls := fun s => s.tpidrEl0
  ctTraceOwn := AtomSep.ctTraceOwn
  ditOwn := AtomSep.ditOwn
  ditOwn_discarded_pers := fun b => AtomSep.sepPersistent_ditOwn_discarded b
  leakInv := arm64LeakInv
  divWOf := arm64DivWidth
  translateLeak := arm64TranslateLeak
  leakInv_pc := arm64_leakInv_pc_proof
  leakInv_event := arm64_leakInv_event_proof

@[simp] theorem arm64L0MachineOpt_true :
    arm64L0MachineOpt true = arm64L0Machine := rfl

@[simp] theorem arm64L0MachineOpt_wpAtEff_eq (useTpidr : Bool)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (Q : BitVec 64 → AtomSep.SepProp) :
    (arm64L0MachineOpt useTpidr).wpAtEff onExit pc Q = AtomSep.Effects.WpAtEff onExit pc Q := rfl

@[simp] theorem arm64L0MachineOpt_ditCtx_erased (useTpidr : Bool) :
    (arm64L0MachineOpt useTpidr).ditCtx .erased = AtomSep.emp := rfl

@[simp] theorem arm64L0MachineOpt_ditCtx_traced (useTpidr : Bool) :
    (arm64L0MachineOpt useTpidr).ditCtx .traced = AtomSep.ditOwn .discarded true := rfl

@[simp] theorem arm64L0MachineOpt_leakRes_erased (useTpidr : Bool)
    (tr : List (AsmCore.Effect RegWidth)) :
    (arm64L0MachineOpt useTpidr).leakRes .erased tr = AtomSep.emp := rfl

@[simp] theorem arm64L0MachineOpt_leakRes_traced (useTpidr : Bool)
    (tr : List (AsmCore.Effect RegWidth)) :
    (arm64L0MachineOpt useTpidr).leakRes .traced tr = (AtomSep.ctTraceOwn tr ∗ arm64LeakInv tr) := rfl

@[simp] theorem arm64L0Machine_wpAtEff_eq
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (Q : BitVec 64 → AtomSep.SepProp) :
    arm64L0Machine.wpAtEff onExit pc Q = AtomSep.Effects.WpAtEff onExit pc Q := rfl

@[simp] theorem arm64L0Machine_ditCtx_erased :
    arm64L0Machine.ditCtx .erased = AtomSep.emp := rfl

@[simp] theorem arm64L0Machine_ditCtx_traced :
    arm64L0Machine.ditCtx .traced = AtomSep.ditOwn .discarded true := rfl

@[simp] theorem arm64L0Machine_leakRes_erased (tr : List (AsmCore.Effect RegWidth)) :
    arm64L0Machine.leakRes .erased tr = AtomSep.emp := rfl

@[simp] theorem arm64L0Machine_leakRes_traced (tr : List (AsmCore.Effect RegWidth)) :
    arm64L0Machine.leakRes .traced tr = (AtomSep.ctTraceOwn tr ∗ arm64LeakInv tr) := rfl

/-! ## 3. Persistent Decoded-Code & Mode Contexts -/

/-- Persistent witness that aligned address `pc` holds a 32-bit instruction word decoding to `insn`
    (with canonical encoding `svc0InstrWord` for `SVC #0`). -/
@[expose] def arm64DecodedAt (pc : BitVec 64) (insn : Instr) : AtomSep.SepProp :=
  ∃ₛ word : BitVec 32,
    ⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some insn ∧
      (insn = .system false 0#16 → word = AtomSep.svc0InstrWord)⌝ ∗
    AtomSep.codeAt pc (AsmCore.leBytes32 word)

instance sepPersistent_arm64DecodedAt (pc : BitVec 64) (insn : Instr) :
    AtomSep.SepPersistent (arm64DecodedAt pc insn) := by
  unfold arm64DecodedAt
  infer_instance

/-- Persistent decoded-code ownership for every `(pc, insn)` pair in a machine basic block `mb`. -/
@[expose] def arm64BlockCode (mb : MachBlock Instr) : AtomSep.SepProp :=
  (mb.staticPcs.zip mb.insns).foldr (fun p acc => arm64DecodedAt p.1 p.2 ∗ acc) AtomSep.emp

private theorem sepPersistent_foldr_decoded (ps : List (BitVec 64 × Instr)) :
    AtomSep.SepPersistent (ps.foldr (fun p acc => arm64DecodedAt p.1 p.2 ∗ acc) AtomSep.emp) := by
  induction ps with
  | nil => exact AtomSep.sepPersistent_emp
  | cons p rest ih => exact AtomSep.sepPersistent_sepConj _ _

instance sepPersistent_arm64BlockCode (mb : MachBlock Instr) :
    AtomSep.SepPersistent (arm64BlockCode mb) :=
  sepPersistent_foldr_decoded _

/-- Persistent decoded-code ownership for all blocks in a `MachCFG Instr`. -/
@[expose] def arm64CfgCode (mcfg : MachCFG Instr) : AtomSep.SepProp :=
  mcfg.blocks.foldr (fun mb acc => arm64BlockCode mb ∗ acc) AtomSep.emp

private theorem sepPersistent_foldr_blockCode (bs : List (MachBlock Instr)) :
    AtomSep.SepPersistent (bs.foldr (fun mb acc => arm64BlockCode mb ∗ acc) AtomSep.emp) := by
  induction bs with
  | nil => exact AtomSep.sepPersistent_emp
  | cons mb rest ih => exact AtomSep.sepPersistent_sepConj _ _

instance sepPersistent_arm64CfgCode (mcfg : MachCFG Instr) :
    AtomSep.SepPersistent (arm64CfgCode mcfg) :=
  sepPersistent_foldr_blockCode _

/-- Persistent effect-channel mode context:
    - `.erased`: ignores raw/CT/syscall traces with unbounded memory credits (zero overhead).
    - `.traced`: ignores raw trace (`ctTraceOwn`, `ditOwn`, and `memCredits` are active). -/
@[expose] def arm64ModeCtx : LeakModel → AtomSep.SepProp
  | .erased =>
      AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗
        AtomSep.syscallTraceIgnored ∗ AtomSep.memCreditsUnbounded
  | .traced => AtomSep.effectsIgnored

instance sepPersistent_arm64ModeCtx (lm : LeakModel) :
    AtomSep.SepPersistent (arm64ModeCtx lm) := by
  cases lm with
  | erased =>
    unfold arm64ModeCtx
    exact AtomSep.sepPersistent_sepConj _ _
  | traced =>
    unfold arm64ModeCtx
    exact AtomSep.sepPersistent_effectsIgnored

/-- Combined persistent L1 context for checking a concrete `MachCFG Instr` under `lm`. -/
@[expose] def arm64CfgCtx (lm : LeakModel) (mcfg : MachCFG Instr) : AtomSep.SepProp :=
  arm64ModeCtx lm ∗ arm64CfgCode mcfg

instance sepPersistent_arm64CfgCtx (lm : LeakModel) (mcfg : MachCFG Instr) :
    AtomSep.SepPersistent (arm64CfgCtx lm mcfg) :=
  AtomSep.sepPersistent_sepConj _ _

private theorem foldr_blockCode_extract {bs : List (MachBlock Instr)} {mb : MachBlock Instr}
    (hmem : mb ∈ bs) :
    bs.foldr (fun b acc => arm64BlockCode b ∗ acc) AtomSep.emp ⊢ arm64BlockCode mb := by
  induction bs with
  | nil => cases hmem
  | cons b rest ih =>
    simp only [List.foldr_cons]
    cases List.mem_cons.mp hmem with
    | inl heq =>
      subst heq
      ipm enter as [hHead, _]
      ipm goal exact hHead
    | inr hrest =>
      ipm enter as [_, hTail]
      ipm goal apply by ih hrest
      ipm goal exact hTail

theorem arm64CfgCode_extract_block {mcfg : MachCFG Instr} {blkId : BlockId} {mb : MachBlock Instr}
    (h : mcfg.blocks[blkId]? = some mb) :
    arm64CfgCode mcfg ⊢ arm64BlockCode mb :=
  foldr_blockCode_extract (List.mem_of_getElem? h)

theorem arm64BlockCode_extract_pair {ps : List (BitVec 64 × Instr)} {p : BitVec 64 × Instr}
    (hmem : p ∈ ps) :
    ps.foldr (fun q acc => arm64DecodedAt q.1 q.2 ∗ acc) AtomSep.emp ⊢
      arm64DecodedAt p.1 p.2 := by
  induction ps with
  | nil => cases hmem
  | cons q rest ih =>
    simp only [List.foldr_cons]
    cases List.mem_cons.mp hmem with
    | inl heq =>
      subst heq
      ipm enter as [hHead, _]
      ipm goal exact hHead
    | inr hrest =>
      ipm enter as [_, hTail]
      ipm goal apply by ih hrest
      ipm goal exact hTail

/-! ## 4. Unified Dual-Mode Single-Step WP Bridges (`.erased` & `.traced`) -/

/-- Apply `MachineRegs` update `rb'` onto `s : State` while preserving `tpidrEl0`, yielding an
    `arm64StateOwn`-compatible successor state `s'`. -/
@[expose] def arm64ApplyRegs (rb' : AtomSep.MachineRegs) (s : _root_.Arm64.State) :
    _root_.Arm64.State :=
  rb'.applyToState s

@[simp] theorem arm64ApplyRegs_ofState (rb' : AtomSep.MachineRegs) (s : _root_.Arm64.State) :
    AtomSep.MachineRegs.ofState (arm64ApplyRegs rb' s) = rb' :=
  AtomSep.MachineRegs.ofState_applyToState rb' s

@[simp] theorem arm64ApplyRegs_tpidr (rb' : AtomSep.MachineRegs) (s : _root_.Arm64.State) :
    (arm64ApplyRegs rb' s).tpidrEl0 = s.tpidrEl0 := rfl

@[simp] theorem arm64ApplyRegs_readLoc (rb' : AtomSep.MachineRegs) (s : _root_.Arm64.State)
    (l : Arm64Loc) :
    Arm64Loc.readLoc (arm64ApplyRegs rb' s) l = Arm64Loc.readMachineRegs rb' l := by
  rw [← Arm64Loc.readMachineRegs_ofState, arm64ApplyRegs_ofState]

private theorem arm64_wpAtEffAt_of_reachesEffAt
    {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {P Q1 Q2 R : AtomSep.SepProp}
    (hStep : AtomSep.Effects.ReachesEffAt onExit pc P nextPc Q1)
    (hPost : (Q1 ∗ R) ⊢ Q2) :
    (P ∗ R) ⊢ (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q2 := by
  have h1 : AtomSep.Effects.ReachesEffAt onExit pc (P ∗ R) nextPc (Q1 ∗ R) :=
    AtomSep.Effects.ReachesEffAt.frame R hStep
  have h2 : AtomSep.Effects.ReachesEffAt onExit pc (P ∗ R) nextPc Q2 :=
    AtomSep.Effects.ReachesEffAt.conseq (AtomSep.IPM.instIpmLogicAtomSep.entails_refl _) h1 hPost
  exact AtomSep.Effects.wpAtEff_of_reachesEff h2

/-- Parameterized `.erased` + `.traced` single-step WP for any `isCtPureNoEff` instruction whose
    `evalPureInstr?` succeeds and preserves `PSTATE.DIT`. -/
theorem arm64_step_pure_wp_opt
    (useTpidr : Bool) (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {tr : List (AsmCore.Effect RegWidth)}
    (heval : AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) = some (nextPc, rb'))
    (hpure : AtomSep.Effects.isCtPureNoEff insn = true)
    (hdit_pres : ∀ st : _root_.Arm64.State, (execInstPure insn st).dit = st.dit) :
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc])) := by
  cases lm with
  | erased =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt,
      L0Machine.ditCtx, L0Machine.leakRes,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [[hEff, hCt, hSysc, hMem], _, exists word, [pure hDecP, hCode], [hRegs, hTpidr], _]
    rcases hDecP with ⟨hAlign, hDecWord, _⟩
    have hstep := AtomSep.Effects.step_pure_mem (onExit := onExit)
      hAlign hDecWord heval (AtomSep.Effects.isZeroMemNoSvc_of_isCtPureNoEff hpure) hdit_pres
    ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
      ipm enter as [[_, hRegs'], hTp]
      ipm frame!)
    ipm frame!
  | traced =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt, arm64LeakInv,
      L0Machine.ditCtx, L0Machine.leakRes, arm64L0MachineOpt,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [hEff, hDit, exists word, [pure hDecP, hCode], [hRegs, hTpidr], [hCt, pure hTr]]
    rcases hDecP with ⟨hAlign, hDecWord, _⟩
    have hstep := AtomSep.Effects.step_pure_ct (onExit := onExit) (dq := .discarded) (ct0 := tr)
      hAlign hDecWord heval hpure hdit_pres
    ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
      ipm enter as [[[_, hCt', _], hRegs'], hTp]
      ipm frame!
      ipm goal pure
      exact ctTrace?_append hTr (ctTrace?_pc pc))
    ipm frame!

/-- Unified `.erased` + `.traced` single-step WP for any `isCtPureNoEff` instruction whose
    `evalPureInstr?` succeeds and preserves `PSTATE.DIT`. -/
theorem arm64_step_pure_wp
    (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {tr : List (AsmCore.Effect RegWidth)}
    (heval : AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) = some (nextPc, rb'))
    (hpure : AtomSep.Effects.isCtPureNoEff insn = true)
    (hdit_pres : ∀ st : _root_.Arm64.State, (execInstPure insn st).dit = st.dit) :
    (arm64ModeCtx lm ∗ arm64L0Machine.ditCtx lm ∗ arm64DecodedAt pc insn ∗
      arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr) ⊢
      arm64L0Machine.wpAtEffAt onExit pc nextPc
        (arm64StateOwn (arm64ApplyRegs rb' s) ∗ arm64L0Machine.leakRes lm (tr ++ [.pc pc])) :=
  arm64_step_pure_wp_opt true lm heval hpure hdit_pres

/-- Parameterized erased-mode single-step WP for ANY `isZeroMemNoSvc` pure instruction. -/
theorem arm64_step_pure_erased_wp_opt
    (useTpidr : Bool)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {tr : List (AsmCore.Effect RegWidth)}
    (heval : AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) = some (nextPc, rb'))
    (hzero : AtomSep.Effects.isZeroMemNoSvc insn = true)
    (hdit_pres : ∀ st : _root_.Arm64.State, (execInstPure insn st).dit = st.dit) :
    (arm64ModeCtx .erased ∗ (arm64L0MachineOpt useTpidr).ditCtx .erased ∗ arm64DecodedAt pc insn ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes .erased tr) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes .erased (tr ++ [.pc pc])) := by
  simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt,
    L0Machine.ditCtx, L0Machine.leakRes,
    arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
  ipm enter as [[hEff, hCt, hSysc, hMem], _, exists word, [pure hDecP, hCode], [hRegs, hTpidr], _]
  rcases hDecP with ⟨hAlign, hDecWord, _⟩
  have hstep := AtomSep.Effects.step_pure_mem (onExit := onExit)
    hAlign hDecWord heval hzero hdit_pres
  ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
    ipm enter as [[_, hRegs'], hTp]
    ipm frame!)
  ipm frame!

/-- Erased-mode single-step WP for ANY `isZeroMemNoSvc` pure instruction (including `.varTime`
    floating-point and `.leakInputs` non-DIT SIMD islands). -/
theorem arm64_step_pure_erased_wp
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {tr : List (AsmCore.Effect RegWidth)}
    (heval : AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) = some (nextPc, rb'))
    (hzero : AtomSep.Effects.isZeroMemNoSvc insn = true)
    (hdit_pres : ∀ st : _root_.Arm64.State, (execInstPure insn st).dit = st.dit) :
    (arm64ModeCtx .erased ∗ arm64L0Machine.ditCtx .erased ∗ arm64DecodedAt pc insn ∗
      arm64StateOwn s ∗ arm64L0Machine.leakRes .erased tr) ⊢
      arm64L0Machine.wpAtEffAt onExit pc nextPc
        (arm64StateOwn (arm64ApplyRegs rb' s) ∗ arm64L0Machine.leakRes .erased (tr ++ [.pc pc])) :=
  arm64_step_pure_erased_wp_opt true heval hzero hdit_pres

/-- Parameterized `.erased` + `.traced` single-step WP for `UDIV` / `SDIV`. -/
theorem arm64_step_div_wp_opt
    (useTpidr : Bool) (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {w : RegWidth} {op : DataProc2Op} {rd rn rm : Reg}
    {s : _root_.Arm64.State} {rb' : AtomSep.MachineRegs}
    {tr : List (AsmCore.Effect RegWidth)}
    (hdiv : op = .UDIV ∨ op = .SDIV)
    (heval : AtomSep.evalPureInstr? pc (.dataProc2 w op rd rn rm) (AtomSep.MachineRegs.ofState s) =
      some (nextPc, rb')) :
    let ev := AsmCore.Effect.divOp w (op == .SDIV)
      ((AtomSep.MachineRegs.ofState s).readReg w rn)
      ((AtomSep.MachineRegs.ofState s).readReg w rm)
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
      arm64DecodedAt pc (.dataProc2 w op rd rn rm) ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, ev])) := by
  intro ev
  cases lm with
  | erased =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt,
      arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [[hEff, hCt, hSysc, hMem], _, exists word, [pure hDecP, hCode], [hRegs, hTpidr], _]
    rcases hDecP with ⟨hAlign, hDecWord, _⟩
    have hstep := AtomSep.Effects.step_pure_mem (onExit := onExit) hAlign hDecWord heval rfl
      (AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl)
    ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
      ipm enter as [[_, hRegs'], hTp]
      ipm frame!)
    ipm frame!
  | traced =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt, arm64LeakInv,
      arm64L0MachineOpt_ditCtx_traced, arm64L0MachineOpt_leakRes_traced,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [hEff, hDit, exists word, [pure hDecP, hCode], [hRegs, hTpidr], [hCt, pure hTr]]
    rcases hDecP with ⟨hAlign, hDecWord, _⟩
    have hstep := AtomSep.Effects.step_div_ct (onExit := onExit) (dq := .discarded) (ct0 := tr)
      hAlign hDecWord hdiv heval
    ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
      ipm enter as [[[_, hCt', _], hRegs'], hTp]
      ipm frame!
      ipm goal pure
      have hEv : AsmCore.ctTrace? [.pc pc, ev] = some [.pc pc, ev] := rfl
      exact ctTrace?_append hTr hEv)
    ipm frame!

/-- Parameterized `.erased` + `.traced` single-step WP for a conditional branch (`B.<cond>`,
    `CBZ`/`CBNZ`, `TBZ`/`TBNZ`), emitting `[.pc pc, .branch taken]` in `.traced` mode. -/
theorem arm64_step_condBr_wp_opt
    (useTpidr : Bool) (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {taken : Bool}
    {tr : List (AsmCore.Effect RegWidth)}
    (heval : AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) = some (nextPc, rb'))
    (htaken : AtomSep.Effects.condBrTaken? insn (AtomSep.MachineRegs.ofState s) = some taken) :
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .branch taken])) := by
  cases lm with
  | erased =>
    exact arm64_step_pure_erased_wp_opt useTpidr heval
      (AtomSep.Effects.isZeroMemNoSvc_of_condBrTaken? htaken)
      (AtomSep.Effects.execInstPure_dit_of_condBrTaken? htaken)
  | traced =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt, arm64LeakInv,
      arm64L0MachineOpt_ditCtx_traced, arm64L0MachineOpt_leakRes_traced,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [hEff, hDit, exists word, [pure hDecP, hCode], [hRegs, hTpidr], [hCt, pure hTr]]
    rcases hDecP with ⟨hAlign, hDecWord, _⟩
    have hstep := AtomSep.Effects.step_condBr_ct (onExit := onExit) (dq := .discarded) (ct0 := tr)
      hAlign hDecWord heval htaken
    have hEv : AsmCore.ctTrace? ([.pc pc, .branch taken] : List (AsmCore.Effect RegWidth)) =
        some [.pc pc, .branch taken] := rfl
    have hPost :
        (((AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ [.pc pc, .branch taken]) ∗
            AtomSep.ditOwn .discarded true) ∗ AtomSep.regsOwn rb') ∗
          arm64TpidrOwnOpt useTpidr s.tpidrEl0) ⊢
        ((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
          (AtomSep.ctTraceOwn (tr ++ [.pc pc, .branch taken]) ∗
            ⌜AsmCore.ctTrace? (tr ++ [.pc pc, .branch taken]) =
              some (tr ++ [.pc pc, .branch taken])⌝)) := by
      ipm enter as [[[_, hCt', _], hRegs'], hTp]
      ipm frame!
      ipm goal pure
      exact ctTrace?_append hTr hEv
    ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep hPost
    ipm frame!

/-- Unified `.erased` + `.traced` single-step WP for a conditional branch (`B.<cond>`, `CBZ`/`CBNZ`,
    `TBZ`/`TBNZ`), emitting `[.pc pc, .branch taken]` in `.traced` mode. -/
theorem arm64_step_condBr_wp
    (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {taken : Bool}
    {tr : List (AsmCore.Effect RegWidth)}
    (heval : AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) = some (nextPc, rb'))
    (htaken : AtomSep.Effects.condBrTaken? insn (AtomSep.MachineRegs.ofState s) = some taken) :
    (arm64ModeCtx lm ∗ arm64L0Machine.ditCtx lm ∗ arm64DecodedAt pc insn ∗
      arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr) ⊢
      arm64L0Machine.wpAtEffAt onExit pc nextPc
        (arm64StateOwn (arm64ApplyRegs rb' s) ∗
          arm64L0Machine.leakRes lm (tr ++ [.pc pc, .branch taken])) :=
  arm64_step_condBr_wp_opt true lm heval htaken

/-- Unified `.erased` + `.traced` single-step WP for `UDIV` / `SDIV`, emitting `.divOp` in
    `.traced` mode and zero leakage overhead in `.erased` mode. -/
theorem arm64_step_div_wp
    (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {w : RegWidth} {op : DataProc2Op} {rd rn rm : Reg}
    {s : _root_.Arm64.State} {rb' : AtomSep.MachineRegs}
    {tr : List (AsmCore.Effect RegWidth)}
    (hdiv : op = .UDIV ∨ op = .SDIV)
    (heval : AtomSep.evalPureInstr? pc (.dataProc2 w op rd rn rm) (AtomSep.MachineRegs.ofState s) =
      some (nextPc, rb')) :
    let ev := AsmCore.Effect.divOp w (op == .SDIV)
      ((AtomSep.MachineRegs.ofState s).readReg w rn)
      ((AtomSep.MachineRegs.ofState s).readReg w rm)
    (arm64ModeCtx lm ∗ arm64L0Machine.ditCtx lm ∗
      arm64DecodedAt pc (.dataProc2 w op rd rn rm) ∗
      arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr) ⊢
      arm64L0Machine.wpAtEffAt onExit pc nextPc
        (arm64StateOwn (arm64ApplyRegs rb' s) ∗ arm64L0Machine.leakRes lm (tr ++ [.pc pc, ev])) :=
  arm64_step_div_wp_opt true lm hdiv heval

/-- Unified `.erased` + `.traced` single-step WP for `MRS Xt, TPIDR_EL0` (`0x5e82#15`). -/
theorem arm64_step_mrs_tpidr_wp
    (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {rt : Reg} {s : _root_.Arm64.State}
    {tr : List (AsmCore.Effect RegWidth)} :
    let rb' := (AtomSep.MachineRegs.ofState s).writeReg64 rt s.tpidrEl0
    let dynEff := AsmCore.Effect.nonDit [s.tpidrEl0]
    (arm64ModeCtx lm ∗ arm64L0Machine.ditCtx lm ∗
      arm64DecodedAt pc (.sysReg true 0x5e82#15 rt) ∗
      arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr) ⊢
      arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
        (arm64StateOwn (arm64ApplyRegs rb' s) ∗ arm64L0Machine.leakRes lm (tr ++ [.pc pc, dynEff])) := by
  intro rb' dynEff
  cases lm with
  | erased =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwn,
      L0Machine.ditCtx, L0Machine.leakRes,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [[hEff, hCt, hSysc, hMem], _, exists word, [pure hDecP, hCode], [hRegs, hTpidr], _]
    rcases hDecP with ⟨hAlign, hDecWord, _⟩
    have heff : AtomSep.EffStep (fun d => d = [.pc pc, dynEff]) (fun _ => True) id
        (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.emp ∗ AtomSep.emp ∗ AtomSep.emp)
        (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.emp ∗ AtomSep.emp ∗ AtomSep.emp) :=
      AtomSep.EffStep.ofChannels
        .ignored .ignored
        (.unchanged fun d hd => by rw [hd]; rfl)
        .any
        (.zero fun d hd => by rw [hd]; rfl)
    have hstep : AtomSep.Effects.ReachesEffAt onExit pc _ (pc + 4#64) _ :=
      AtomSep.ReachesEff.step_mrs_tpidr_eff (onExit := onExit)
        (rb := AtomSep.MachineRegs.ofState s) (dqTp := .discarded) (tp := s.tpidrEl0)
        hAlign hDecWord heff (fun _ _ => rfl)
    ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (useTpidr := true) (R := AtomSep.emp) hstep (by
      ipm enter as [[_, [hRegs', hTp']], _]
      ipm frame!)
    ipm frame!
  | traced =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwn, arm64LeakInv,
      L0Machine.ditCtx, L0Machine.leakRes, arm64L0Machine,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [hEff, hDit, exists word, [pure hDecP, hCode], [hRegs, hTpidr], [hCt, pure hTr]]
    rcases hDecP with ⟨hAlign, hDecWord, _⟩
    have hstep := AtomSep.Effects.step_mrs_tpidr_ct (onExit := onExit)
      (rb := AtomSep.MachineRegs.ofState s) (dqTp := .discarded) (dqDit := .discarded)
      (tp := s.tpidrEl0) (ct0 := tr) hAlign hDecWord
    ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (useTpidr := true) (R := AtomSep.emp) hstep (by
      ipm enter as [[[_, hCt', _], [hRegs', hTp']], _]
      ipm frame!
      ipm goal pure
      have hEv : AsmCore.ctTrace? [.pc pc, dynEff] = some [.pc pc, dynEff] := rfl
      exact ctTrace?_append hTr hEv)
    ipm frame!

/-- Parameterized `.erased` + `.traced` single-step WP for any `FEAT_DIT`-covered scalar, pair, or
    SIMD memory load (`LDR*`, `LDP`). -/
theorem arm64_step_mem_read_wp_opt
    (useTpidr : Bool) (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {dq : AtomSep.Dfrac} {width : Nat}
    {bs : List (BitVec 8)} {tr effs : List (AsmCore.Effect RegWidth)}
    (hsp : AtomSep.checkMemSPAligned insn (AtomSep.MachineRegs.ofState s) = true)
    (had : AtomSep.evalMemReadAddr? pc insn (AtomSep.MachineRegs.ofState s) = some (ea, width))
    (hlen : bs.length = width)
    (hfin : AtomSep.evalMemReadFinish? pc insn (AtomSep.MachineRegs.ofState s) bs = some (nextPc, rb'))
    (heff : AtomSep.Effects.evalMemReadEff? pc insn (AtomSep.MachineRegs.ofState s) = some effs)
    (hditCov : _root_.Arm64.isDitCovered insn = true)
    (hEffCt : AsmCore.ctTrace? effs = some effs) :
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits width) ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗ AtomSep.ptsTo ea dq bs) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ (.pc pc :: effs)) ∗
          AtomSep.ptsTo ea dq bs) := by
  cases lm with
  | erased =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt,
      arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [[hEff, hCt, hSysc, hMem], _, exists word, [pure hDecP, hCode], _, [hRegs, hTpidr], _, hPts]
    rcases hDecP with ⟨hAlign, hDecWord, _⟩
    have hstep := AtomSep.Effects.step_mem_read_mem_spend (onExit := onExit) (dq := dq)
      hAlign hDecWord hsp had hlen hfin heff
    ipm have hMC consuming hMem by AtomSep.memCreditsUnbounded_mint width
    ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
      ipm enter as [[_, [hRegs', hPts']], hTp]
      ipm frame!)
    ipm frame!
  | traced =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt, arm64LeakInv,
      arm64L0MachineOpt_ditCtx_traced, arm64L0MachineOpt_leakRes_traced,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [hEff, hDit, exists word, [pure hDecP, hCode], hCred, [hRegs, hTpidr], [hCt, pure hTr], hPts]
    rcases hDecP with ⟨hAlign, hDecWord, _⟩
    have hstep := AtomSep.Effects.step_mem_read_ct_spend (onExit := onExit) (dq := dq) (dqDit := .discarded) (ct0 := tr)
      hAlign hDecWord hsp had hlen hfin heff hditCov
    ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
      ipm enter as [[[_, hCt', _, _], [hRegs', hPts']], hTp]
      ipm frame!
      ipm goal pure
      have hCons : AsmCore.ctTrace? (.pc pc :: effs) = some (.pc pc :: effs) := by
        rw [AtomSep.Effects.ctTrace?_cons, hEffCt]; rfl
      exact ctTrace?_append hTr hCons)
    ipm frame!

/-- Unified `.erased` + `.traced` single-step WP for any `FEAT_DIT`-covered scalar, pair, or SIMD
    memory load (`LDR*`, `LDP`). -/
theorem arm64_step_mem_read_wp
    (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {dq : AtomSep.Dfrac} {width : Nat}
    {bs : List (BitVec 8)} {tr effs : List (AsmCore.Effect RegWidth)}
    (hsp : AtomSep.checkMemSPAligned insn (AtomSep.MachineRegs.ofState s) = true)
    (had : AtomSep.evalMemReadAddr? pc insn (AtomSep.MachineRegs.ofState s) = some (ea, width))
    (hlen : bs.length = width)
    (hfin : AtomSep.evalMemReadFinish? pc insn (AtomSep.MachineRegs.ofState s) bs = some (nextPc, rb'))
    (heff : AtomSep.Effects.evalMemReadEff? pc insn (AtomSep.MachineRegs.ofState s) = some effs)
    (hditCov : _root_.Arm64.isDitCovered insn = true)
    (hEffCt : AsmCore.ctTrace? effs = some effs) :
    (arm64ModeCtx lm ∗ arm64L0Machine.ditCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits width) ∗
      arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr ∗ AtomSep.ptsTo ea dq bs) ⊢
      arm64L0Machine.wpAtEffAt onExit pc nextPc
        (arm64StateOwn (arm64ApplyRegs rb' s) ∗
          arm64L0Machine.leakRes lm (tr ++ (.pc pc :: effs)) ∗
          AtomSep.ptsTo ea dq bs) :=
  arm64_step_mem_read_wp_opt true lm hsp had hlen hfin heff hditCov hEffCt

/-- Parameterized `.erased` + `.traced` single-step WP for any scalar, pair, or SIMD memory store
    (`STR*`, `STP`) over `wpWritable`. -/
theorem arm64_step_mem_write_wp_opt
    (useTpidr : Bool) (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {newBs : List (BitVec 8)}
    {tr effs : List (AsmCore.Effect RegWidth)}
    (hsp : AtomSep.checkMemSPAligned insn (AtomSep.MachineRegs.ofState s) = true)
    (heval : AtomSep.evalMemWrite? pc insn (AtomSep.MachineRegs.ofState s) =
      some (ea, newBs, nextPc, rb'))
    (heff : AtomSep.Effects.evalMemWriteEff? insn (AtomSep.MachineRegs.ofState s) = some effs)
    (hEffCt : AsmCore.ctTrace? effs = some effs) :
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits newBs.length) ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
      wpWritable arm64V4Arch.logic ea newBs.length) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ (.pc pc :: effs)) ∗
          AtomSep.ptsTo ea .full newBs) := by
  cases lm with
  | erased =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt, wpWritable,
      arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [[hEff, hCt, hSysc, hMem], _, exists word, [pure hDecP, hCode], _, [hRegs, hTpidr], _, (hUninit | exists oldBs, [pure hOldLen, hPts])]
    · rcases hDecP with ⟨hAlign, hDecWord, _⟩
      ipm have hMC consuming hMem by AtomSep.memCreditsUnbounded_mint newBs.length
      have hstep := AtomSep.Effects.step_mem_write_uninit_mem_spend (onExit := onExit)
        hAlign hDecWord hsp heval heff
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
        ipm enter as [[_, [hRegs', hPts']], hTp]
        ipm frame!)
      ipm frame!
    · rcases hDecP with ⟨hAlign, hDecWord, _⟩
      ipm have hMC consuming hMem by AtomSep.memCreditsUnbounded_mint newBs.length
      have hstep := AtomSep.Effects.step_mem_write_mem_spend (onExit := onExit)
        hAlign hDecWord hsp heval hOldLen heff
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
        ipm enter as [[_, [hRegs', hPts']], hTp]
        ipm frame!)
      ipm frame!
  | traced =>
    simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt, arm64LeakInv, wpWritable,
      arm64L0MachineOpt_ditCtx_traced, arm64L0MachineOpt_leakRes_traced,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [hEff, hDit, exists word, [pure hDecP, hCode], hCred, [hRegs, hTpidr], [hCt, pure hTr], (hUninit | exists oldBs, [pure hOldLen, hPts])]
    · rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have hstep := AtomSep.Effects.step_mem_write_uninit_ct_spend (onExit := onExit) (dqDit := .discarded) (ct0 := tr)
        hAlign hDecWord hsp heval heff
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
        ipm enter as [[[_, hCt', _, _], [hRegs', hPts']], hTp]
        ipm frame!
        ipm goal pure
        have hCons : AsmCore.ctTrace? (.pc pc :: effs) = some (.pc pc :: effs) := by
          rw [AtomSep.Effects.ctTrace?_cons, hEffCt]; rfl
        exact ctTrace?_append hTr hCons)
      ipm frame!
    · rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have hstep := AtomSep.Effects.step_mem_write_ct_spend (onExit := onExit) (dqDit := .discarded) (ct0 := tr)
        hAlign hDecWord hsp heval hOldLen heff
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
        ipm enter as [[[_, hCt', _, _], [hRegs', hPts']], hTp]
        ipm frame!
        ipm goal pure
        have hCons : AsmCore.ctTrace? (.pc pc :: effs) = some (.pc pc :: effs) := by
          rw [AtomSep.Effects.ctTrace?_cons, hEffCt]; rfl
        exact ctTrace?_append hTr hCons)
      ipm frame!

/-- Unified `.erased` + `.traced` single-step WP for any scalar, pair, or SIMD memory store
    (`STR*`, `STP`) over `wpWritable` (handling both `ptsToUninit` and initialized `ptsTo .full`). -/
theorem arm64_step_mem_write_wp
    (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {newBs : List (BitVec 8)}
    {tr effs : List (AsmCore.Effect RegWidth)}
    (hsp : AtomSep.checkMemSPAligned insn (AtomSep.MachineRegs.ofState s) = true)
    (heval : AtomSep.evalMemWrite? pc insn (AtomSep.MachineRegs.ofState s) =
      some (ea, newBs, nextPc, rb'))
    (heff : AtomSep.Effects.evalMemWriteEff? insn (AtomSep.MachineRegs.ofState s) = some effs)
    (hEffCt : AsmCore.ctTrace? effs = some effs) :
    (arm64ModeCtx lm ∗ arm64L0Machine.ditCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits newBs.length) ∗
      arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr ∗
      wpWritable arm64V4Arch.logic ea newBs.length) ⊢
      arm64L0Machine.wpAtEffAt onExit pc nextPc
        (arm64StateOwn (arm64ApplyRegs rb' s) ∗
          arm64L0Machine.leakRes lm (tr ++ (.pc pc :: effs)) ∗
          AtomSep.ptsTo ea .full newBs) :=
  arm64_step_mem_write_wp_opt true lm hsp heval heff hEffCt

/-- Unified `.erased` + `.traced` single-step WP for exiting whitelisted Linux syscalls (`SYS_exit`,
    `SYS_exit_group`) via `arm64V4Arch.wpSyscall`, threading `arm64L0Machine.leakRes lm tr` and
    valid for any `onExit` and any postcondition. -/
theorem arm64_step_svc_exiting_wp
    (lm : LeakModel) {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {nr : BitVec 64} {sc : SyscallId} {args : List Val}
    {s : _root_.Arm64.State} {tr : List (AsmCore.Effect RegWidth)}
    {k : Val → AtomSep.SepProp} {Q : BitVec 64 → AtomSep.SepProp}
    (hWl : arm64SyscallContract.whitelist nr = some sc)
    (hExit : sc.isExiting = true)
    (hTls : s.tpidrEl0 = cfg.tlsBase)
    (hMatch : arm64SyscallRegsMatch nr args (AtomSep.MachineRegs.ofState s)) :
    (arm64DecodedAt pc (.system false 0#16) ∗
      arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr ∗
      arm64V4Arch.wpSyscall lm cfg onExit nr args k) ⊢
      arm64L0Machine.wpAtEff onExit pc Q := by
  have hLeakEq : arm64L0Machine.leakRes lm tr = arm64SyscallLeakRes lm tr := by
    cases lm <;> rfl
  dsimp only [arm64DecodedAt, arm64StateOwn]
  rw [hTls, hLeakEq]
  ipm enter as [exists word, [pure hDecP, hCode], [hRegs, hTpidr], hLeak, hSys]
  rcases hDecP with ⟨hAlign, _, hSvcWord⟩
  have hWordEq : word = AtomSep.svc0InstrWord := hSvcWord rfl
  subst hWordEq
  have hExec := arm64V4Arch_wpSyscall_elim_execAtEff (lm := lm) (cfg := cfg)
    (onExit := onExit) (k := k) (dq := .discarded) (tr := tr) hWl hExit hAlign hMatch
  ipm goal apply by arm64L0Machine.wpAtEff_of_exec
  ipm goal apply by hExec
  dsimp only [arm64SyscallSite]
  ipm frame!

/-- Unified `.erased` + `.traced` single-step WP for any whitelisted Linux syscall under an
    arbitrary process-exit predicate `onExit`, preserving `tpidrOwn`, threading
    `arm64L0Machine.leakRes lm tr` to `arm64L0Machine.leakRes lm tr'`, and binding the
    64-bit `x0` return value. -/
theorem arm64_step_svc_any_wp
    (lm : LeakModel) {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {nr : BitVec 64} {args : List Val}
    {s : _root_.Arm64.State} {tr : List (AsmCore.Effect RegWidth)}
    {k : Val → AtomSep.SepProp}
    (hTls : s.tpidrEl0 = cfg.tlsBase)
    (hMatch : arm64SyscallRegsMatch nr args (AtomSep.MachineRegs.ofState s)) :
    (arm64DecodedAt pc (.system false 0#16) ∗
      arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr ∗
      arm64V4Arch.wpSyscall lm cfg onExit nr args k) ⊢
      arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          arm64StateOwn (arm64ApplyRegs { AtomSep.MachineRegs.ofState s with x0 := r } s) ∗
          arm64L0Machine.leakRes lm tr' ∗
          k (.int .w64 r)) := by
  cases hWl : arm64SyscallContract.whitelist nr with
  | none =>
    have hDis := arm64V4Arch_wpSyscall_disallowed lm cfg onExit nr args k hWl
    ipm enter as [_, _, _, hSys]
    ipm have pure hFalse consuming hSys by hDis
    exact False.elim hFalse
  | some sc =>
    cases hExit : sc.isExiting with
    | true =>
      ipm enter as [hDec, hSt, hLeak, hSys]
      ipm goal apply by arm64_step_svc_exiting_wp lm (tr := tr) (k := k) hWl hExit hTls hMatch
      ipm frame!
    | false =>
      have hLeakEq : ∀ t : List (AsmCore.Effect RegWidth),
          arm64L0Machine.leakRes lm t = arm64SyscallLeakRes lm t := fun t => by
        cases lm <;> rfl
      dsimp only [arm64DecodedAt, arm64StateOwn]
      rw [hTls, hLeakEq tr]
      ipm enter as [exists word, [pure hDecP, hCode], [hRegs, hTpidr], hLeak, hSys]
      rcases hDecP with ⟨hAlign, _, hSvcWord⟩
      have hWordEq : word = AtomSep.svc0InstrWord := hSvcWord rfl
      subst hWordEq
      have hWp := arm64V4Arch_wpSyscall_elim_wpAtEff (lm := lm) (cfg := cfg)
        (onExit := onExit) (k := k) (dq := .discarded) (tr := tr) hWl hExit hAlign hMatch
      have hM :
          AtomSep.Effects.WpAtEff onExit pc (fun pc' =>
            ⌜pc' = pc + 4#64⌝ ∗ arm64DitInv lm ∗ AtomSep.tpidrOwn .discarded cfg.tlsBase ∗
            ∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
              arm64SyscallLeakRes lm tr' ∗
              AtomSep.regsOwn { AtomSep.MachineRegs.ofState s with x0 := r } ∗
              k (.int .w64 r)) ⊢
          arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
            (∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
              arm64StateOwn (arm64ApplyRegs { AtomSep.MachineRegs.ofState s with x0 := r } s) ∗
              arm64L0Machine.leakRes lm tr' ∗ k (.int .w64 r)) := by
        dsimp only [L0Machine.wpAtEffAt, arm64StateOwn]
        change _ ⊢ AtomSep.Effects.WpAtEff onExit pc _
        exact AtomSep.Effects.wpAtEff_mono (onExit := onExit) (pc := pc) (fun pc' => by
          ipm enter as [pure hpc, _, hTp', exists r, exists tr', [hL', hRegs', hK]]
          ipm goal split
          · ipm goal pure; exact hpc
          · ipm goal exists r
            ipm goal exists tr'
            simp only [arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr, hTls, hLeakEq tr']
            ipm frame!)
      ipm goal apply by hM
      ipm goal apply by hWp
      dsimp only [arm64SyscallSite]
      ipm frame!

/-- Unified `.erased` + `.traced` single-step WP for any whitelisted Linux syscall under
    arbitrary `onExit`, preserving `tpidrOwn`, threading `arm64L0Machine.leakRes lm tr` to
    `arm64L0Machine.leakRes lm tr'`, and binding the 64-bit `x0` return value. -/
theorem arm64_step_svc_noExit_wp
    (lm : LeakModel) {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {nr : BitVec 64} {args : List Val}
    {s : _root_.Arm64.State} {tr : List (AsmCore.Effect RegWidth)}
    {k : Val → AtomSep.SepProp}
    (hTls : s.tpidrEl0 = cfg.tlsBase)
    (hMatch : arm64SyscallRegsMatch nr args (AtomSep.MachineRegs.ofState s)) :
    (arm64DecodedAt pc (.system false 0#16) ∗
      arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr ∗
      arm64V4Arch.wpSyscall lm cfg onExit nr args k) ⊢
      arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          arm64StateOwn (arm64ApplyRegs { AtomSep.MachineRegs.ofState s with x0 := r } s) ∗
          arm64L0Machine.leakRes lm tr' ∗
          k (.int .w64 r)) :=
  arm64_step_svc_any_wp lm hTls hMatch

/-- Unified `.erased` + `.traced` single-step WP for exiting whitelisted Linux syscalls (`SYS_exit`,
    `SYS_exit_group`) via `arm64V4ArchNoTpidr.wpSyscall` over `arm64StateOwnOpt false s`
    (zero `tpidrOwn` obligations). -/
theorem arm64_step_svc_exiting_noTpidr_wp
    (lm : LeakModel) {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {nr : BitVec 64} {sc : SyscallId} {args : List Val}
    {s : _root_.Arm64.State} {tr : List (AsmCore.Effect RegWidth)}
    {k : Val → AtomSep.SepProp} {Q : BitVec 64 → AtomSep.SepProp}
    (hWl : arm64SyscallContract.whitelist nr = some sc)
    (hExit : sc.isExiting = true)
    (hMatch : arm64SyscallRegsMatch nr args (AtomSep.MachineRegs.ofState s)) :
    (arm64DecodedAt pc (.system false 0#16) ∗
      arm64StateOwnOpt false s ∗ (arm64L0MachineOpt false).leakRes lm tr ∗
      arm64V4ArchNoTpidr.wpSyscall lm cfg onExit nr args k) ⊢
      (arm64L0MachineOpt false).wpAtEff onExit pc Q := by
  have hLeakEq : (arm64L0MachineOpt false).leakRes lm tr = arm64SyscallLeakRes lm tr := by
    cases lm <;> rfl
  dsimp only [arm64DecodedAt, arm64StateOwnOpt, arm64TpidrOwnOpt]
  simp only [Bool.false_eq_true, ↓reduceIte, AtomSep.sepConj_emp]
  rw [hLeakEq]
  ipm enter as [exists word, [pure hDecP, hCode], hRegs, hLeak, hSys]
  rcases hDecP with ⟨hAlign, _, hSvcWord⟩
  have hWordEq : word = AtomSep.svc0InstrWord := hSvcWord trivial
  subst hWordEq
  have hExec := arm64V4ArchNoTpidr_wpSyscall_elim_execAtEff (lm := lm) (cfg := cfg)
    (onExit := onExit) (k := k) (tr := tr) hWl hExit hAlign hMatch
  ipm goal apply by (arm64L0MachineOpt false).wpAtEff_of_exec
  ipm goal apply by hExec
  dsimp only [arm64SyscallSiteNoTpidr]
  ipm frame!

/-- Unified `.erased` + `.traced` single-step WP for any whitelisted Linux syscall via
    `arm64V4ArchNoTpidr.wpSyscall` over `arm64StateOwnOpt false s` (zero `tpidrOwn` obligations),
    threading `(arm64L0MachineOpt false).leakRes lm tr` to `leakRes lm tr'` and binding the 64-bit
    `x0` return value. -/
theorem arm64_step_svc_any_noTpidr_wp
    (lm : LeakModel) {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {nr : BitVec 64} {args : List Val}
    {s : _root_.Arm64.State} {tr : List (AsmCore.Effect RegWidth)}
    {k : Val → AtomSep.SepProp}
    (hMatch : arm64SyscallRegsMatch nr args (AtomSep.MachineRegs.ofState s)) :
    (arm64DecodedAt pc (.system false 0#16) ∗
      arm64StateOwnOpt false s ∗ (arm64L0MachineOpt false).leakRes lm tr ∗
      arm64V4ArchNoTpidr.wpSyscall lm cfg onExit nr args k) ⊢
      (arm64L0MachineOpt false).wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          arm64StateOwnOpt false (arm64ApplyRegs { AtomSep.MachineRegs.ofState s with x0 := r } s) ∗
          (arm64L0MachineOpt false).leakRes lm tr' ∗
          k (.int .w64 r)) := by
  cases hWl : arm64SyscallContract.whitelist nr with
  | none =>
    have hDis := arm64V4ArchNoTpidr_wpSyscall_disallowed lm cfg onExit nr args k hWl
    ipm enter as [_, _, _, hSys]
    ipm have pure hFalse consuming hSys by hDis
    exact False.elim hFalse
  | some sc =>
    cases hExit : sc.isExiting with
    | true =>
      ipm enter as [hDec, hSt, hLeak, hSys]
      ipm goal apply by arm64_step_svc_exiting_noTpidr_wp lm (cfg := cfg) (tr := tr) (k := k) hWl hExit hMatch
      ipm frame!
    | false =>
      have hLeakEq : ∀ t : List (AsmCore.Effect RegWidth),
          (arm64L0MachineOpt false).leakRes lm t = arm64SyscallLeakRes lm t := fun t => by
        cases lm <;> rfl
      dsimp only [arm64DecodedAt, arm64StateOwnOpt, arm64TpidrOwnOpt]
      simp only [Bool.false_eq_true, ↓reduceIte, AtomSep.sepConj_emp]
      rw [hLeakEq tr]
      ipm enter as [exists word, [pure hDecP, hCode], hRegs, hLeak, hSys]
      rcases hDecP with ⟨hAlign, _, hSvcWord⟩
      have hWordEq : word = AtomSep.svc0InstrWord := hSvcWord trivial
      subst hWordEq
      have hWp := arm64V4ArchNoTpidr_wpSyscall_elim_wpAtEff (lm := lm) (cfg := cfg)
        (onExit := onExit) (k := k) (tr := tr) hWl hExit hAlign hMatch
      have hM :
          AtomSep.Effects.WpAtEff onExit pc (fun pc' =>
            ⌜pc' = pc + 4#64⌝ ∗ arm64DitInv lm ∗
            ∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
              arm64SyscallLeakRes lm tr' ∗
              AtomSep.regsOwn { AtomSep.MachineRegs.ofState s with x0 := r } ∗
              k (.int .w64 r)) ⊢
          (arm64L0MachineOpt false).wpAtEffAt onExit pc (pc + 4#64)
            (∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
              AtomSep.regsOwn (AtomSep.MachineRegs.ofState
                (arm64ApplyRegs { AtomSep.MachineRegs.ofState s with x0 := r } s)) ∗
              (arm64L0MachineOpt false).leakRes lm tr' ∗ k (.int .w64 r)) := by
        dsimp only [L0Machine.wpAtEffAt]
        change _ ⊢ AtomSep.Effects.WpAtEff onExit pc _
        exact AtomSep.Effects.wpAtEff_mono (onExit := onExit) (pc := pc) (fun pc' => by
          ipm enter as [pure hpc, _, exists r, exists tr', [hL', hRegs', hK]]
          ipm goal split
          · ipm goal pure; exact hpc
          · ipm goal exists r
            ipm goal exists tr'
            simp only [arm64ApplyRegs_ofState, hLeakEq tr']
            ipm frame!)
      ipm goal apply by hM
      ipm goal apply by hWp
      dsimp only [arm64SyscallSiteNoTpidr]
      ipm frame!

/-! ## 5. `arm64IslandMachineBridge` & Concrete Zero-Assumption Island Soundness -/

theorem arm64Island_classify_outTys (insn : Instr) (r : RawId)
    (inLocs outLocs : List Arm64Loc) (eff : RawEffect) (timing : RawTiming) (retTys : List Ty)
    (hCls : arm64IslandSpec.classify insn = some (r, inLocs, outLocs))
    (hTbl : arm64IslandSpec.table r = some (eff, timing, retTys)) :
    outLocs.map Arm64Loc.ty = retTys := by
  rw [arm64IslandSpec_classify] at hCls
  rw [arm64IslandSpec_table] at hTbl
  exact arm64RawClassify_outTys insn r inLocs outLocs eff timing retTys hCls hTbl

theorem arm64Island_rawRel_tys (cfg : Arm64CallCfg) (r : RawId) (ins outs : List Val)
    (eff : RawEffect) (timing : RawTiming) (retTys : List Ty)
    (hTbl : arm64IslandSpec.table r = some (eff, timing, retTys))
    (hRel : arm64IslandSpec.rawRel cfg r ins outs) :
    outs.map Val.ty = retTys := by
  rw [arm64IslandSpec_table] at hTbl
  rw [arm64IslandSpec_rawRel] at hRel
  exact arm64RawRel_tys cfg r ins outs eff timing retTys hTbl hRel

theorem arm64Island_eligible_preserves_sp (s : _root_.Arm64.State)
    (outLocs : List Arm64Loc) (outs : List Val)
    (hElig : arm64IslandSpec.eligibleLocs outLocs = true) :
    (arm64L0Machine.writeLocs s (outLocs.zip outs)).sp = s.sp := by
  simp only [arm64IslandSpec_eligibleLocs, Arm64Loc.eligibleIslandLocs, List.all_eq_true] at hElig
  induction outLocs generalizing s outs with
  | nil => rfl
  | cons l rest ih =>
    cases outs with
    | nil => rfl
    | cons v vs =>
      simp only [List.zip_cons_cons, L0Machine.writeLocs]
      have hl : Arm64Loc.isEligibleIslandLoc l = true := hElig l (List.mem_cons_self ..)
      have hsp : (Arm64Loc.writeLoc s l v).sp = s.sp := by
        cases l <;> simp [Arm64Loc.isEligibleIslandLoc, Arm64Loc.writeLoc,
          _root_.Arm64.CpuState.writeVReg128] at hl ⊢
      have hih := ih (Arm64Loc.writeLoc s l v) vs (fun x hx => hElig x (List.mem_cons_of_mem l hx))
      rw [← hsp]
      exact hih

theorem arm64Island_eligible_preserves_tls (s : _root_.Arm64.State)
    (outLocs : List Arm64Loc) (outs : List Val) :
    (arm64L0Machine.writeLocs s (outLocs.zip outs)).tpidrEl0 = s.tpidrEl0 :=
  Arm64Loc.writeLocs_preserves_tpidrEl0 s (outLocs.zip outs)

/-- Parameterized `IslandMachineBridge` for `arm64L0MachineOpt useTpidr` and `arm64IslandSpec`. -/
@[expose] def arm64IslandMachineBridgeOpt (useTpidr : Bool)
    (step_wp :
      ∀ (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg)
        (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
        (pc nextPc : BitVec 64) (insn : Instr) (r : RawId) (inLocs outLocs : List Arm64Loc)
        (eff : RawEffect) (timing : RawTiming) (retTys : List Ty)
        (s : _root_.Arm64.State) (tr : List (AsmCore.Effect RegWidth)),
        arm64IslandSpec.classify insn = some (r, inLocs, outLocs) →
        arm64IslandSpec.table r = some (eff, timing, retTys) →
        (lm = .traced → timing ≠ .varTime) →
        (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
          (arm64L0MachineOpt useTpidr).stateOwn s ∗ ctTraceMode (arm64L0MachineOpt useTpidr) lm tr) ⊢
        (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
          (∃ₛ s' : _root_.Arm64.State, ∃ₛ effs : List (AsmCore.Effect RegWidth),
            ⌜arm64IslandSpec.step cfg insn s s' effs ∧
              (timing = .ditSafe → effs = [.pc pc]) ∧
              (timing = .leakInputs →
                effs = .pc pc :: (arm64L0MachineOpt useTpidr).translateLeak
                  (.rawInputs r (inLocs.map ((arm64L0MachineOpt useTpidr).readLoc s))))⌝ ∗
            (arm64L0MachineOpt useTpidr).stateOwn s' ∗
              ctTraceMode (arm64L0MachineOpt useTpidr) lm (tr ++ effs))) :
    IslandMachineBridge (arm64L0MachineOpt useTpidr) arm64IslandSpec where
  rawTable_eq := by rw [arm64V4Arch_rawTable, arm64IslandSpec_table]
  rawRel_eq := by rw [arm64V4Arch_rawRel, arm64IslandSpec_rawRel]
  readLoc_eq := arm64IslandSpec_readLoc
  writeLocs_eq := by
    rw [arm64IslandSpec_writeLocs]
    funext s
    funext updates
    induction updates generalizing s with
    | nil => rfl
    | cons p rest ih => exact ih _
  classify_outTys := arm64Island_classify_outTys
  rawRel_tys := arm64Island_rawRel_tys
  eligible_preserves_sp := arm64Island_eligible_preserves_sp
  eligible_preserves_tls := fun s outLocs outs _ => arm64Island_eligible_preserves_tls s outLocs outs
  stepCond := fun _ _ _ _ _ _ _ => True
  step_wp := fun lm ctx cfg onExit pc nextPc insn r inLocs outLocs eff timing retTys s tr
      hCls hTbl hNotVar _ =>
    step_wp lm ctx cfg onExit pc nextPc insn r inLocs outLocs eff timing retTys s tr
      hCls hTbl hNotVar

/-- Instantiate `ProofLib.V4.L1.IslandMachineBridge` for `arm64L0Machine` and `arm64IslandSpec`,
    discharging all 8 structural, typing, and SP/TLS-preservation obligations once and for all. -/
@[expose] def arm64IslandMachineBridge := arm64IslandMachineBridgeOpt true

private theorem arm64_step_pure_ctTrace_wp
    (useTpidr : Bool) (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {tr : List (AsmCore.Effect RegWidth)}
    (heval : AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) = some (nextPc, rb'))
    (hpure : AtomSep.Effects.isCtPureNoEff insn = true)
    (hdit_pres : ∀ st : _root_.Arm64.State, (execInstPure insn st).dit = st.dit) :
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
      arm64StateOwnOpt useTpidr s ∗ ctTraceMode (arm64L0MachineOpt useTpidr) lm tr) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          ctTraceMode (arm64L0MachineOpt useTpidr) lm (tr ++ [.pc pc])) := by
  cases lm with
  | erased =>
    exact arm64_step_pure_wp_opt useTpidr .erased (onExit := onExit) (tr := tr) heval hpure hdit_pres
  | traced =>
    change (AtomSep.effectsIgnored ∗ AtomSep.ditOwn .discarded true ∗ arm64DecodedAt pc insn ∗
      arm64StateOwnOpt useTpidr s ∗ AtomSep.ctTraceOwn tr) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗ AtomSep.ctTraceOwn (tr ++ [.pc pc]))
    simp only [arm64DecodedAt, arm64StateOwnOpt,
      arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    ipm enter as [hEff, hDit, exists word, [pure hDecP, hCode], [hRegs, hTpidr], hCt]
    rcases hDecP with ⟨hAlign, hDecWord, _⟩
    have hstep := AtomSep.Effects.step_pure_ct (onExit := onExit) (dq := .discarded) (ct0 := tr)
      hAlign hDecWord heval hpure hdit_pres
    ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep (by
      ipm enter as [[[_, hCt', _], hRegs'], hTp]
      ipm frame!)
    ipm frame!

private theorem arm64DitSafe_evalPure_props {pc : BitVec 64} {insn : Instr}
    {r : RawId} {inLocs outLocs : List Arm64Loc} (rb : AtomSep.MachineRegs)
    (hCls : arm64RawClassify insn = some (r, inLocs, outLocs))
    (hDit : rawTiming? arm64RawTable r = some .ditSafe)
    (hFpsr : arm64RawPreservesFpsr r = true) :
    (∃ rb', AtomSep.evalPureInstr? pc insn rb = some (pc + 4#64, rb')) ∧
    (∀ st : _root_.Arm64.State, (execInstPure insn st).dit = st.dit) ∧
    (∀ st : _root_.Arm64.State, (execInstPure insn st).fpsr = st.fpsr) ∧
    AtomSep.Effects.isCtPureNoEff insn = true := by
  rcases arm64RawClassify_cases hCls with hLeg | ⟨_, hSimd⟩
  · cases insn with
    | aes op rd rn =>
        cases op <;> simp only [arm64RawClassifyLegacy, Option.some.injEq, Prod.mk.injEq] at hLeg <;>
          exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalAesPure?]⟩,
            fun _ => rfl, fun _ => rfl, rfl⟩
    | simdPmull q is64 rm rn rd =>
        simp only [arm64RawClassifyLegacy] at hLeg
        split at hLeg
        · rename_i hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
          rcases hq with ⟨rfl, rfl⟩
          exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdPmullPure?]⟩,
            fun _ => rfl, fun _ => rfl, rfl⟩
        · cases hLeg
    | cryptoSha3Reg opcode rm rn rd =>
        simp only [arm64RawClassifyLegacy] at hLeg
        split at hLeg
        · rename_i hop
          have hop' : opcode = 4#3 := by simpa using hop
          subst hop'
          exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalCryptoSha3RegPure?,
              evalCryptoSha3Reg, AtomSep.liftSimdResult?]; rfl⟩,
            fun _ => by dsimp only [execInstPure, evalCryptoSha3Reg, applySimdResult]; rfl,
            fun _ => by dsimp only [execInstPure, evalCryptoSha3Reg, applySimdResult]; rfl, rfl⟩
        · cases hLeg
    | simdTwoRegMisc q u size opcode rn rd =>
        simp only [arm64RawClassifyLegacy] at hLeg
        split at hLeg
        · rename_i hc
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
          rcases hc with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
          exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdTwoRegMiscPure?,
              evalSimdTwoRegMiscExt, evalSimdTwoRegMiscExtSatFlags, AtomSep.liftSimdSatResult?]; rfl⟩,
            fun _ => by dsimp only [execInstPure, evalSimdTwoRegMiscExt,
              evalSimdTwoRegMiscExtSatFlags, applySimdSatResult]; rfl,
            fun _ => by dsimp only [execInstPure, evalSimdTwoRegMiscExt,
              evalSimdTwoRegMiscExtSatFlags, applySimdSatResult]; rfl, rfl⟩
        · cases hLeg
    | fpDataProc2 ftype rm opcode rn rd =>
        simp only [arm64RawClassifyLegacy] at hLeg
        split at hLeg
        · simp only [Option.some.injEq, Prod.mk.injEq] at hLeg
          rcases hLeg with ⟨rfl, _, _⟩
          simp [rawTiming?_fdivF64] at hDit
        · cases hLeg
    | fpDataProc1 ftype opcode rn rd =>
        simp only [arm64RawClassifyLegacy] at hLeg
        split at hLeg
        · simp only [Option.some.injEq, Prod.mk.injEq] at hLeg
          rcases hLeg with ⟨rfl, _, _⟩
          simp [rawTiming?_fsqrtF64] at hDit
        · cases hLeg
    | dataProc3 w op rd rn rm ra =>
        cases w <;> cases op <;> cases rd <;> cases rn <;> cases rm <;>
          simp only [arm64RawClassifyLegacy] at hLeg <;> try cases hLeg
        all_goals
          split at hLeg
          · split at hLeg
            · split at hLeg
              · exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalDataProc3Pure]⟩,
                  fun _ => rfl, fun _ => rfl, rfl⟩
              · cases hLeg
            · cases hLeg
          · cases hLeg
    | simdThreeSame q u size rm opcode rn rd =>
        simp only [arm64RawClassifyLegacy] at hLeg
        split at hLeg
        · simp only [Option.some.injEq, Prod.mk.injEq] at hLeg
          rcases hLeg with ⟨rfl, _, _⟩
          simp [rawTiming?_simdSqadd16B] at hDit
        · cases hLeg
    | _ => cases hLeg
  · have hGe := arm64RawSimdClassify_disjoint_legacy hSimd
    rcases arm64RawSimd_table_ok insn r inLocs outLocs hSimd with ⟨eff, timing, retTys, hTblSimd, _⟩
    have hTblFull : arm64RawTable r = some (eff, timing, retTys) := by
      rw [arm64RawTable_of_ge_0x100 hGe]; exact hTblSimd
    have hTimEq : timing = .ditSafe := by
      simp [rawTiming?, hTblFull] at hDit
      exact hDit
    subst hTimEq
    rcases arm64RawSimd_evalPure_props (pc := pc) rb hSimd hTblSimd with
      ⟨hEval, hDitPres, _, hCt, _⟩
    have hFpsrSimd : arm64RawSimdPreservesFpsr r = true := by
      simpa [arm64RawPreservesFpsr, Nat.not_lt.mpr hGe] using hFpsr
    exact ⟨hEval, hDitPres, fun st => arm64RawSimd_ditSafe_preserves_fpsr st hSimd hTblSimd hFpsrSimd, hCt rfl⟩

/-- Parameterized zero-assumption concrete `IslandMachineBridge` for all `.ditSafe` classified
    AArch64 islands over `arm64L0MachineOpt useTpidr`. -/
@[expose] def arm64IslandMachineBridgeDitSafeOpt (useTpidr : Bool) :
    IslandMachineBridge (arm64L0MachineOpt useTpidr) arm64IslandSpec where
  rawTable_eq := by rw [arm64V4Arch_rawTable, arm64IslandSpec_table]
  rawRel_eq := by rw [arm64V4Arch_rawRel, arm64IslandSpec_rawRel]
  readLoc_eq := arm64IslandSpec_readLoc
  writeLocs_eq := by
    rw [arm64IslandSpec_writeLocs]
    funext s
    funext updates
    induction updates generalizing s with
    | nil => rfl
    | cons p rest ih => exact ih _
  classify_outTys := arm64Island_classify_outTys
  rawRel_tys := arm64Island_rawRel_tys
  eligible_preserves_sp := arm64Island_eligible_preserves_sp
  eligible_preserves_tls := fun s outLocs outs _ => arm64Island_eligible_preserves_tls s outLocs outs
  stepCond := fun lm ctx cfg pc nextPc insn s =>
    (ctx ⊢ (arm64ModeCtx lm ∗ arm64DecodedAt pc insn)) ∧
    nextPc = pc + 4#64 ∧
    cfg.ditEnabled = true ∧
    s.status = .Running ∧
    s.pc = pc ∧
    s.dit = true ∧
    ∃ r inLocs outLocs,
      arm64IslandSpec.classify insn = some (r, inLocs, outLocs) ∧
      rawTiming? arm64RawTable r = some .ditSafe ∧
      arm64RawPreservesFpsr r = true
  step_wp := by
    intro lm ctx cfg onExit pc nextPc insn r inLocs outLocs eff timing retTys
      (s : _root_.Arm64.State) (tr : List (AsmCore.Effect RegWidth))
      hCls hTbl _hNotVar hCond
    rcases hCond with ⟨hCtx, rfl, hCfgDit, hRun, hPc, hDit, r0, in0, out0, hCls0, hDitTiming0, hFpsr0⟩
    rw [hCls] at hCls0
    have hReq : r = r0 := (Prod.mk.inj (Option.some.inj hCls0)).1
    subst hReq
    have hClsRaw : arm64RawClassify insn = some (r, inLocs, outLocs) := by
      rw [arm64IslandSpec_classify] at hCls
      exact hCls
    have hTblRaw : arm64RawTable r = some (eff, timing, retTys) := by
      rw [arm64IslandSpec_table] at hTbl
      exact hTbl
    have hTiming : timing = .ditSafe := by
      have h : rawTiming? arm64RawTable r = some timing := by
        simp [rawTiming?, hTblRaw]
      rw [h] at hDitTiming0
      exact Option.some.inj hDitTiming0
    rcases arm64DitSafe_evalPure_props (pc := pc) (AtomSep.MachineRegs.ofState s) hClsRaw hDitTiming0 hFpsr0 with
      ⟨⟨rb', heval⟩, hDitPres, hFpsrPres, hPure⟩
    let s' : _root_.Arm64.State := { execInstPure insn s with pc := s.pc, fpsr := s.fpsr }
    let effs : List (AsmCore.Effect RegWidth) := .pc s.pc :: instEffects s (execInstPure insn s) insn
    have hRawStep : arm64RawStep cfg insn s s' effs :=
      arm64RawStep_mk cfg insn s hRun hDit hCfgDit
    have hEffsEq : effs = [.pc pc] := by
      rw [arm64RawStep_ditSafe_effs hClsRaw hDitTiming0 hRawStep, hPc]
    have hStepSpec : arm64IslandSpec.step cfg insn s s' [.pc pc] := by
      rw [arm64IslandSpec_step, ← hEffsEq]
      exact hRawStep
    have hExecEq := AtomSep.evalPureInstr?_sound (s := s) hPc heval
    have hFpsr : (execInstPure insn s).fpsr = s.fpsr := hFpsrPres s
    have hRegsEq : AtomSep.MachineRegs.ofState s' = rb' := by
      have hOfSetFpsr : AtomSep.MachineRegs.ofState s' =
          AtomSep.MachineRegs.ofState (execInstPure insn s) := by
        simp only [s', AtomSep.MachineRegs.ofState, hFpsr]
      rw [hOfSetFpsr, hExecEq]
      exact AtomSep.MachineRegs.ofState_applyToState rb' s
    have hTpidrEq : s'.tpidrEl0 = s.tpidrEl0 := by
      dsimp only [s']
      rw [hExecEq]
      rfl
    have hStateOwn : arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) = arm64StateOwnOpt useTpidr s' := by
      dsimp only [arm64StateOwnOpt]
      rw [arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr, hRegsEq, hTpidrEq]
    have hPureStep := arm64_step_pure_ctTrace_wp useTpidr lm (onExit := onExit) (tr := tr) heval hPure hDitPres
    refine AtomSep.Entails.trans ?_
      (L0Machine.wpAtEffAt_conseq (arm64L0MachineOpt useTpidr) (AtomSep.Entails.refl _) hPureStep ?_)
    · change (AtomSep.pers ctx ∗ (arm64L0MachineOpt useTpidr).ditCtx lm) ∗
          (arm64StateOwnOpt useTpidr s ∗ ctTraceMode (arm64L0MachineOpt useTpidr) lm tr) ⊢
        arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
          arm64StateOwnOpt useTpidr s ∗ ctTraceMode (arm64L0MachineOpt useTpidr) lm tr
      ipm enter as [[hPersCtx, hDitCtx], [hSt, hCt]]
      ipm have [hMode, hDec] consuming hPersCtx by
        AtomSep.Entails.trans (AtomSep.pers_elim ctx) hCtx
      ipm frame!
    · change (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          ctTraceMode (arm64L0MachineOpt useTpidr) lm (tr ++ [.pc pc])) ⊢
        (∃ₛ s'' : _root_.Arm64.State, ∃ₛ effs' : List (AsmCore.Effect RegWidth),
          ⌜arm64IslandSpec.step cfg insn s s'' effs' ∧
            (timing = .ditSafe → effs' = [.pc pc]) ∧
            (timing = .leakInputs →
              effs' = .pc pc :: (arm64L0MachineOpt useTpidr).translateLeak
                (.rawInputs r (inLocs.map ((arm64L0MachineOpt useTpidr).readLoc s))))⌝ ∗
          arm64StateOwnOpt useTpidr s'' ∗ ctTraceMode (arm64L0MachineOpt useTpidr) lm (tr ++ effs'))
      rw [hStateOwn]
      refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ s')
      refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ [.pc pc])
      exact AtomSep.pure_sepConj_intro_left
        ⟨hStepSpec, fun _ => rfl, fun h => by rw [hTiming] at h; cases h⟩
        (AtomSep.Entails.refl _)

/-- Zero-assumption concrete `IslandMachineBridge` for all `.ditSafe` classified AArch64 islands,
    discharging `step_wp` directly on `AtomSep.Effects.WpAtEff` via `IslandMachineBridge.stepCond`,
    `arm64_step_pure_wp`, `arm64RawStep_mk`, `arm64RawStep_ditSafe_effs`, and
    `arm64RawStep_ditSafe_preserves_fpsr`. -/
@[expose] def arm64IslandMachineBridgeDitSafe :
    IslandMachineBridge arm64L0Machine arm64IslandSpec :=
  arm64IslandMachineBridgeDitSafeOpt true

/-! ## 6. Shared Block-Stepping State & Rule Judgment (`Arm64StepState`, `Arm64InsnSimOk`) -/

/-- Symbolic architectural tracking state threaded across an AArch64 basic block by `Arm64Rules`. -/
structure Arm64StepState where
  locMap : LocMap Arm64Loc
  spOffset : Int
  savedMap : PreservedMap Arm64Loc
  retState : SavedLocState
  spills : List SpillSlotDesc := []
  deriving Repr, Inhabited

/-- Parameterized single-instruction simulation judgment over `arm64L0MachineOpt useTpidr`. -/
@[expose] def Arm64InsnSimOkOpt (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc nextPc : BitVec 64) (insn : Instr)
    (st st' : Arm64StepState) (ops : List Op) : Prop :=
  ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp),
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        k env')

/-- Unified single-instruction simulation judgment shared by all `Arm64Rules*` semantic
    sub-modules, compatible with `ProofLib.V4.L1.BlockSimOk` verbatim.
    Definitionally equal to `Arm64InsnSimOkOpt true`. -/
@[expose] def Arm64InsnSimOk (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc nextPc : BitVec 64) (insn : Instr) (st st' : Arm64StepState) (ops : List Op) : Prop :=
  ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp),
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
    arm64L0Machine.wpAtEffAt onExit pc nextPc
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st'.spOffset }
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        k env')

/-- Parameterized soundness predicate on `Arm64EnvCtx` over `arm64L0MachineOpt useTpidr`. -/
@[expose] def Arm64EnvCtxSoundOpt (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cfg : Arm64CallCfg) (ccTable : CallConvTable Arm64Loc) (envCtx : Arm64EnvCtx) : Prop :=
  (∀ (sym : SymId) (ccId : CallConvId) (cc : CallConv Arm64Loc)
      (spec : V4CallSpec AtomSep.SepProp)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (fs : FrameState Arm64Loc) (argVals : List Val)
      (tr0 : List (AsmCore.Effect RegWidth)) (s0 : _root_.Arm64.State),
    ccTable.lookup ccId = some cc →
    envCtx.calls sym ccId spec →
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      L1EntryRel (arm64L0MachineOpt useTpidr) lm cfg cc fs argVals tr0 s0 ∗
      spec.pre argVals) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEff onExit (envCtx.symAddr sym)
        (L1RetRel (arm64L0MachineOpt useTpidr) lm cfg cc fs (spec.post argVals))) ∧
  (∀ (targetPc : BitVec 64) (ccId : CallConvId) (cc : CallConv Arm64Loc)
      (spec : V4CallSpec AtomSep.SepProp)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (fs : FrameState Arm64Loc) (argVals : List Val)
      (tr0 : List (AsmCore.Effect RegWidth)) (s0 : _root_.Arm64.State),
    ccTable.lookup ccId = some cc →
    envCtx.callsInd targetPc ccId spec →
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      L1EntryRel (arm64L0MachineOpt useTpidr) lm cfg cc fs argVals tr0 s0 ∗
      spec.pre argVals) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEff onExit targetPc
        (L1RetRel (arm64L0MachineOpt useTpidr) lm cfg cc fs (spec.post argVals)))

/-- Soundness predicate on `Arm64EnvCtx` for inter-procedural calls (`BL`/`BLR`/tail-call):
    every call specification registered in `envCtx` satisfies the concrete machine `WpAtEff`
    contract from `L1EntryRel` to `L1RetRel`. Definitionally equal to `Arm64EnvCtxSoundOpt true`. -/
@[expose] def Arm64EnvCtxSound (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg)
    (ccTable : CallConvTable Arm64Loc) (envCtx : Arm64EnvCtx) : Prop :=
  (∀ (sym : SymId) (ccId : CallConvId) (cc : CallConv Arm64Loc)
      (spec : V4CallSpec AtomSep.SepProp)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (fs : FrameState Arm64Loc) (argVals : List Val)
      (tr0 : List (AsmCore.Effect RegWidth)) (s0 : _root_.Arm64.State),
    ccTable.lookup ccId = some cc →
    envCtx.calls sym ccId spec →
    (l1Ctx arm64L0Machine lm ctx ∗
      L1EntryRel arm64L0Machine lm cfg cc fs argVals tr0 s0 ∗
      spec.pre argVals) ⊢
      arm64L0Machine.wpAtEff onExit (envCtx.symAddr sym)
        (L1RetRel arm64L0Machine lm cfg cc fs (spec.post argVals))) ∧
  (∀ (targetPc : BitVec 64) (ccId : CallConvId) (cc : CallConv Arm64Loc)
      (spec : V4CallSpec AtomSep.SepProp)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (fs : FrameState Arm64Loc) (argVals : List Val)
      (tr0 : List (AsmCore.Effect RegWidth)) (s0 : _root_.Arm64.State),
    ccTable.lookup ccId = some cc →
    envCtx.callsInd targetPc ccId spec →
    (l1Ctx arm64L0Machine lm ctx ∗
      L1EntryRel arm64L0Machine lm cfg cc fs argVals tr0 s0 ∗
      spec.pre argVals) ⊢
      arm64L0Machine.wpAtEff onExit targetPc
        (L1RetRel arm64L0Machine lm cfg cc fs (spec.post argVals)))

/-! ## 7. Shared Width/Register Helpers, Condition-Code Evaluator, & `STXR` Hook -/

/-- Convert an AArch64 `RegWidth` to a V4 scalar width `W`. -/
@[expose] def arm64RegWidthToW : RegWidth → W
  | .W32 => .w32
  | .W64 => .w64

/-- Convert an AArch64 `MemWidth` to a V4 memory width `MemW`. -/
@[expose] def arm64MemWidthToMemW : MemWidth → MemW
  | .B8 => .w8
  | .H16 => .w16
  | .W32 => .w32
  | .X64 => .w64

/-- Map a non-zero GPR `Reg.gpr idx` (`idx < 31`) to `some (.x ⟨idx.toNat, _⟩)`; returns `none`
    for `XZR` (`31` or `.xzr`) and `SP`. -/
@[expose] def arm64GprLoc? : Reg → Option Arm64Loc
  | .gpr idx => if h : idx.toNat < 31 then some (.x ⟨idx.toNat, h⟩) else none
  | .sp | .xzr => none

/-- Map a GPR or `SP` to `some Arm64Loc`; returns `none` for `XZR`. -/
@[expose] def arm64RegOrSpLoc? : Reg → Option Arm64Loc
  | .gpr idx => if h : idx.toNat < 31 then some (.x ⟨idx.toNat, h⟩) else none
  | .sp => some .sp
  | .xzr => none

/-- Canonical L1 pure op sequence evaluating `ConditionHolds cond s.pstate` from exploded
    `(flagN, flagZ, flagC, flagV)` in `locMap`, returning `(ops, condVar)` where `condVar` is
    indexed in the post-`ops` environment (shifted by `ops.length`). Shared by `Arm64RulesFlags`
    (`CSEL`/`CCMP`) and `Arm64RulesCtrl` (`B.cond`). -/
@[expose] def arm64CondOps (cond : AsmCore.CondCode) (locMap : LocMap Arm64Loc) :
    Option (List Op × VarId) :=
  letI : DecidableEq Arm64Loc := arm64LocDecEq
  match cond with
  | .EQ => do
      let z ← LocMap.lookup locMap .flagZ
      some ([], z)
  | .NE => do
      let z ← LocMap.lookup locMap .flagZ
      some ([.pure .boolNot [z]], 0)
  | .CS => do
      let c ← LocMap.lookup locMap .flagC
      some ([], c)
  | .CC => do
      let c ← LocMap.lookup locMap .flagC
      some ([.pure .boolNot [c]], 0)
  | .MI => do
      let n ← LocMap.lookup locMap .flagN
      some ([], n)
  | .PL => do
      let n ← LocMap.lookup locMap .flagN
      some ([.pure .boolNot [n]], 0)
  | .VS => do
      let v ← LocMap.lookup locMap .flagV
      some ([], v)
  | .VC => do
      let v ← LocMap.lookup locMap .flagV
      some ([.pure .boolNot [v]], 0)
  | .HI => do
      let c ← LocMap.lookup locMap .flagC
      let z ← LocMap.lookup locMap .flagZ
      some ([.pure .boolNot [z], .pure .boolAnd [c + 1, 0]], 0)
  | .LS => do
      let c ← LocMap.lookup locMap .flagC
      let z ← LocMap.lookup locMap .flagZ
      some ([.pure .boolNot [z], .pure .boolAnd [c + 1, 0], .pure .boolNot [0]], 0)
  | .GE => do
      let n ← LocMap.lookup locMap .flagN
      let v ← LocMap.lookup locMap .flagV
      some ([.pure .boolXor [n, v], .pure .boolNot [0]], 0)
  | .LT => do
      let n ← LocMap.lookup locMap .flagN
      let v ← LocMap.lookup locMap .flagV
      some ([.pure .boolXor [n, v]], 0)
  | .GT => do
      let n ← LocMap.lookup locMap .flagN
      let z ← LocMap.lookup locMap .flagZ
      let v ← LocMap.lookup locMap .flagV
      some ([.pure .boolNot [z], .pure .boolXor [n + 1, v + 1], .pure .boolNot [0],
        .pure .boolAnd [2, 0]], 0)
  | .LE => do
      let n ← LocMap.lookup locMap .flagN
      let z ← LocMap.lookup locMap .flagZ
      let v ← LocMap.lookup locMap .flagV
      some ([.pure .boolNot [z], .pure .boolXor [n + 1, v + 1], .pure .boolNot [0],
        .pure .boolAnd [2, 0], .pure .boolNot [0]], 0)
  | .AL | .NV =>
      some ([.pure (.constBool true) []], 0)

private theorem arm64CondOps_wp_finish {pushed env : List Val} {ops : List Op} {condVar : VarId}
    {b : Bool} {k : List Val → AtomSep.SepProp}
    (hlen : pushed.length = ops.length)
    (hget : envGet (pushed ++ env) condVar = .bool b) :
    k (pushed ++ env) ⊢
      ∃ₛ pushed' : List Val,
        ⌜pushed'.length = ops.length ∧ envGet (pushed' ++ env) condVar = .bool b⌝ ∗
        k (pushed' ++ env) := by
  ipm enter as hK
  ipm goal exists pushed
  ipm goal split
  · ipm goal pure; exact ⟨hlen, hget⟩
  · ipm goal exact hK

private theorem arm64_envGet_cons_zero (v : Val) (env : List Val) :
    envGet (v :: env) 0 = v := rfl

private theorem arm64_envGet_cons_succ (v : Val) (env : List Val) (i : Nat) :
    envGet (v :: env) (i + 1) = envGet env i := rfl

/-- Soundness of `arm64CondOps`: executing the returned pure ops under `wpOps` shifts `env` by
    `ops.length` and produces `Val.bool (ConditionHolds cond s.pstate)` at `condVar`. -/
theorem arm64CondOps_wp
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (cond : AsmCore.CondCode) (locMap : LocMap Arm64Loc) (ops : List Op) (condVar : VarId)
    (env : List Val) (s : _root_.Arm64.State) (k : List Val → AtomSep.SepProp)
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s)
    (hOps : arm64CondOps cond locMap = some (ops, condVar)) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit ops env k ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = ops.length ∧
          envGet (pushed ++ env) condVar = .bool (AsmCore.ConditionHolds cond s.pstate)⌝ ∗
        k (pushed ++ env) := by
  letI : DecidableEq Arm64Loc := arm64LocDecEq
  have hL : ∀ l v, @LocMap.lookup Arm64Loc arm64LocDecEq locMap l = some v →
      Arm64Loc.readLoc s l = envGet env v := hMatch
  cases cond with
  | EQ =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨z, hz, rfl, rfl⟩
    exact arm64CondOps_wp_finish (pushed := []) rfl
      (by simpa [Arm64Loc.readLoc, AsmCore.ConditionHolds] using (hL .flagZ z hz).symm)
  | NE =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨z, hz, rfl, rfl⟩
    have hzv : envGet env z = .bool s.pstate.z := by simpa [Arm64Loc.readLoc] using (hL .flagZ z hz).symm
    simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map, hzv, argAt, Val.asBool]
    exact arm64CondOps_wp_finish (pushed := [.bool (!s.pstate.z)]) rfl rfl
  | CS =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨c, hc, rfl, rfl⟩
    exact arm64CondOps_wp_finish (pushed := []) rfl
      (by simpa [Arm64Loc.readLoc, AsmCore.ConditionHolds] using (hL .flagC c hc).symm)
  | CC =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨c, hc, rfl, rfl⟩
    have hcv : envGet env c = .bool s.pstate.c := by simpa [Arm64Loc.readLoc] using (hL .flagC c hc).symm
    simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map, hcv, argAt, Val.asBool]
    exact arm64CondOps_wp_finish (pushed := [.bool (!s.pstate.c)]) rfl rfl
  | MI =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨n, hn, rfl, rfl⟩
    exact arm64CondOps_wp_finish (pushed := []) rfl
      (by simpa [Arm64Loc.readLoc, AsmCore.ConditionHolds] using (hL .flagN n hn).symm)
  | PL =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨n, hn, rfl, rfl⟩
    have hnv : envGet env n = .bool s.pstate.n := by simpa [Arm64Loc.readLoc] using (hL .flagN n hn).symm
    simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map, hnv, argAt, Val.asBool]
    exact arm64CondOps_wp_finish (pushed := [.bool (!s.pstate.n)]) rfl rfl
  | VS =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨v, hv, rfl, rfl⟩
    exact arm64CondOps_wp_finish (pushed := []) rfl
      (by simpa [Arm64Loc.readLoc, AsmCore.ConditionHolds] using (hL .flagV v hv).symm)
  | VC =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨v, hv, rfl, rfl⟩
    have hvv : envGet env v = .bool s.pstate.v := by simpa [Arm64Loc.readLoc] using (hL .flagV v hv).symm
    simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map, hvv, argAt, Val.asBool]
    exact arm64CondOps_wp_finish (pushed := [.bool (!s.pstate.v)]) rfl rfl
  | HI =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨c, hc, z, hz, rfl, rfl⟩
    have hcv : envGet env c = .bool s.pstate.c := by simpa [Arm64Loc.readLoc] using (hL .flagC c hc).symm
    have hzv : envGet env z = .bool s.pstate.z := by simpa [Arm64Loc.readLoc] using (hL .flagZ z hz).symm
    simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map,
      arm64_envGet_cons_zero, arm64_envGet_cons_succ, hcv, hzv, argAt, Val.asBool]
    exact arm64CondOps_wp_finish
      (pushed := [.bool (s.pstate.c && !s.pstate.z), .bool (!s.pstate.z)]) rfl rfl
  | LS =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨c, hc, z, hz, rfl, rfl⟩
    have hcv : envGet env c = .bool s.pstate.c := by simpa [Arm64Loc.readLoc] using (hL .flagC c hc).symm
    have hzv : envGet env z = .bool s.pstate.z := by simpa [Arm64Loc.readLoc] using (hL .flagZ z hz).symm
    simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map,
      arm64_envGet_cons_zero, arm64_envGet_cons_succ, hcv, hzv, argAt, Val.asBool]
    exact arm64CondOps_wp_finish
      (pushed := [.bool (!(s.pstate.c && !s.pstate.z)), .bool (s.pstate.c && !s.pstate.z),
        .bool (!s.pstate.z)]) rfl rfl
  | GE =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨n, hn, v, hv, rfl, rfl⟩
    have hnv : envGet env n = .bool s.pstate.n := by simpa [Arm64Loc.readLoc] using (hL .flagN n hn).symm
    have hvv : envGet env v = .bool s.pstate.v := by simpa [Arm64Loc.readLoc] using (hL .flagV v hv).symm
    simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map,
      arm64_envGet_cons_zero, hnv, hvv, argAt, Val.asBool]
    exact arm64CondOps_wp_finish
      (pushed := [.bool (!(s.pstate.n != s.pstate.v)), .bool (s.pstate.n != s.pstate.v)]) rfl
      (by simp only [List.cons_append, arm64_envGet_cons_zero, AsmCore.ConditionHolds]
          cases s.pstate.n <;> cases s.pstate.v <;> rfl)
  | LT =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨n, hn, v, hv, rfl, rfl⟩
    have hnv : envGet env n = .bool s.pstate.n := by simpa [Arm64Loc.readLoc] using (hL .flagN n hn).symm
    have hvv : envGet env v = .bool s.pstate.v := by simpa [Arm64Loc.readLoc] using (hL .flagV v hv).symm
    simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map, hnv, hvv, argAt, Val.asBool]
    exact arm64CondOps_wp_finish (pushed := [.bool (s.pstate.n != s.pstate.v)]) rfl
      (by simp only [List.cons_append, arm64_envGet_cons_zero, AsmCore.ConditionHolds])
  | GT =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨n, hn, z, hz, v, hv, rfl, rfl⟩
    have hnv : envGet env n = .bool s.pstate.n := by simpa [Arm64Loc.readLoc] using (hL .flagN n hn).symm
    have hzv : envGet env z = .bool s.pstate.z := by simpa [Arm64Loc.readLoc] using (hL .flagZ z hz).symm
    have hvv : envGet env v = .bool s.pstate.v := by simpa [Arm64Loc.readLoc] using (hL .flagV v hv).symm
    simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map,
      arm64_envGet_cons_zero, arm64_envGet_cons_succ, hnv, hzv, hvv, argAt, Val.asBool]
    exact arm64CondOps_wp_finish
      (pushed := [.bool (!s.pstate.z && !(s.pstate.n != s.pstate.v)),
        .bool (!(s.pstate.n != s.pstate.v)), .bool (s.pstate.n != s.pstate.v),
        .bool (!s.pstate.z)]) rfl
      (by simp only [List.cons_append, arm64_envGet_cons_zero, AsmCore.ConditionHolds]
          cases s.pstate.z <;> cases s.pstate.n <;> cases s.pstate.v <;> rfl)
  | LE =>
    simp only [arm64CondOps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hOps
    rcases hOps with ⟨n, hn, z, hz, v, hv, rfl, rfl⟩
    have hnv : envGet env n = .bool s.pstate.n := by simpa [Arm64Loc.readLoc] using (hL .flagN n hn).symm
    have hzv : envGet env z = .bool s.pstate.z := by simpa [Arm64Loc.readLoc] using (hL .flagZ z hz).symm
    have hvv : envGet env v = .bool s.pstate.v := by simpa [Arm64Loc.readLoc] using (hL .flagV v hv).symm
    simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map,
      arm64_envGet_cons_zero, arm64_envGet_cons_succ, hnv, hzv, hvv, argAt, Val.asBool]
    exact arm64CondOps_wp_finish
      (pushed := [.bool (!(!s.pstate.z && !(s.pstate.n != s.pstate.v))),
        .bool (!s.pstate.z && !(s.pstate.n != s.pstate.v)),
        .bool (!(s.pstate.n != s.pstate.v)), .bool (s.pstate.n != s.pstate.v),
        .bool (!s.pstate.z)]) rfl
      (by simp only [List.cons_append, arm64_envGet_cons_zero, AsmCore.ConditionHolds]
          cases s.pstate.z <;> cases s.pstate.n <;> cases s.pstate.v <;> rfl)
  | AL | NV =>
    simp only [arm64CondOps, Option.some.injEq, Prod.mk.injEq] at hOps
    rcases hOps with ⟨rfl, rfl⟩
    simp only [wpOps, wpOp, evalCorePureOp]
    exact arm64CondOps_wp_finish (pushed := [.bool true]) rfl rfl

/-- Effect-aware single-step hook interface for `STXR*` / `STLXR*` → `Op.storeExcl` under
    `AtomSep.Effects.WpAtEff`, ready to instantiate once `ReachesEff.step_stxr_eff` lands in
    `ProofLib.Logic.Core`. -/
structure Arm64StxrEffHook (lm : LeakModel) where
  step_stxr_wp :
    ∀ {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
      {pc ea : BitVec 64} {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
      {s : _root_.Arm64.State} {newBs : List (BitVec 8)}
      {tr : List (AsmCore.Effect RegWidth)},
      AtomSep.checkAtomicAligned (.stxr sz rel rs rn rt) (AtomSep.MachineRegs.ofState s) = true →
      ea = (AtomSep.MachineRegs.ofState s).readReg64 rn →
      newBs = Val.encodeLE (arm64MemWidthToMemW sz) (.int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 rt)) →
      (arm64ModeCtx lm ∗ arm64L0Machine.ditCtx lm ∗
        arm64DecodedAt pc (.stxr sz rel rs rn rt) ∗
        (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits sz.bytes) ∗
        arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr ∗
        wpWritable arm64V4Arch.logic ea sz.bytes) ⊢
      arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ ok : Bool, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          let statusVal : BitVec 64 := if ok then 0#64 else 1#64
          arm64StateOwn (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs statusVal) s) ∗
          arm64L0Machine.leakRes lm tr' ∗
          (if ok then AtomSep.ptsTo ea .full newBs else wpWritable arm64V4Arch.logic ea sz.bytes))

/-! ## 8. Kernel-Reducible Equality Helpers for V4 IR (`decide +kernel`) -/

@[expose] def arm64WEq : W → W → Bool
  | .w8, .w8 => true | .w16, .w16 => true | .w32, .w32 => true | .w64, .w64 => true | _, _ => false

@[expose] def arm64MemWEq : MemW → MemW → Bool
  | .w8, .w8 => true | .w16, .w16 => true | .w32, .w32 => true
  | .w64, .w64 => true | .w128, .w128 => true | _, _ => false

@[expose] def arm64TyEq : Ty → Ty → Bool
  | .int a, .int b => arm64WEq a b
  | .v128, .v128 => true
  | .bool, .bool => true
  | _, _ => false

@[expose] def arm64BinOpEq : BinOp → BinOp → Bool
  | .add, .add => true | .sub, .sub => true | .mul, .mul => true
  | .mulhU, .mulhU => true | .mulhS, .mulhS => true | .udiv, .udiv => true
  | .sdiv, .sdiv => true | .urem, .urem => true | .srem, .srem => true
  | .and, .and => true | .or, .or => true | .xor, .xor => true
  | .shl, .shl => true | .lshr, .lshr => true | .ashr, .ashr => true
  | .rol, .rol => true | .ror, .ror => true | _, _ => false

@[expose] def arm64UnOpEq : UnOp → UnOp → Bool
  | .neg, .neg => true | .not, .not => true | .clz, .clz => true
  | .ctz, .ctz => true | .popcnt, .popcnt => true | .bswap, .bswap => true
  | .rbit, .rbit => true | _, _ => false

@[expose] def arm64CmpPredEq : CmpPred → CmpPred → Bool
  | .eq, .eq => true | .ne, .ne => true | .ult, .ult => true
  | .ule, .ule => true | .ugt, .ugt => true | .uge, .uge => true
  | .slt, .slt => true | .sle, .sle => true | .sgt, .sgt => true
  | .sge, .sge => true | _, _ => false

@[expose] def arm64OvfPredEq : OvfPred → OvfPred → Bool
  | .addU, .addU => true | .addS, .addS => true | .subU, .subU => true
  | .subS, .subS => true | .mulU, .mulU => true | .mulS, .mulS => true
  | .negS, .negS => true | _, _ => false

@[expose] def arm64AtomOrdEq : AtomOrd → AtomOrd → Bool
  | .relaxed, .relaxed => true | .acquire, .acquire => true | .release, .release => true
  | .acqRel, .acqRel => true | .seqCst, .seqCst => true | _, _ => false

@[expose] def arm64RmwOpEq : RmwOp → RmwOp → Bool
  | .xchg, .xchg => true | .add, .add => true | .sub, .sub => true
  | .and, .and => true | .or, .or => true | .xor, .xor => true
  | .umax, .umax => true | .umin, .umin => true | .smax, .smax => true
  | .smin, .smin => true | _, _ => false

@[expose] def arm64NatListEq : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => (x == y) && arm64NatListEq xs ys
  | _, _ => false

@[expose] def arm64CorePureOpEq (a b : CorePureOp) : Bool :=
  match a with
  | .const w1 v1 => match b with
      | .const w2 v2 => match w1, w2 with
          | .w8, .w8 => v1 == v2 | .w16, .w16 => v1 == v2
          | .w32, .w32 => v1 == v2 | .w64, .w64 => v1 == v2 | _, _ => false
      | _ => false
  | .const128 v1 => match b with | .const128 v2 => v1 == v2 | _ => false
  | .constBool b1 => match b with | .constBool b2 => b1 == b2 | _ => false
  | .symAddr s1 a1 => match b with | .symAddr s2 a2 => (s1 == s2) && (a1 == a2) | _ => false
  | .allocaAddr s1 o1 => match b with | .allocaAddr s2 o2 => (s1 == s2) && (o1 == o2) | _ => false
  | .tlsBase => match b with | .tlsBase => true | _ => false
  | .bin o1 w1 => match b with | .bin o2 w2 => arm64BinOpEq o1 o2 && arm64WEq w1 w2 | _ => false
  | .un o1 w1 => match b with | .un o2 w2 => arm64UnOpEq o1 o2 && arm64WEq w1 w2 | _ => false
  | .adc w1 => match b with | .adc w2 => arm64WEq w1 w2 | _ => false
  | .adcCarry w1 => match b with | .adcCarry w2 => arm64WEq w1 w2 | _ => false
  | .adcOvf w1 => match b with | .adcOvf w2 => arm64WEq w1 w2 | _ => false
  | .sbb w1 => match b with | .sbb w2 => arm64WEq w1 w2 | _ => false
  | .sbbBorrow w1 => match b with | .sbbBorrow w2 => arm64WEq w1 w2 | _ => false
  | .sbbOvf w1 => match b with | .sbbOvf w2 => arm64WEq w1 w2 | _ => false
  | .cmp p1 w1 => match b with | .cmp p2 w2 => arm64CmpPredEq p1 p2 && arm64WEq w1 w2 | _ => false
  | .ovf p1 w1 => match b with | .ovf p2 w2 => arm64OvfPredEq p1 p2 && arm64WEq w1 w2 | _ => false
  | .zext s1 d1 => match b with | .zext s2 d2 => arm64WEq s1 s2 && arm64WEq d1 d2 | _ => false
  | .sext s1 d1 => match b with | .sext s2 d2 => arm64WEq s1 s2 && arm64WEq d1 d2 | _ => false
  | .trunc s1 d1 => match b with | .trunc s2 d2 => arm64WEq s1 s2 && arm64WEq d1 d2 | _ => false
  | .insertBits w1 l1 n1 => match b with
      | .insertBits w2 l2 n2 => arm64WEq w1 w2 && (l1 == l2) && (n1 == n2) | _ => false
  | .insertLane128 l1 n1 => match b with
      | .insertLane128 l2 n2 => (l1 == l2) && (n1 == n2) | _ => false
  | .parity8 => match b with | .parity8 => true | _ => false
  | .select t1 => match b with | .select t2 => arm64TyEq t1 t2 | _ => false
  | .boolNot => match b with | .boolNot => true | _ => false
  | .boolAnd => match b with | .boolAnd => true | _ => false
  | .boolOr => match b with | .boolOr => true | _ => false
  | .boolXor => match b with | .boolXor => true | _ => false

@[expose] def arm64OpEq : Op → Op → Bool
  | .pure p1 a1, .pure p2 a2 => arm64CorePureOpEq p1 p2 && arm64NatListEq a1 a2
  | .undef t1, .undef t2 => arm64TyEq t1 t2
  | .assert c1, .assert c2 => c1 == c2
  | .load w1 a1, .load w2 a2 => arm64MemWEq w1 w2 && (a1 == a2)
  | .store w1 a1 v1, .store w2 a2 v2 => arm64MemWEq w1 w2 && (a1 == a2) && (v1 == v2)
  | .loadAtm w1 o1 a1, .loadAtm w2 o2 a2 =>
      arm64MemWEq w1 w2 && arm64AtomOrdEq o1 o2 && (a1 == a2)
  | .storeAtm w1 o1 a1 v1, .storeAtm w2 o2 a2 v2 =>
      arm64MemWEq w1 w2 && arm64AtomOrdEq o1 o2 && (a1 == a2) && (v1 == v2)
  | .rmwAtm r1 w1 o1 a1 v1, .rmwAtm r2 w2 o2 a2 v2 =>
      arm64RmwOpEq r1 r2 && arm64MemWEq w1 w2 && arm64AtomOrdEq o1 o2 && (a1 == a2) && (v1 == v2)
  | .casAtm w1 s1 f1 a1 e1 d1, .casAtm w2 s2 f2 a2 e2 d2 =>
      arm64MemWEq w1 w2 && arm64AtomOrdEq s1 s2 && arm64AtomOrdEq f1 f2 &&
      (a1 == a2) && (e1 == e2) && (d1 == d2)
  | .storeExcl w1 o1 a1 v1, .storeExcl w2 o2 a2 v2 =>
      arm64MemWEq w1 w2 && arm64AtomOrdEq o1 o2 && (a1 == a2) && (v1 == v2)
  | .call s1 c1 a1, .call s2 c2 a2 => (s1 == s2) && (c1 == c2) && arm64NatListEq a1 a2
  | .callInd t1 c1 a1, .callInd t2 c2 a2 => (t1 == t2) && (c1 == c2) && arm64NatListEq a1 a2
  | .syscall n1 a1, .syscall n2 a2 => (n1 == n2) && arm64NatListEq a1 a2
  | .isaRaw i1 a1, .isaRaw i2 a2 => (i1 == i2) && arm64NatListEq a1 a2
  | _, _ => false

@[expose] def arm64OpsEq : List Op → List Op → Bool
  | [], [] => true
  | x :: xs, y :: ys => arm64OpEq x y && arm64OpsEq xs ys
  | _, _ => false

@[simp] theorem arm64WEq_iff (a b : W) : arm64WEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

@[simp] theorem arm64MemWEq_iff (a b : MemW) : arm64MemWEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem arm64TyEq_iff (a b : Ty) : arm64TyEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [arm64TyEq, arm64WEq_iff]

private theorem arm64BinOpEq_iff (a b : BinOp) : arm64BinOpEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem arm64UnOpEq_iff (a b : UnOp) : arm64UnOpEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem arm64CmpPredEq_iff (a b : CmpPred) : arm64CmpPredEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem arm64OvfPredEq_iff (a b : OvfPred) : arm64OvfPredEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem arm64AtomOrdEq_iff (a b : AtomOrd) : arm64AtomOrdEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem arm64RmwOpEq_iff (a b : RmwOp) : arm64RmwOpEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem arm64NatListEq_iff : ∀ (xs ys : List Nat), arm64NatListEq xs ys = true ↔ xs = ys
  | [], [] => by simp [arm64NatListEq]
  | x :: xs, y :: ys => by simp [arm64NatListEq, arm64NatListEq_iff xs ys]
  | [], _ :: _ => by simp [arm64NatListEq]
  | _ :: _, [] => by simp [arm64NatListEq]

private theorem arm64CorePureOpEq_refl (a : CorePureOp) : arm64CorePureOpEq a a = true := by
  cases a with
  | const w v => cases w <;> simp [arm64CorePureOpEq]
  | _ =>
      simp [arm64CorePureOpEq, arm64WEq_iff, arm64BinOpEq_iff, arm64UnOpEq_iff,
        arm64CmpPredEq_iff, arm64OvfPredEq_iff, arm64TyEq_iff]

private theorem arm64CorePureOpEq_eq {a b : CorePureOp} (h : arm64CorePureOpEq a b = true) :
    a = b := by
  cases a with
  | const w1 v1 =>
      cases b with
      | const w2 v2 =>
          cases w1 <;> cases w2 <;> simp [arm64CorePureOpEq] at h <;> subst h <;> rfl
      | _ => simp [arm64CorePureOpEq] at h
  | _ =>
      cases b <;>
        simp [arm64CorePureOpEq, arm64WEq_iff, arm64BinOpEq_iff, arm64UnOpEq_iff,
          arm64CmpPredEq_iff, arm64OvfPredEq_iff, arm64TyEq_iff, and_assoc] at h ⊢ <;>
        exact h

private theorem arm64CorePureOpEq_iff (a b : CorePureOp) :
    arm64CorePureOpEq a b = true ↔ a = b :=
  ⟨arm64CorePureOpEq_eq, fun h => h ▸ arm64CorePureOpEq_refl a⟩

@[simp] theorem arm64OpEq_iff (a b : Op) : arm64OpEq a b = true ↔ a = b := by
  cases a <;> cases b <;>
    simp [arm64OpEq, arm64CorePureOpEq_iff, arm64NatListEq_iff, arm64TyEq_iff,
      arm64MemWEq_iff, arm64AtomOrdEq_iff, arm64RmwOpEq_iff, and_assoc]

@[simp] theorem arm64OpsEq_iff : ∀ (xs ys : List Op), arm64OpsEq xs ys = true ↔ xs = ys
  | [], [] => by simp [arm64OpsEq]
  | x :: xs, y :: ys => by simp [arm64OpsEq, arm64OpEq_iff, arm64OpsEq_iff xs ys]
  | [], _ :: _ => by simp [arm64OpsEq]
  | _ :: _, [] => by simp [arm64OpsEq]

end

end ProofLib.Arm64.V4
