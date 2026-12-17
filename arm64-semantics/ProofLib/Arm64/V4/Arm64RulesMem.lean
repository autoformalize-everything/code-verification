/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64L0Machine
public import ProofLib.Core.V4.L1.Prologue
import ProofLib.Core.V4.WP.Algebra
import ProofLib.BV.MemEval
import ProofLib.BV.EvalPure
import ProofLib.BV.Atomics
import ProofLib.BV.Norm
import ProofLib.Logic.Core
import ProofLib.Logic.World
import ProofLib.Sep.Arm64
import ProofLib.Effects.Hoare
import ProofLib.Effects.Theory

namespace ProofLib.Arm64.V4

open ProofLib.V4
open ProofLib.V4.L1
open _root_.Arm64
open scoped AtomSep

public section

/-! ## 1. Decidable Checking Helpers -/

/-- Decidable check that architectural location `l` is safe to overwrite without violating
    `PreservedMap` (live `.inReg` callee-saved registers) or `retAddrRes` (live `.inReg` `x30`). -/
@[expose] public def canClobberLoc (cc : CallConv Arm64Loc) (st : Arm64StepState)
    (l : Arm64Loc) : Bool :=
  !(@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap l) &&
  @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc st.retState [l]

/-- Map an AArch64 `MemWidth` to the corresponding scalar V4 IR integer width `W`. -/
@[expose] public def arm64MemWidthToW : MemWidth → W
  | .B8 => .w8
  | .H16 => .w16
  | .W32 => .w32
  | .X64 => .w64

/-- Extension ops converting `Val.decodeLE (arm64MemWidthToMemW sz) bs` at `VarId 0` into the
    64-bit architectural value written by `rb.writeReg w rt (decodeMemSizedPure sz signed bs 0)`. -/
@[expose] public def loadExtOps (w : RegWidth) (sz : MemWidth) (signed : Bool) : List Op :=
  match sz with
  | .X64 =>
      match w with
      | .W64 => []
      | .W32 => [.pure (.trunc .w64 .w32) [0], .pure (.zext .w32 .w64) [0]]
  | .W32 =>
      if signed && w == .W64 then [.pure (.sext .w32 .w64) [0]]
      else [.pure (.zext .w32 .w64) [0]]
  | .H16 =>
      if signed then
        match w with
        | .W64 => [.pure (.sext .w16 .w64) [0]]
        | .W32 => [.pure (.sext .w16 .w32) [0], .pure (.zext .w32 .w64) [0]]
      else [.pure (.zext .w16 .w64) [0]]
  | .B8 =>
      if signed then
        match w with
        | .W64 => [.pure (.sext .w8 .w64) [0]]
        | .W32 => [.pure (.sext .w8 .w32) [0], .pure (.zext .w32 .w64) [0]]
      else [.pure (.zext .w8 .w64) [0]]

/-- Ops asserting 16-byte stack-pointer alignment `(sp &&& 15#64) == 0#64` (pushes 4 values). -/
@[expose] public def spAlignAssertOps (spVar : VarId) : List Op :=
  [ .pure (.const .w64 15#64) [],
    .pure (.bin .and .w64) [spVar + 1, 0],
    .pure (.const .w64 0#64) [],
    .pure (.cmp .eq .w64) [1, 0],
    .assert 0 ]

/-- Ops asserting natural alignment `sz.isAligned ea` for `ea` at `eaVar`. -/
@[expose] public def natAlignAssertOps (eaVar : VarId) (sz : MemWidth) : List Op :=
  match sz with
  | .B8 => []
  | .H16 =>
      [ .pure (.const .w64 1#64) [], .pure (.bin .and .w64) [eaVar + 1, 0],
        .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0 ]
  | .W32 =>
      [ .pure (.const .w64 3#64) [], .pure (.bin .and .w64) [eaVar + 1, 0],
        .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0 ]
  | .X64 =>
      [ .pure (.const .w64 7#64) [], .pure (.bin .and .w64) [eaVar + 1, 0],
        .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0 ]

/-- Pure extension + shift ops implementing `extendVal .W64 (envGet env idxVar) ext amount`
    (for `amount < 64`). Returns `(ops, pushedCount, resVar)`. -/
@[expose] public def extendIdxOps (idxVar : VarId) (ext : ExtendType) (amount : Nat) :
    List Op × Nat × VarId :=
  let (extOps, k1, v1) : List Op × Nat × VarId :=
    match ext with
    | .UXTB => ([.pure (.trunc .w64 .w8) [idxVar], .pure (.zext .w8 .w64) [0]], 2, 0)
    | .UXTH => ([.pure (.trunc .w64 .w16) [idxVar], .pure (.zext .w16 .w64) [0]], 2, 0)
    | .UXTW => ([.pure (.trunc .w64 .w32) [idxVar], .pure (.zext .w32 .w64) [0]], 2, 0)
    | .UXTX => ([], 0, idxVar)
    | .SXTB => ([.pure (.trunc .w64 .w8) [idxVar], .pure (.sext .w8 .w64) [0]], 2, 0)
    | .SXTH => ([.pure (.trunc .w64 .w16) [idxVar], .pure (.sext .w16 .w64) [0]], 2, 0)
    | .SXTW => ([.pure (.trunc .w64 .w32) [idxVar], .pure (.sext .w32 .w64) [0]], 2, 0)
    | .SXTX => ([], 0, idxVar)
  if amount == 0 then (extOps, k1, v1)
  else (extOps ++ [.pure (.const .w64 (BitVec.ofNat 64 amount)) [],
                   .pure (.bin .shl .w64) [v1 + 1, 0]], k1 + 2, 0)

/-- Resolve a 64-bit register operand (`GPR`, `SP`, or `XZR`) into `(prefixOps, pushed, var)`. -/
@[expose] public def lookupRegOps (locMap : LocMap Arm64Loc) (r : Reg) :
    Option (List Op × Nat × VarId) :=
  match r with
  | .xzr => some ([.pure (.const .w64 0#64) []], 1, 0)
  | _ =>
      match arm64RegOrSpLoc? r with
      | some loc =>
          match @LocMap.lookup Arm64Loc arm64LocDecEq locMap loc with
          | some v => some ([], 0, v)
          | none => none
      | none => none

/-- Optional SP-alignment guard emitted when `base = .sp`, returning `(ops, pushed, shiftedBaseVar)`. -/
@[expose] public def baseSpOps (base : Reg) (bVar : VarId) : List Op × Nat × VarId :=
  match base with
  | .sp => (spAlignAssertOps bVar, 4, bVar + 4)
  | _ => ([], 0, bVar)

/-- Result of matching a memory-addressing prefix of `ops` for `addr : AddrMode`. -/
structure AddrCheckRes where
  pushed : Nat
  eaVar : VarId
  wbVar? : Option VarId
  restOps : List Op
  deriving Repr

@[expose] section
deriving instance DecidableEq for AddrCheckRes
end

/-- Match a `[sp + imm]` spill-demotion prefix backed by `checkSpillDemote` + `CorePureOp.allocaAddr`
    and guarded by `Op.assert (allocaAddr == sp + imm)` plus 16-byte SP alignment. -/
@[expose] public def checkSpillDemotePrefix
    (st : Arm64StepState) (spVar : VarId) (imm : BitVec 64) (accessW : MemW) (ops : List Op) :
    Option AddrCheckRes :=
  match ops with
  | .pure (.allocaAddr slot slotOff) [] :: rest =>
      if st.spills.any (fun desc =>
          decide (desc.slot = slot) &&
          checkSpillDemote desc st.spOffset imm.toInt slotOff accessW) then
        let expectedTail : List Op :=
          [ .pure (.const .w64 imm) [],
            .pure (.bin .add .w64) [spVar + 2, 0],
            .pure (.cmp .eq .w64) [2, 0],
            .assert 0 ] ++ spAlignAssertOps (spVar + 4)
        if arm64OpsEq (rest.take expectedTail.length) expectedTail then
          some { pushed := 8, eaVar := 7, wbVar? := none, restOps := rest.drop expectedTail.length }
        else none
      else none
  | _ => none

/-- Match an exact prefix `pref` of `ops`. -/
@[expose] public def matchOpsPrefix (ops pref : List Op) (k : Nat) (eaVar : VarId)
    (wb? : Option VarId) : Option AddrCheckRes :=
  if arm64OpsEq (ops.take pref.length) pref then
    some { pushed := k, eaVar := eaVar, wbVar? := wb?, restOps := ops.drop pref.length }
  else none

/-- Match a prefix of `ops` computing the effective address (and optional writeback value +
    SP-alignment assertion) for `addr : AddrMode`. -/
@[expose] public def checkAddrOps
    (st : Arm64StepState) (addr : AddrMode) (accessW : MemW) (ops : List Op) :
    Option AddrCheckRes :=
  match addr with
  | .Offset base imm | .UnscaledOffset base imm =>
      match lookupRegOps st.locMap base with
      | none => none
      | some (bOps, kb, bVar) =>
          let spillRes? : Option AddrCheckRes :=
            match base with
            | .sp => checkSpillDemotePrefix st bVar imm accessW ops
            | _ => none
          match spillRes? with
          | some res => some res
          | none =>
              let (spOps, ks, bVar1) := baseSpOps base bVar
              let basePref := bOps ++ spOps
              let addPref := basePref ++
                [.pure (.const .w64 imm) [], .pure (.bin .add .w64) [bVar1 + 1, 0]]
              if imm == 0#64 then
                match matchOpsPrefix ops basePref (kb + ks) bVar1 none with
                | some res => some res
                | none => matchOpsPrefix ops addPref (kb + ks + 2) 0 none
              else matchOpsPrefix ops addPref (kb + ks + 2) 0 none
  | .PreIndex base imm =>
      match lookupRegOps st.locMap base with
      | none => none
      | some (bOps, kb, bVar) =>
          let (spOps, ks, bVar1) := baseSpOps base bVar
          let pref := bOps ++ spOps ++
            [.pure (.const .w64 imm) [], .pure (.bin .add .w64) [bVar1 + 1, 0]]
          matchOpsPrefix ops pref (kb + ks + 2) 0 (some 0)
  | .PostIndex base imm =>
      match lookupRegOps st.locMap base with
      | none => none
      | some (bOps, kb, bVar) =>
          let (spOps, ks, bVar1) := baseSpOps base bVar
          let pref := bOps ++ spOps ++
            [.pure (.const .w64 imm) [], .pure (.bin .add .w64) [bVar1 + 1, 0]]
          matchOpsPrefix ops pref (kb + ks + 2) (bVar1 + 2) (some 0)
  | .RegOffset base index ext amount =>
      if !(amount < 64) then none
      else
        match lookupRegOps st.locMap base, lookupRegOps st.locMap index with
        | some (bOps, kb, bVar), some (iOps, ki, iVar0) =>
            let (spOps, ks, bVar1) := baseSpOps base bVar
            let iVar := if ki == 0 then iVar0 + kb + ks else iVar0
            let (eOps, ke, eVar) := extendIdxOps iVar ext amount
            let pref := bOps ++ spOps ++ iOps ++ eOps ++
              [.pure (.bin .add .w64) [bVar1 + ki + ke, eVar]]
            matchOpsPrefix ops pref (kb + ks + ki + ke + 1) 0 none
        | _, _ => none

end

/-! ## 2. Private Architectural & Separation-Logic Bridge Lemmas -/

private theorem intToBv64_toInt (x : BitVec 64) : intToBv64 x.toInt = x := by
  simp only [intToBv64, BitVec.ofInt_toInt]

private theorem intToBv64_ofNat (n : Nat) : intToBv64 (n : Int) = BitVec.ofNat 64 n := by
  simp [intToBv64]

private theorem intToBv64_neg_ofNat (n : Nat) : intToBv64 (-(n : Int)) = -BitVec.ofNat 64 n := by
  simp [intToBv64, BitVec.ofInt_neg]

private theorem arm64MemWidthToMemW_bytes (sz : MemWidth) :
    (arm64MemWidthToMemW sz).bytes = sz.bytes := by
  cases sz <;> rfl

private theorem encodeLE_arm64MemWidth_eq (sz : MemWidth) (v : BitVec 64) :
    Val.encodeLE (arm64MemWidthToMemW sz)
      (match sz with
       | .X64 => .int .w64 v
       | .W32 => .int .w32 (v.truncate 32)
       | .H16 => .int .w16 (v.truncate 16)
       | .B8 => .int .w8 (v.truncate 8)) =
    AtomSep.encodeMemSizedPure sz v := by
  cases sz <;> rfl

private theorem arm64ApplyRegs_sp (rb' : AtomSep.MachineRegs) (s : _root_.Arm64.State) :
    (arm64ApplyRegs rb' s).sp = rb'.sp := by
  have h := arm64ApplyRegs_readLoc rb' s .sp
  simp only [Arm64Loc.readLoc, Arm64Loc.readMachineRegs, Val.int.injEq] at h
  exact eq_of_heq h.2

private theorem readLoc_eq_of_arm64ApplyRegs_ofState (s : _root_.Arm64.State) (l : Arm64Loc) :
    Arm64Loc.readLoc (arm64ApplyRegs (AtomSep.MachineRegs.ofState s) s) l = Arm64Loc.readLoc s l := by
  rw [arm64ApplyRegs_readLoc, Arm64Loc.readMachineRegs_ofState]

private theorem readMachineRegs_writeReg_gpr (rb : AtomSep.MachineRegs)
    (w : RegWidth) (r : Reg) (v : BitVec 64) (loc : Arm64Loc)
    (hr : arm64GprLoc? r = some loc) (l : Arm64Loc) :
    Arm64Loc.readMachineRegs (rb.writeReg w r v) l =
      if l = loc then
        .int .w64 (match w with | .W64 => v | .W32 => (v.truncate 32).zeroExtend 64)
      else Arm64Loc.readMachineRegs rb l := by
  let s : _root_.Arm64.State := rb.applyToState default
  have hof : AtomSep.MachineRegs.ofState s = rb := AtomSep.MachineRegs.ofState_applyToState rb default
  rw [← hof, ← AtomSep.MachineRegs.ofState_writeReg,
      Arm64Loc.readMachineRegs_ofState, Arm64Loc.readMachineRegs_ofState]
  cases r with
  | sp | xzr => simp [arm64GprLoc?] at hr
  | gpr idx =>
      simp only [arm64GprLoc?] at hr
      split at hr
      · rename_i hlt
        cases hr
        have hne31 : (idx == 31#5) = false := by
          simp only [beq_eq_false_iff_ne]
          intro heq
          have : idx.toNat = 31 := by rw [heq]; rfl
          omega
        cases w <;> cases l with
        | x n =>
            simp only [Arm64Loc.readLoc, CpuState.writeReg,
              CpuState.writeReg64, RegFile.read, RegFile.write, hne31, Bool.false_eq_true,
              ↓reduceIte]
            by_cases hEq : BitVec.ofNat 5 n.val = idx
            · have hfin : (⟨idx.toNat, hlt⟩ : Fin 31) = n := by
                ext
                have := congrArg BitVec.toNat hEq
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n.val < 32)] at this
                exact this.symm
              subst hfin
              simp [hEq]
            · have hneLoc : Arm64Loc.x n ≠ Arm64Loc.x ⟨idx.toNat, hlt⟩ := by
                intro h; cases h; apply hEq; simp [BitVec.ofNat_toNat]
              simp [hEq, hneLoc]
        | sp | v _ | flagN | flagZ | flagC | flagV =>
            simp [Arm64Loc.readLoc, CpuState.writeReg, CpuState.writeReg64]
      · cases hr

private theorem readMachineRegs_writeReg_xzr (rb : AtomSep.MachineRegs)
    (w : RegWidth) (r : Reg) (v : BitVec 64)
    (hr : arm64GprLoc? r = none) (hNotSp : r ≠ .sp) :
    rb.writeReg w r v = rb := by
  let s : _root_.Arm64.State := rb.applyToState default
  have hof : AtomSep.MachineRegs.ofState s = rb := AtomSep.MachineRegs.ofState_applyToState rb default
  rw [← hof, ← AtomSep.MachineRegs.ofState_writeReg]
  congr 1
  cases r with
  | sp => exact (hNotSp rfl).elim
  | xzr => cases w <;> rfl
  | gpr idx =>
      simp only [arm64GprLoc?] at hr
      split at hr
      · cases hr
      · rename_i hge
        have h31 : idx = 31#5 := by
          apply BitVec.eq_of_toNat_eq
          have := idx.isLt
          have h31n : (31#5).toNat = 31 := rfl
          omega
        subst h31
        cases w <;> simp [CpuState.writeReg, CpuState.writeReg64]

private theorem readMachineRegs_writeReg64_sp (rb : AtomSep.MachineRegs) (v : BitVec 64)
    (l : Arm64Loc) :
    Arm64Loc.readMachineRegs (rb.writeReg64 .sp v) l =
      if l = .sp then .int .w64 v else Arm64Loc.readMachineRegs rb l := by
  let s : _root_.Arm64.State := rb.applyToState default
  have hof : AtomSep.MachineRegs.ofState s = rb := AtomSep.MachineRegs.ofState_applyToState rb default
  rw [← hof, ← AtomSep.MachineRegs.ofState_writeReg64,
      Arm64Loc.readMachineRegs_ofState, Arm64Loc.readMachineRegs_ofState]
  cases l <;> simp [Arm64Loc.readLoc, CpuState.writeReg64]

private theorem preservedMap_interp_congr_readLoc
    (useTpidr : Bool) (fs : FrameState Arm64Loc) (pm : PreservedMap Arm64Loc)
    (s1 s2 : _root_.Arm64.State)
    (hEq : ∀ l, Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s2 l) :
    PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s1 =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s2 := by
  induction pm with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨l, st⟩
      simp only [PreservedMap.interp, PreservedMap.entryRes]
      rw [ih]
      cases st with
      | inReg =>
          change AtomSep.sepConj (AtomSep.pure (Arm64Loc.readLoc s1 l = fs.savedPreserved l)) _ =
                 AtomSep.sepConj (AtomSep.pure (Arm64Loc.readLoc s2 l = fs.savedPreserved l)) _
          rw [hEq l]
      | spilled _ _ => rfl

private theorem retAddrRes_congr_readLoc
    (useTpidr : Bool) (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc) (retState : SavedLocState)
    (s1 s2 : _root_.Arm64.State)
    (hEq : ∀ l, Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s2 l) :
    retAddrRes (arm64L0MachineOpt useTpidr) cc fs retState s1 =
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs retState s2 := by
  simp only [retAddrRes]
  cases cc.callerReturnSlot <;> cases retState
  · change AtomSep.pure (Arm64Loc.readLoc s1 Arm64Loc.x30 = .int .w64 fs.retAddr) =
           AtomSep.pure (Arm64Loc.readLoc s2 Arm64Loc.x30 = .int .w64 fs.retAddr)
    rw [hEq Arm64Loc.x30]
  · rfl
  · rfl
  · rfl

private theorem arm64GprLoc?_ty {r : Reg} {loc : Arm64Loc}
    (hr : arm64GprLoc? r = some loc) : loc.ty = .int .w64 := by
  cases r with
  | sp | xzr => simp [arm64GprLoc?] at hr
  | gpr idx =>
      simp only [arm64GprLoc?] at hr
      split at hr
      · cases hr; rfl
      · cases hr

private theorem preservedMap_interp_writeReg_eq
    (useTpidr : Bool) (fs : FrameState Arm64Loc) (pm : PreservedMap Arm64Loc)
    (s : _root_.Arm64.State) (w : RegWidth) (r : Reg) (v : BitVec 64)
    (hSafe : ∀ l, arm64GprLoc? r = some l →
      @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm l = false)
    (hNotSp : r ≠ .sp) :
    PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm
        (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg w r v) s) =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s := by
  cases hr : arm64GprLoc? r with
  | none =>
      rw [readMachineRegs_writeReg_xzr _ w r v hr hNotSp]
      exact preservedMap_interp_congr_readLoc useTpidr fs pm _ s (readLoc_eq_of_arm64ApplyRegs_ofState s)
  | some loc =>
      let v' : BitVec 64 := match w with | .W64 => v | .W32 => (v.truncate 32).zeroExtend 64
      have hRead : ∀ l,
          Arm64Loc.readLoc (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg w r v) s) l =
            Arm64Loc.readLoc (Arm64Loc.writeLoc s loc (.int .w64 v')) l := by
        intro l
        rw [arm64ApplyRegs_readLoc, readMachineRegs_writeReg_gpr _ w r v loc hr l]
        by_cases hEq : l = loc
        · subst hEq
          have hty : (Val.int .w64 v').ty = l.ty := (arm64GprLoc?_ty hr).symm
          simp [Arm64Loc.readLoc_writeLoc_same s l (.int .w64 v') hty, v']
        · simp [hEq, Arm64Loc.readMachineRegs_ofState,
                Arm64Loc.readLoc_writeLoc_other s (Ne.symm hEq)]
      rw [preservedMap_interp_congr_readLoc useTpidr fs pm _ _ hRead]
      exact PreservedMap.interp_writeLoc_eq (arm64L0MachineOpt useTpidr) fs pm s loc (.int .w64 v') (hSafe loc hr)

private theorem retAddrRes_writeReg_eq
    (useTpidr : Bool) (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc) (retState : SavedLocState)
    (s : _root_.Arm64.State) (w : RegWidth) (r : Reg) (v : BitVec 64)
    (hSafe : ∀ l, arm64GprLoc? r = some l →
      @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc retState [l] = true)
    (hNotSp : r ≠ .sp) :
    retAddrRes (arm64L0MachineOpt useTpidr) cc fs retState
        (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg w r v) s) =
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs retState s := by
  cases hr : arm64GprLoc? r with
  | none =>
      rw [readMachineRegs_writeReg_xzr _ w r v hr hNotSp]
      exact retAddrRes_congr_readLoc useTpidr cc fs retState _ s (readLoc_eq_of_arm64ApplyRegs_ofState s)
  | some loc =>
      let v' : BitVec 64 := match w with | .W64 => v | .W32 => (v.truncate 32).zeroExtend 64
      have hRead : ∀ l,
          Arm64Loc.readLoc (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg w r v) s) l =
            Arm64Loc.readLoc (Arm64Loc.writeLoc s loc (.int .w64 v')) l := by
        intro l
        rw [arm64ApplyRegs_readLoc, readMachineRegs_writeReg_gpr _ w r v loc hr l]
        by_cases hEq : l = loc
        · subst hEq
          have hty : (Val.int .w64 v').ty = l.ty := (arm64GprLoc?_ty hr).symm
          simp [Arm64Loc.readLoc_writeLoc_same s l (.int .w64 v') hty, v']
        · simp [hEq, Arm64Loc.readMachineRegs_ofState,
                Arm64Loc.readLoc_writeLoc_other s (Ne.symm hEq)]
      rw [retAddrRes_congr_readLoc useTpidr cc fs retState _ _ hRead]
      exact retAddrRes_writeLoc_eq (arm64L0MachineOpt useTpidr) cc fs retState s loc (.int .w64 v') (hSafe loc hr)

private theorem readReg64_of_envMatches
    {m : LocMap Arm64Loc} {env : List Val} {s : _root_.Arm64.State}
    (hMatch : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc m env s)
    {r : Reg} {loc : Arm64Loc} {v : VarId}
    (hr : arm64RegOrSpLoc? r = some loc)
    (hl : @LocMap.lookup Arm64Loc arm64LocDecEq m loc = some v) :
    envGet env v = .int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 r) := by
  have hEq := hMatch loc v hl
  rw [← hEq]
  cases r with
  | xzr => simp [arm64RegOrSpLoc?] at hr
  | sp =>
      simp only [arm64RegOrSpLoc?, Option.some.injEq] at hr
      subst hr
      simp [Arm64Loc.readLoc, AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.ofState]
  | gpr idx =>
      simp only [arm64RegOrSpLoc?] at hr
      split at hr
      · rename_i hlt
        cases hr
        rw [Arm64Loc.readLoc_x_eq_readReg64, BitVec.ofNat_toNat]
        simp [AtomSep.MachineRegs.readReg64_ofState]
      · cases hr

private theorem envGet_append_shift (vs env : List Val) (v : VarId) :
    envGet (vs ++ env) (v + vs.length) = envGet env v := by
  induction vs with
  | nil => simp [envGet]
  | cons a rest ih =>
      simp only [List.cons_append, List.length_cons, Nat.add_succ]
      simpa [envGet] using ih

/-! ## 3. Multi-SP Prologue Scanner & Callee-Saved `STP`/`LDP` Helpers -/

public section

/-- Scan the multi-SP-adjust prologue shape of an AArch64 machine basic block `mb`. -/
@[expose] public def scanArm64Prologue (mb : MachBlock _root_.Arm64.Instr) : PrologueShape :=
  scanMultiSpPrologue mb.insns

private theorem spAdjustsIncreasing_of_from :
    ∀ (steps : List SpAdjustStep) (minIdx : Nat),
      spAdjustOffsetsIncreasingFrom minIdx steps = true →
      spAdjustsIncreasing steps = true
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | s1 :: s2 :: rest, minIdx, h => by
      simp only [spAdjustOffsetsIncreasingFrom, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [spAdjustsIncreasing, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by omega, spAdjustsIncreasing_of_from (s2 :: rest) (s1.insnOffset + 1) ?_⟩
      simp only [spAdjustOffsetsIncreasingFrom, Bool.and_eq_true, decide_eq_true_eq]
      exact h.2

private theorem spAdjustAllNeg_imp_le_zero :
    ∀ (steps : List SpAdjustStep),
      spAdjustAllNeg steps = true →
      steps.all (fun s => decide (s.delta ≤ 0)) = true
  | [], _ => rfl
  | s :: rest, h => by
      simp only [spAdjustAllNeg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨by omega, spAdjustAllNeg_imp_le_zero rest h.2⟩

/-- Every valid AArch64 `PrologueShape` satisfies the ISA-agnostic `prologueShapeWf` predicate. -/
public theorem prologueShapeWf_of_isValidArm64 {p : PrologueShape}
    (h : p.isValidArm64 = true) : prologueShapeWf p = true := by
  simp only [PrologueShape.isValidArm64, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [prologueShapeWf, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨h.1.2, spAdjustAllNeg_imp_le_zero p.spAdjusts h.1.1.1⟩,
    spAdjustsIncreasing_of_from p.spAdjusts 0 h.1.1.2⟩

/-- Applying all multi-SP adjustments of a valid scanned AArch64 prologue subtracts
    `totalFrameBytes` from `sp0`. -/
public theorem scanArm64Prologue_applySpAdjusts_eq
    (sp0 : BitVec 64) (mb : MachBlock _root_.Arm64.Instr)
    (hAligned : (scanArm64Prologue mb).totalFrameBytes % 16 = 0) :
    applySpAdjusts sp0 (scanArm64Prologue mb).spAdjusts =
      sp0 - BitVec.ofNat 64 (scanArm64Prologue mb).totalFrameBytes :=
  applySpAdjusts_of_wf sp0 (scanArm64Prologue mb)
    (prologueShapeWf_of_isValidArm64 (scanMultiSpPrologue_isValidArm64_of_aligned mb.insns hAligned))

/-- Epilogue `ADD SP, SP, #totalFrameBytes` restores `sp0` after any valid scanned multi-SP
    AArch64 prologue. -/
public theorem scanArm64Prologue_epilogue_restores_sp
    (sp0 : BitVec 64) (mb : MachBlock _root_.Arm64.Instr)
    (hAligned : (scanArm64Prologue mb).totalFrameBytes % 16 = 0) :
    applySpAdjusts sp0 (scanArm64Prologue mb).spAdjusts +
      BitVec.ofNat 64 (scanArm64Prologue mb).totalFrameBytes = sp0 :=
  epilogue_restores_sp sp0 (scanArm64Prologue mb)
    (prologueShapeWf_of_isValidArm64 (scanMultiSpPrologue_isValidArm64_of_aligned mb.insns hAligned))

/-- Spill-slot classification of a single 64-bit callee-saved or link register in `st`. -/
@[expose] public def spillSingleReg (cc : CallConv Arm64Loc) (r : Reg) (off : Int)
    (st : Arm64StepState) : Option Arm64StepState :=
  match arm64GprLoc? r with
  | none => none
  | some loc =>
      if !cc.callerReturnSlot && @decide (loc = Arm64Loc.x30) (arm64LocDecEq loc Arm64Loc.x30) &&
          (st.retState == .inReg) then
        some { st with retState := .spilled off .w64 }
      else if @PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap loc == some .inReg then
        some { st with savedMap := @PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap loc (.spilled off .w64) }
      else none

/-- Reload-slot classification of a single 64-bit callee-saved or link register in `st`. -/
@[expose] public def reloadSingleReg (cc : CallConv Arm64Loc) (r : Reg) (off : Int)
    (st : Arm64StepState) : Option Arm64StepState :=
  match arm64GprLoc? r with
  | none => none
  | some loc =>
      if !cc.callerReturnSlot && @decide (loc = Arm64Loc.x30) (arm64LocDecEq loc Arm64Loc.x30) &&
          (st.retState == .spilled off .w64) then
        some { st with retState := .inReg }
      else if @PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap loc ==
          some (.spilled off .w64) then
        some { st with savedMap := @PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap loc .inReg }
      else none

/-- Decidable checker for prologue callee-saved `STP Xt1, Xt2, [SP, #imm]` / `[SP, #-imm]!`,
    returning `(eaOffFromEntrySp, st')` with `savedMap`/`retState` transitioned from `.inReg` to
    `.spilled` and `spOffset` updated on `.PreIndex`. -/
@[expose] public def checkArm64PrologueStpSpill (cc : CallConv Arm64Loc)
    (insn : _root_.Arm64.Instr) (st : Arm64StepState) : Option (Int × Arm64StepState) :=
  match insn with
  | .stp .W64 rt1 rt2 addr =>
      if decide (rt1 = rt2) then none
      else
        let addrInfo? : Option (Int × Int × Bool) :=
          match addr with
          | .PreIndex .sp imm =>
              let off := st.spOffset + imm.toInt
              some (off, off, true)
          | .Offset .sp imm | .UnscaledOffset .sp imm =>
              some (st.spOffset + imm.toInt, st.spOffset, false)
          | _ => none
        match addrInfo? with
        | none => none
        | some (eaOff, newSpOff, isPre) =>
            if isPre && @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp then none
            else
              match spillSingleReg cc rt1 eaOff st with
              | none => none
              | some st1 =>
                  match spillSingleReg cc rt2 (eaOff + 8) st1 with
                  | none => none
                  | some st2 =>
                      let lm' :=
                        if isPre then @LocMap.kill Arm64Loc arm64LocDecEq st2.locMap .sp
                        else st2.locMap
                      some (eaOff, { st2 with locMap := lm', spOffset := newSpOff })
  | _ => none

/-- Decidable checker for epilogue callee-saved `LDP Xt1, Xt2, [SP], #imm` / `[SP, #imm]`,
    returning `(eaOffFromEntrySp, st')` with `savedMap`/`retState` restored from `.spilled` back
    to `.inReg` and `spOffset` updated on `.PostIndex`. -/
@[expose] public def checkArm64EpilogueLdpReload (cc : CallConv Arm64Loc)
    (insn : _root_.Arm64.Instr) (st : Arm64StepState) : Option (Int × Arm64StepState) :=
  match insn with
  | .ldp .W64 false rt1 rt2 addr =>
      if decide (rt1 = rt2) then none
      else
        let addrInfo? : Option (Int × Int × Bool) :=
          match addr with
          | .PostIndex .sp imm =>
              some (st.spOffset, st.spOffset + imm.toInt, true)
          | .Offset .sp imm | .UnscaledOffset .sp imm =>
              some (st.spOffset + imm.toInt, st.spOffset, false)
          | _ => none
        match addrInfo? with
        | none => none
        | some (eaOff, newSpOff, isPost) =>
            match arm64GprLoc? rt1, arm64GprLoc? rt2 with
            | some l1, some l2 =>
                if @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap l1 ||
                    @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap l2 ||
                    (isPost && @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp) ||
                    !@retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [l1, l2] then
                  none
                else
                  match reloadSingleReg cc rt1 eaOff st with
                  | none => none
                  | some st1 =>
                      match reloadSingleReg cc rt2 (eaOff + 8) st1 with
                      | none => none
                      | some st2 =>
                          let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st2.locMap l1
                          let lm2 := @LocMap.kill Arm64Loc arm64LocDecEq lm1 l2
                          let lm3 :=
                            if isPost then @LocMap.kill Arm64Loc arm64LocDecEq lm2 .sp
                            else lm2
                          some (eaOff, { st2 with locMap := lm3, spOffset := newSpOff })
            | _, _ => none
  | _ => none

/-- When `fs.ab desc.slot = fs.entrySp + intToBv64 desc.offsetFromEntrySp` and `checkSpillDemote`
    succeeds, the `allocaAddr == sp + imm` guard emitted by `checkSpillDemotePrefix` evaluates
    identically to `true`. -/
public theorem evalCorePureOp_allocaAddr_assert_trivial
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc) (s : _root_.Arm64.State)
    (desc : SpillSlotDesc) (imm : BitVec 64) (slotOff : Int) (w : MemW)
    (hSp : s.sp = fs.currentSp)
    (hAb : fs.ab desc.slot = fs.entrySp + intToBv64 desc.offsetFromEntrySp)
    (hChk : checkSpillDemote desc fs.spOffset imm.toInt slotOff w = true) :
    evalCorePureOp (arm64V4Arch.symAddr envCtx) fs.ab (arm64V4Arch.tlsBase cfg)
        (.allocaAddr desc.slot slotOff) [] =
      .int .w64 (s.sp + imm) := by
  have h := evalCorePureOp_allocaAddr_eq_sp_disp arm64L0Machine envCtx cfg fs s
    desc imm.toInt slotOff w hSp hAb hChk
  simpa [arm64L0Machine, arm64L0MachineOpt, intToBv64_toInt] using h

end

/-! ## 4. WP Building-Block Lemmas -/

private theorem envGet_zero (a : Val) (env : List Val) : envGet (a :: env) 0 = a := rfl
private theorem envGet_succ (a : Val) (env : List Val) (n : Nat) :
    envGet (a :: env) (n + 1) = envGet env n := rfl

private theorem arm64_wpOps_append
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (ops1 ops2 : List Op) (env : List Val) (k : List Val → AtomSep.SepProp) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit (ops1 ++ ops2) env k =
      wpOps arm64V4Arch lm envCtx cfg ab onExit ops1 env (fun env' =>
        wpOps arm64V4Arch lm envCtx cfg ab onExit ops2 env' k) :=
  wpOps_append arm64V4Arch lm envCtx cfg ab onExit ops1 ops2 env k

private theorem sep_exists_pushed {φ : List Val → Prop} {k : List Val → AtomSep.SepProp}
    {env : List Val} (pushed : List Val) (hφ : φ pushed) :
    k (pushed ++ env) ⊢ ∃ₛ vs : List Val, ⌜φ vs⌝ ∗ k (vs ++ env) :=
  AtomSep.Entails.trans
    (AtomSep.pure_sepConj_intro_left hφ (AtomSep.Entails.refl _))
    (AtomSep.sepExists_intro (fun vs => ⌜φ vs⌝ ∗ k (vs ++ env)) pushed)

private theorem wpOps_spAlignAssertOps
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (spVar : VarId) (env : List Val) (spVal : BitVec 64)
    (hSp : envGet env spVar = .int .w64 spVal)
    (k : List Val → AtomSep.SepProp) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit (spAlignAssertOps spVar) env k ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = 4 ∧ spVal.toNat % 16 = 0⌝ ∗ k (pushed ++ env) := by
  simp only [spAlignAssertOps, wpOps, wpOp, evalCorePureOp, envGetList, List.map_cons, List.map_nil,
    envGet_zero, envGet_succ, argAt, Val.asInt, Val.asBool, evalBinOp, evalCmpPred, BinOp.isDiv,
    Bool.false_eq_true, ↓reduceIte, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, ↓reduceDIte, hSp]
  refine AtomSep.pure_sepConj_elim_left fun hAl => ?_
  have hMod : spVal.toNat % 16 = 0 := (AtomSep.bv64_aligned16_iff_mod16 spVal).mp hAl
  exact sep_exists_pushed
    [.bool ((spVal &&& 15#64) == 0#64), .int .w64 0#64, .int .w64 (spVal &&& 15#64), .int .w64 15#64]
    ⟨rfl, hMod⟩

private theorem wpOps_natAlignAssertOps
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (eaVar : VarId) (sz : MemWidth) (env : List Val) (ea : BitVec 64)
    (hEa : envGet env eaVar = .int .w64 ea)
    (k : List Val → AtomSep.SepProp) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit (natAlignAssertOps eaVar sz) env k ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = (if sz == .B8 then 0 else 4) ∧ sz.isAligned ea = true⌝ ∗
        k (pushed ++ env) := by
  cases sz with
  | B8 =>
      simp only [natAlignAssertOps, wpOps]
      exact sep_exists_pushed [] ⟨rfl, rfl⟩
  | H16 =>
      simp only [natAlignAssertOps, wpOps, wpOp, evalCorePureOp, envGetList, List.map_cons,
        List.map_nil, envGet_zero, envGet_succ, argAt, Val.asInt, Val.asBool, evalBinOp,
        evalCmpPred, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte, hEa]
      refine AtomSep.pure_sepConj_elim_left fun hAl => ?_
      exact sep_exists_pushed
        [.bool ((ea &&& 1#64) == 0#64), .int .w64 0#64, .int .w64 (ea &&& 1#64), .int .w64 1#64]
        ⟨rfl, hAl⟩
  | W32 =>
      simp only [natAlignAssertOps, wpOps, wpOp, evalCorePureOp, envGetList, List.map_cons,
        List.map_nil, envGet_zero, envGet_succ, argAt, Val.asInt, Val.asBool, evalBinOp,
        evalCmpPred, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte, hEa]
      refine AtomSep.pure_sepConj_elim_left fun hAl => ?_
      exact sep_exists_pushed
        [.bool ((ea &&& 3#64) == 0#64), .int .w64 0#64, .int .w64 (ea &&& 3#64), .int .w64 3#64]
        ⟨rfl, hAl⟩
  | X64 =>
      simp only [natAlignAssertOps, wpOps, wpOp, evalCorePureOp, envGetList, List.map_cons,
        List.map_nil, envGet_zero, envGet_succ, argAt, Val.asInt, Val.asBool, evalBinOp,
        evalCmpPred, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte, hEa]
      refine AtomSep.pure_sepConj_elim_left fun hAl => ?_
      exact sep_exists_pushed
        [.bool ((ea &&& 7#64) == 0#64), .int .w64 0#64, .int .w64 (ea &&& 7#64), .int .w64 7#64]
        ⟨rfl, hAl⟩

private theorem signExtend_truncate_32 {n : Nat} (x : BitVec n) :
    (x.signExtend 64).truncate 32 = x.signExtend 32 :=
  AtomSep.BV.bv_setWidth_signExtend_of_le x (by omega)

private theorem signExtend_32_32 (x : BitVec 32) : x.signExtend 32 = x := by
  simp [BitVec.signExtend]

private theorem zeroExtend_truncate_32 {n : Nat} (hn : n ≤ 32) (x : BitVec n) :
    ((x.zeroExtend 64).truncate 32).zeroExtend 64 = x.zeroExtend 64 := by
  simp only [BitVec.truncate, BitVec.zeroExtend]
  rw [BitVec.setWidth_setWidth_of_le x (by omega : 32 ≤ 64),
      BitVec.setWidth_setWidth (by omega : ¬(32 < n ∧ 32 < 64))]

private theorem wpOps_loadExtOps
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (w : RegWidth) (sz : MemWidth) (signed : Bool) (bs : List (BitVec 8))
    (env : List Val) (k : List Val → AtomSep.SepProp) :
    let rawVal := Val.decodeLE (arm64MemWidthToMemW sz) bs
    let resVal : BitVec 64 :=
      let d := AtomSep.decodeMemSizedPure sz signed bs 0
      match w with | .W64 => d | .W32 => (d.truncate 32).zeroExtend 64
    wpOps arm64V4Arch lm envCtx cfg ab onExit (loadExtOps w sz signed) (rawVal :: env) k ⊢
      ∃ₛ ext : List Val,
        ⌜ext.length = (loadExtOps w sz signed).length ∧
          envGet (ext ++ rawVal :: env) 0 = .int .w64 resVal⌝ ∗
        k (ext ++ rawVal :: env) := by
  dsimp only
  cases sz <;> cases signed <;> cases w <;>
    simp only [loadExtOps, arm64MemWidthToMemW, Val.decodeLE, AtomSep.decodeMemSizedPure,
      wpOps, wpOp, evalCorePureOp, envGetList, envGet, argAt, Val.asInt,
      List.getD, 
      Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  · exact sep_exists_pushed [_] ⟨rfl, by simp [envGet]⟩
  · exact sep_exists_pushed [_] ⟨rfl, rfl⟩
  · exact sep_exists_pushed [_, _] ⟨rfl, by simp [envGet, signExtend_truncate_32]⟩
  · exact sep_exists_pushed [_] ⟨rfl, rfl⟩
  · exact sep_exists_pushed [_] ⟨rfl, by simp [envGet]⟩
  · exact sep_exists_pushed [_] ⟨rfl, rfl⟩
  · exact sep_exists_pushed [_, _] ⟨rfl, by simp [envGet, signExtend_truncate_32]⟩
  · exact sep_exists_pushed [_] ⟨rfl, rfl⟩
  · exact sep_exists_pushed [_] ⟨rfl, by simp [envGet]⟩
  · exact sep_exists_pushed [_] ⟨rfl, rfl⟩
  · exact sep_exists_pushed [_] ⟨rfl, by simp [envGet, signExtend_truncate_32]; rfl⟩
  · exact sep_exists_pushed [_] ⟨rfl, rfl⟩
  · exact sep_exists_pushed [_, _] ⟨rfl, rfl⟩
  · exact sep_exists_pushed [] ⟨rfl, rfl⟩
  · exact sep_exists_pushed [_, _] ⟨rfl, rfl⟩
  · exact sep_exists_pushed [] ⟨rfl, rfl⟩

private theorem wpOps_extendIdxOps
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (idxVar : VarId) (ext : ExtendType) (amount : Nat) (hAmt : amount < 64)
    (env : List Val) (idxVal : BitVec 64) (hIdx : envGet env idxVar = .int .w64 idxVal)
    (k : List Val → AtomSep.SepProp) :
    let r := extendIdxOps idxVar ext amount
    wpOps arm64V4Arch lm envCtx cfg ab onExit r.1 env k ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = r.2.1 ∧
          envGet (pushed ++ env) r.2.2 = .int .w64 (extendVal .W64 idxVal ext amount)⌝ ∗
        k (pushed ++ env) := by
  have hMod : (BitVec.ofNat 64 amount).toNat % 64 = amount := by
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : amount < 2 ^ 64), Nat.mod_eq_of_lt hAmt]
  have hExt : ∀ (k0 : List Val → AtomSep.SepProp),
      let p : List Op × Nat × VarId :=
        match ext with
        | .UXTB => ([.pure (.trunc .w64 .w8) [idxVar], .pure (.zext .w8 .w64) [0]], 2, 0)
        | .UXTH => ([.pure (.trunc .w64 .w16) [idxVar], .pure (.zext .w16 .w64) [0]], 2, 0)
        | .UXTW => ([.pure (.trunc .w64 .w32) [idxVar], .pure (.zext .w32 .w64) [0]], 2, 0)
        | .UXTX => ([], 0, idxVar)
        | .SXTB => ([.pure (.trunc .w64 .w8) [idxVar], .pure (.sext .w8 .w64) [0]], 2, 0)
        | .SXTH => ([.pure (.trunc .w64 .w16) [idxVar], .pure (.sext .w16 .w64) [0]], 2, 0)
        | .SXTW => ([.pure (.trunc .w64 .w32) [idxVar], .pure (.sext .w32 .w64) [0]], 2, 0)
        | .SXTX => ([], 0, idxVar)
      wpOps arm64V4Arch lm envCtx cfg ab onExit p.1 env k0 ⊢
        ∃ₛ pushed : List Val,
          ⌜pushed.length = p.2.1 ∧
            envGet (pushed ++ env) p.2.2 = .int .w64 (extendVal .W64 idxVal ext 0)⌝ ∗
          k0 (pushed ++ env) := by
    intro k0
    cases ext <;>
      simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map_cons, List.map_nil,
        envGet_zero, argAt, Val.asInt, List.getD, List.getElem?_cons_zero, Option.getD_some,
        ↓reduceDIte, hIdx, extendVal, BitVec.shiftLeft_zero]
    · exact sep_exists_pushed [_, _] ⟨rfl, rfl⟩
    · exact sep_exists_pushed [_, _] ⟨rfl, rfl⟩
    · exact sep_exists_pushed [_, _] ⟨rfl, rfl⟩
    · exact sep_exists_pushed [] ⟨rfl, by simpa using hIdx⟩
    · exact sep_exists_pushed [_, _] ⟨rfl, rfl⟩
    · exact sep_exists_pushed [_, _] ⟨rfl, rfl⟩
    · exact sep_exists_pushed [_, _] ⟨rfl, rfl⟩
    · exact sep_exists_pushed [] ⟨rfl, by simpa using hIdx⟩
  dsimp only [extendIdxOps]
  by_cases h0 : amount == 0
  · have ha0 : amount = 0 := by simpa using h0
    subst ha0; simpa [h0] using hExt k
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    rw [arm64_wpOps_append]
    refine AtomSep.Entails.trans (hExt _) ?_
    refine AtomSep.sepExists_elim fun pushed1 => AtomSep.pure_sepConj_elim_left fun ⟨hlen1, hv1⟩ => ?_
    have hShift :
        (extendVal .W64 idxVal ext 0) <<< ((BitVec.ofNat 64 amount).toNat % 64) =
          extendVal .W64 idxVal ext amount := by
      rw [hMod]; cases ext <;> simp [extendVal]
    simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map_cons, List.map_nil,
      envGet_zero, envGet_succ, argAt, Val.asInt, evalBinOp, BinOp.isDiv, Bool.false_eq_true,
      ↓reduceIte, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte]
    let vRes := extendVal .W64 idxVal ext amount
    cases ext <;>
      · dsimp only at hv1 hlen1 ⊢
        simp only [envGet, List.getD] at hv1
        rw [hv1]
        simp only [↓reduceDIte, W.bits, hShift]
        rw [← List.cons_append, ← List.cons_append]
        refine AtomSep.Entails.trans ?_
          (AtomSep.sepExists_intro _
            ([.int .w64 vRes, .int .w64 (BitVec.ofNat 64 amount)] ++ pushed1))
        exact AtomSep.pure_sepConj_intro_left ⟨by simp [hlen1], rfl⟩ (AtomSep.Entails.refl _)

private theorem wpOps_lookupRegOps
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (locMap : LocMap Arm64Loc) (r : Reg) (bOps : List Op) (kb : Nat) (bVar : VarId)
    (env : List Val) (s : _root_.Arm64.State)
    (hMatch : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s)
    (hL : lookupRegOps locMap r = some (bOps, kb, bVar))
    (k : List Val → AtomSep.SepProp) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit bOps env k ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = kb ∧
          envGet (pushed ++ env) bVar = .int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 r)⌝ ∗
        k (pushed ++ env) := by
  cases r with
  | xzr =>
      simp only [lookupRegOps, Option.some.injEq, Prod.mk.injEq] at hL
      rcases hL with ⟨rfl, rfl, rfl⟩
      simp only [wpOps, wpOp, evalCorePureOp]
      exact sep_exists_pushed [.int .w64 0#64] ⟨rfl, rfl⟩
  | sp =>
      simp only [lookupRegOps, arm64RegOrSpLoc?] at hL
      cases hLu : @LocMap.lookup Arm64Loc arm64LocDecEq locMap .sp with
      | none => simp [hLu] at hL
      | some v =>
          simp only [hLu, Option.some.injEq, Prod.mk.injEq] at hL
          rcases hL with ⟨rfl, rfl, rfl⟩
          simp only [wpOps]
          exact sep_exists_pushed [] ⟨rfl, readReg64_of_envMatches hMatch rfl hLu⟩
  | gpr idx =>
      simp only [lookupRegOps] at hL
      cases hr : arm64RegOrSpLoc? (.gpr idx) with
      | none => simp [hr] at hL
      | some loc =>
          simp only [hr] at hL
          cases hLu : @LocMap.lookup Arm64Loc arm64LocDecEq locMap loc with
          | none => simp [hLu] at hL
          | some v =>
              simp only [hLu, Option.some.injEq, Prod.mk.injEq] at hL
              rcases hL with ⟨rfl, rfl, rfl⟩
              simp only [wpOps]
              exact sep_exists_pushed [] ⟨rfl, readReg64_of_envMatches hMatch hr hLu⟩

private theorem wpOps_baseSpOps
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (base : Reg) (bVar : VarId) (env : List Val) (s : _root_.Arm64.State)
    (hB : envGet env bVar = .int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 base))
    (k : List Val → AtomSep.SepProp) :
    let r := baseSpOps base bVar
    wpOps arm64V4Arch lm envCtx cfg ab onExit r.1 env k ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = r.2.1 ∧
          envGet (pushed ++ env) r.2.2 = .int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 base) ∧
          AtomSep.checkRegSPAlignedPure (AtomSep.MachineRegs.ofState s) base = true⌝ ∗
        k (pushed ++ env) := by
  cases base with
  | sp =>
      have hSp : envGet env bVar = .int .w64 s.sp := by
        simpa [AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.ofState] using hB
      simp only [baseSpOps]
      refine AtomSep.Entails.trans (wpOps_spAlignAssertOps lm envCtx cfg ab onExit bVar env s.sp hSp k) ?_
      refine AtomSep.sepExists_elim fun pushed => AtomSep.pure_sepConj_elim_left fun ⟨hlen, hMod⟩ => ?_
      have hSpAl : (AtomSep.MachineRegs.ofState s).spAligned = true :=
        AtomSep.spAligned_of_mod16 (by simpa [AtomSep.MachineRegs.ofState] using hMod)
      refine sep_exists_pushed pushed ⟨hlen, ?_, hSpAl⟩
      rw [← hlen, envGet_append_shift, hB]
  | gpr _ | xzr =>
      simp only [baseSpOps, wpOps]
      exact sep_exists_pushed [] ⟨rfl, by simpa using hB, rfl⟩

private theorem wpOps_addImm64
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (bVar : VarId) (bVal imm : BitVec 64) (env : List Val)
    (hB : envGet env bVar = .int .w64 bVal) (k : List Val → AtomSep.SepProp) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit
      [.pure (.const .w64 imm) [], .pure (.bin .add .w64) [bVar + 1, 0]] env k ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = 2 ∧ envGet (pushed ++ env) 0 = .int .w64 (bVal + imm)⌝ ∗
        k (pushed ++ env) := by
  simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map_cons, List.map_nil, envGet_zero,
    envGet_succ, argAt, Val.asInt, evalBinOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte, hB]
  exact sep_exists_pushed [.int .w64 (bVal + imm), .int .w64 imm] ⟨rfl, rfl⟩

private theorem matchOpsPrefix_spec {ops pref : List Op} {k : Nat} {eaVar : VarId}
    {wb? : Option VarId} {res : AddrCheckRes}
    (h : matchOpsPrefix ops pref k eaVar wb? = some res) :
    ops = pref ++ res.restOps ∧ res.pushed = k ∧ res.eaVar = eaVar ∧ res.wbVar? = wb? := by
  simp only [matchOpsPrefix] at h
  split at h
  · rename_i hEq
    cases h
    have hT : ops.take pref.length = pref := by simpa using hEq
    have h1 := List.take_append_drop pref.length ops
    rw [hT] at h1
    exact ⟨h1.symm, rfl, rfl, rfl⟩
  · cases h

private theorem wpOps_checkSpillDemotePrefix
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (st : Arm64StepState) (spVar : VarId) (imm : BitVec 64) (accessW : MemW)
    (ops : List Op) (res : AddrCheckRes) (env : List Val) (s : _root_.Arm64.State)
    (hSp : envGet env spVar = .int .w64 s.sp)
    (hChk : checkSpillDemotePrefix st spVar imm accessW ops = some res)
    (k : List Val → AtomSep.SepProp) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit ops env k ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = res.pushed ∧
          envGet (pushed ++ env) res.eaVar = .int .w64 (s.sp + imm) ∧
          res.wbVar? = none ∧
          (AtomSep.MachineRegs.ofState s).spAligned = true⌝ ∗
        wpOps arm64V4Arch lm envCtx cfg ab onExit res.restOps (pushed ++ env) k := by
  unfold checkSpillDemotePrefix at hChk
  split at hChk
  · rename_i slot slotOff rest
    split at hChk
    · dsimp only at hChk
      split at hChk
      · rename_i hTake
        cases hChk
        have hTakeEq : rest.take 9 =
            [.pure (.const .w64 imm) [],
             .pure (.bin .add .w64) [spVar + 2, 0],
             .pure (.cmp .eq .w64) [2, 0],
             .assert 0] ++ spAlignAssertOps (spVar + 4) := by
          simpa [spAlignAssertOps] using hTake
        have hRest : rest = ([.pure (.const .w64 imm) [],
            .pure (.bin .add .w64) [spVar + 2, 0],
            .pure (.cmp .eq .w64) [2, 0],
            .assert 0] ++ spAlignAssertOps (spVar + 4)) ++ rest.drop 9 := by
          rw [← hTakeEq, List.take_append_drop]
        rw [hRest]
        let eaAlloca := ab slot + BitVec.ofInt 64 slotOff
        simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map_cons, List.map_nil,
          envGet_zero, envGet_succ, argAt, Val.asInt, Val.asBool, evalBinOp, evalCmpPred,
          BinOp.isDiv, Bool.false_eq_true, ↓reduceIte, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte, List.cons_append, hSp]
        refine AtomSep.pure_sepConj_elim_left fun hEq => ?_
        have hAllocaEq : eaAlloca = s.sp + imm := by simpa using hEq
        let midEnv : List Val :=
          .bool (eaAlloca == s.sp + imm) :: .int .w64 (s.sp + imm) ::
            .int .w64 imm :: .int .w64 eaAlloca :: env
        have hSp4 : envGet midEnv (spVar + 4) = .int .w64 s.sp := by
          simpa [midEnv, envGet_succ] using hSp
        rw [arm64_wpOps_append]
        refine AtomSep.Entails.trans
          (wpOps_spAlignAssertOps lm envCtx cfg ab onExit (spVar + 4) midEnv s.sp hSp4 _) ?_
        refine AtomSep.sepExists_elim fun pushed2 =>
          AtomSep.pure_sepConj_elim_left fun ⟨hlen2, hMod⟩ => ?_
        have hSpAl : (AtomSep.MachineRegs.ofState s).spAligned = true :=
          AtomSep.spAligned_of_mod16 (by simpa [AtomSep.MachineRegs.ofState] using hMod)
        let pushedAll : List Val :=
          pushed2 ++ [.bool (eaAlloca == s.sp + imm), .int .w64 (s.sp + imm),
            .int .w64 imm, .int .w64 eaAlloca]
        have hEnvEq : pushed2 ++ midEnv = pushedAll ++ env := by
          simp [pushedAll, midEnv, List.append_assoc]
        rw [hEnvEq]
        refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ pushedAll)
        refine AtomSep.pure_sepConj_intro_left ⟨by simp [pushedAll, hlen2], ?_, trivial, hSpAl⟩ ?_
        · have hIdx7 : envGet (pushed2 ++ ([.bool (eaAlloca == s.sp + imm),
                .int .w64 (s.sp + imm), .int .w64 imm, .int .w64 eaAlloca] ++ env))
                (3 + pushed2.length) = .int .w64 eaAlloca := by
            rw [envGet_append_shift]; rfl
          rw [hlen2] at hIdx7
          simpa [pushedAll, List.append_assoc, hAllocaEq] using hIdx7
        · simp only [spAlignAssertOps, List.nil_append, List.cons_append, List.length_cons,
            List.length_nil, List.drop_succ_cons, List.drop_zero]
          exact AtomSep.Entails.refl _
      · cases hChk
    · cases hChk
  · cases hChk

private theorem wpOps_checkAddrOps
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (st : Arm64StepState) (addr : AddrMode) (accessW : MemW)
    (ops : List Op) (res : AddrCheckRes) (env : List Val) (s : _root_.Arm64.State)
    (hMatch : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s)
    (hChk : checkAddrOps st addr accessW ops = some res)
    (k : List Val → AtomSep.SepProp) :
    let rb := AtomSep.MachineRegs.ofState s
    let (ea, wb) := AtomSep.evalAddrModePure rb addr
    wpOps arm64V4Arch lm envCtx cfg ab onExit ops env k ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = res.pushed ∧
          envGet (pushed ++ env) res.eaVar = .int .w64 ea ∧
          AtomSep.checkAddrSPAlignedPure rb addr = true ∧
          (match wb, res.wbVar? with
           | none, none => True
           | some (_, wbVal), some wbVar => envGet (pushed ++ env) wbVar = .int .w64 wbVal
           | _, _ => False)⌝ ∗
        wpOps arm64V4Arch lm envCtx cfg ab onExit res.restOps (pushed ++ env) k := by
  dsimp only
  cases addr with
  | Offset base imm | UnscaledOffset base imm =>
      simp only [checkAddrOps] at hChk
      cases hB : lookupRegOps st.locMap base with
      | none => simp [hB] at hChk
      | some pB =>
          rcases pB with ⟨bOps, kb, bVar⟩
          simp only [hB] at hChk
          split at hChk
          · rename_i res0 hSpill
            cases hChk
            cases base with
            | gpr _ | xzr => simp at hSpill
            | sp =>
                simp only [lookupRegOps, arm64RegOrSpLoc?] at hB
                cases hLu : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap .sp with
                | none => simp [hLu] at hB
                | some spV =>
                    simp only [hLu, Option.some.injEq, Prod.mk.injEq] at hB
                    rcases hB with ⟨_, _, rfl⟩
                    have hSp : envGet env spV = .int .w64 s.sp := by
                      simpa [AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.ofState] using
                        readReg64_of_envMatches hMatch (r := .sp) rfl hLu
                    refine AtomSep.Entails.trans
                      (wpOps_checkSpillDemotePrefix lm envCtx cfg ab onExit st spV imm accessW
                        ops res env s hSp hSpill k) ?_
                    refine AtomSep.sepExists_elim fun pushed =>
                      AtomSep.pure_sepConj_elim_left fun ⟨hlen, hea, hwb, hspAl⟩ => ?_
                    refine sep_exists_pushed
                      (k := fun e => wpOps arm64V4Arch lm envCtx cfg ab onExit res.restOps e k)
                      pushed ⟨hlen, ?_, ?_, by simp [AtomSep.evalAddrModePure, hwb]⟩
                    · simpa [AtomSep.evalAddrModePure, AtomSep.MachineRegs.readReg64,
                        AtomSep.MachineRegs.ofState] using hea
                    · simpa [AtomSep.checkAddrSPAlignedPure, AtomSep.checkRegSPAlignedPure, AddrMode.baseReg] using hspAl
          · have hCase :
                (imm = 0#64 ∧ ops = (bOps ++ (baseSpOps base bVar).1) ++ res.restOps ∧
                  res.pushed = kb + (baseSpOps base bVar).2.1 ∧
                  res.eaVar = (baseSpOps base bVar).2.2 ∧ res.wbVar? = none) ∨
                (ops = (bOps ++ (baseSpOps base bVar).1 ++
                  [.pure (.const .w64 imm) [], .pure (.bin .add .w64) [(baseSpOps base bVar).2.2 + 1, 0]]) ++ res.restOps ∧
                  res.pushed = kb + (baseSpOps base bVar).2.1 + 2 ∧
                  res.eaVar = 0 ∧ res.wbVar? = none) := by
              by_cases hImm0 : imm == 0#64
              · simp only [hImm0, ↓reduceIte] at hChk
                cases hM0 : matchOpsPrefix ops (bOps ++ (baseSpOps base bVar).1)
                    (kb + (baseSpOps base bVar).2.1) (baseSpOps base bVar).2.2 none with
                | some r0 =>
                    simp only [hM0, Option.some.injEq] at hChk; subst hChk
                    rcases matchOpsPrefix_spec hM0 with ⟨h1, h2, h3, h4⟩
                    exact Or.inl ⟨by simpa using hImm0, h1, h2, h3, h4⟩
                | none =>
                    simp only [hM0] at hChk
                    exact Or.inr (matchOpsPrefix_spec hChk)
              · simp only [hImm0, Bool.false_eq_true, ↓reduceIte] at hChk
                exact Or.inr (matchOpsPrefix_spec hChk)
            rcases hCase with ⟨rfl, hOps, hP, hE, hW⟩ | ⟨hOps, hP, hE, hW⟩
            · rw [hOps, arm64_wpOps_append, arm64_wpOps_append]
              refine AtomSep.Entails.trans (wpOps_lookupRegOps lm envCtx cfg ab onExit st.locMap base bOps kb bVar env s hMatch hB _) ?_
              refine AtomSep.sepExists_elim fun p1 => AtomSep.pure_sepConj_elim_left fun ⟨hlen1, hBv1⟩ => ?_
              refine AtomSep.Entails.trans (wpOps_baseSpOps lm envCtx cfg ab onExit base bVar (p1 ++ env) s hBv1 _) ?_
              refine AtomSep.sepExists_elim fun p2 => AtomSep.pure_sepConj_elim_left fun ⟨hlen2, hBv2, hSpAl⟩ => ?_
              rw [← List.append_assoc]
              refine sep_exists_pushed
                (k := fun e => wpOps arm64V4Arch lm envCtx cfg ab onExit res.restOps e k)
                (p2 ++ p1) ⟨by simp only [List.length_append, hlen1, hlen2, hP]; exact Nat.add_comm _ _, ?_, ?_, by simp [AtomSep.evalAddrModePure, hW]⟩
              · rw [hE, List.append_assoc, hBv2]; simp [AtomSep.evalAddrModePure]
              · simpa [AtomSep.checkAddrSPAlignedPure, AddrMode.baseReg] using hSpAl
            · rw [hOps, arm64_wpOps_append, arm64_wpOps_append, arm64_wpOps_append]
              refine AtomSep.Entails.trans (wpOps_lookupRegOps lm envCtx cfg ab onExit st.locMap base bOps kb bVar env s hMatch hB _) ?_
              refine AtomSep.sepExists_elim fun p1 => AtomSep.pure_sepConj_elim_left fun ⟨hlen1, hBv1⟩ => ?_
              refine AtomSep.Entails.trans (wpOps_baseSpOps lm envCtx cfg ab onExit base bVar (p1 ++ env) s hBv1 _) ?_
              refine AtomSep.sepExists_elim fun p2 => AtomSep.pure_sepConj_elim_left fun ⟨hlen2, hBv2, hSpAl⟩ => ?_
              refine AtomSep.Entails.trans (wpOps_addImm64 lm envCtx cfg ab onExit _ _ imm (p2 ++ (p1 ++ env)) hBv2 _) ?_
              refine AtomSep.sepExists_elim fun p3 => AtomSep.pure_sepConj_elim_left fun ⟨hlen3, hEa3⟩ => ?_
              have hAssoc : p3 ++ (p2 ++ (p1 ++ env)) = (p3 ++ p2 ++ p1) ++ env := by simp [List.append_assoc]
              rw [hAssoc]
              refine sep_exists_pushed
                (k := fun e => wpOps arm64V4Arch lm envCtx cfg ab onExit res.restOps e k)
                (p3 ++ p2 ++ p1) ⟨by simp only [List.length_append, hlen1, hlen2, hlen3, hP]; ac_rfl, ?_, ?_, by simp [AtomSep.evalAddrModePure, hW]⟩
              · rw [hE, ← hAssoc, hEa3]; simp [AtomSep.evalAddrModePure]
              · simpa [AtomSep.checkAddrSPAlignedPure, AddrMode.baseReg] using hSpAl
  | PreIndex base imm =>
      simp only [checkAddrOps] at hChk
      cases hB : lookupRegOps st.locMap base with
      | none => simp [hB] at hChk
      | some pB =>
          rcases pB with ⟨bOps, kb, bVar⟩
          simp only [hB] at hChk
          rcases matchOpsPrefix_spec hChk with ⟨hOps, hP, hE, hW⟩
          rw [hOps, arm64_wpOps_append, arm64_wpOps_append, arm64_wpOps_append]
          refine AtomSep.Entails.trans (wpOps_lookupRegOps lm envCtx cfg ab onExit st.locMap base bOps kb bVar env s hMatch hB _) ?_
          refine AtomSep.sepExists_elim fun p1 => AtomSep.pure_sepConj_elim_left fun ⟨hlen1, hBv1⟩ => ?_
          refine AtomSep.Entails.trans (wpOps_baseSpOps lm envCtx cfg ab onExit base bVar (p1 ++ env) s hBv1 _) ?_
          refine AtomSep.sepExists_elim fun p2 => AtomSep.pure_sepConj_elim_left fun ⟨hlen2, hBv2, hSpAl⟩ => ?_
          refine AtomSep.Entails.trans (wpOps_addImm64 lm envCtx cfg ab onExit _ _ imm (p2 ++ (p1 ++ env)) hBv2 _) ?_
          refine AtomSep.sepExists_elim fun p3 => AtomSep.pure_sepConj_elim_left fun ⟨hlen3, hEa3⟩ => ?_
          have hAssoc : p3 ++ (p2 ++ (p1 ++ env)) = (p3 ++ p2 ++ p1) ++ env := by simp [List.append_assoc]
          rw [hAssoc]
          refine sep_exists_pushed
            (k := fun e => wpOps arm64V4Arch lm envCtx cfg ab onExit res.restOps e k)
            (p3 ++ p2 ++ p1) ⟨by simp only [List.length_append, hlen1, hlen2, hlen3, hP]; ac_rfl, ?_, ?_, ?_⟩
          · dsimp only [AtomSep.evalAddrModePure]; rw [hE, ← hAssoc]; exact hEa3
          · simpa [AtomSep.checkAddrSPAlignedPure, AddrMode.baseReg] using hSpAl
          · dsimp only [AtomSep.evalAddrModePure]; rw [hW]; simpa [← hAssoc] using hEa3
  | PostIndex base imm =>
      simp only [checkAddrOps] at hChk
      cases hB : lookupRegOps st.locMap base with
      | none => simp [hB] at hChk
      | some pB =>
          rcases pB with ⟨bOps, kb, bVar⟩
          simp only [hB] at hChk
          rcases matchOpsPrefix_spec hChk with ⟨hOps, hP, hE, hW⟩
          rw [hOps, arm64_wpOps_append, arm64_wpOps_append, arm64_wpOps_append]
          refine AtomSep.Entails.trans (wpOps_lookupRegOps lm envCtx cfg ab onExit st.locMap base bOps kb bVar env s hMatch hB _) ?_
          refine AtomSep.sepExists_elim fun p1 => AtomSep.pure_sepConj_elim_left fun ⟨hlen1, hBv1⟩ => ?_
          refine AtomSep.Entails.trans (wpOps_baseSpOps lm envCtx cfg ab onExit base bVar (p1 ++ env) s hBv1 _) ?_
          refine AtomSep.sepExists_elim fun p2 => AtomSep.pure_sepConj_elim_left fun ⟨hlen2, hBv2, hSpAl⟩ => ?_
          refine AtomSep.Entails.trans (wpOps_addImm64 lm envCtx cfg ab onExit _ _ imm (p2 ++ (p1 ++ env)) hBv2 _) ?_
          refine AtomSep.sepExists_elim fun p3 => AtomSep.pure_sepConj_elim_left fun ⟨hlen3, hEa3⟩ => ?_
          have hAssoc : p3 ++ (p2 ++ (p1 ++ env)) = (p3 ++ p2 ++ p1) ++ env := by simp [List.append_assoc]
          rw [hAssoc]
          refine sep_exists_pushed
            (k := fun e => wpOps arm64V4Arch lm envCtx cfg ab onExit res.restOps e k)
            (p3 ++ p2 ++ p1) ⟨by simp only [List.length_append, hlen1, hlen2, hlen3, hP]; ac_rfl, ?_, ?_, ?_⟩
          · dsimp only [AtomSep.evalAddrModePure]; rw [hE, ← hAssoc, ← hlen3, envGet_append_shift]; exact hBv2
          · simpa [AtomSep.checkAddrSPAlignedPure, AddrMode.baseReg] using hSpAl
          · dsimp only [AtomSep.evalAddrModePure]; rw [hW]; simpa [← hAssoc] using hEa3
  | RegOffset base index ext amount =>
      simp only [checkAddrOps] at hChk
      by_cases hAmt : amount < 64
      · simp only [hAmt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
        cases hB : lookupRegOps st.locMap base with
        | none => simp [hB] at hChk
        | some pB =>
            cases hI : lookupRegOps st.locMap index with
            | none => simp [hB, hI] at hChk
            | some pI =>
                rcases pB with ⟨bOps, kb, bVar⟩
                rcases pI with ⟨iOps, ki, iVar0⟩
                simp only [hB, hI] at hChk
                rcases matchOpsPrefix_spec hChk with ⟨hOps, hP, hE, hW⟩
                rw [hOps, arm64_wpOps_append, arm64_wpOps_append, arm64_wpOps_append,
                    arm64_wpOps_append, arm64_wpOps_append]
                refine AtomSep.Entails.trans (wpOps_lookupRegOps lm envCtx cfg ab onExit st.locMap base bOps kb bVar env s hMatch hB _) ?_
                refine AtomSep.sepExists_elim fun p1 => AtomSep.pure_sepConj_elim_left fun ⟨hlen1, hBv1⟩ => ?_
                refine AtomSep.Entails.trans (wpOps_baseSpOps lm envCtx cfg ab onExit base bVar (p1 ++ env) s hBv1 _) ?_
                refine AtomSep.sepExists_elim fun p2 => AtomSep.pure_sepConj_elim_left fun ⟨hlen2, hBv2, hSpAl⟩ => ?_
                have hIdxStep : ∀ k0,
                    wpOps arm64V4Arch lm envCtx cfg ab onExit iOps (p2 ++ (p1 ++ env)) k0 ⊢
                      ∃ₛ p3 : List Val,
                        ⌜p3.length = ki ∧
                          envGet (p3 ++ (p2 ++ (p1 ++ env)))
                            (if ki == 0 then iVar0 + kb + (baseSpOps base bVar).2.1 else iVar0) =
                            .int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 index)⌝ ∗
                        k0 (p3 ++ (p2 ++ (p1 ++ env))) := by
                  intro k0
                  cases index with
                  | xzr =>
                      simp only [lookupRegOps, Option.some.injEq, Prod.mk.injEq] at hI
                      rcases hI with ⟨rfl, rfl, rfl⟩
                      simp only [wpOps, wpOp, evalCorePureOp]
                      exact sep_exists_pushed [.int .w64 0#64] ⟨rfl, rfl⟩
                  | sp =>
                      simp only [lookupRegOps, arm64RegOrSpLoc?] at hI
                      cases hLu : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap .sp with
                      | none => simp [hLu] at hI
                      | some v =>
                          simp only [hLu, Option.some.injEq, Prod.mk.injEq] at hI
                          rcases hI with ⟨rfl, rfl, rfl⟩
                          simp only [wpOps]
                          refine sep_exists_pushed [] ⟨rfl, ?_⟩
                          simp only [List.nil_append, beq_self_eq_true, ↓reduceIte]
                          rw [← hlen2, envGet_append_shift, ← hlen1, envGet_append_shift]
                          exact readReg64_of_envMatches hMatch rfl hLu
                  | gpr idx =>
                      simp only [lookupRegOps] at hI
                      cases hr : arm64RegOrSpLoc? (.gpr idx) with
                      | none => simp [hr] at hI
                      | some loc =>
                          simp only [hr] at hI
                          cases hLu : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap loc with
                          | none => simp [hLu] at hI
                          | some v =>
                              simp only [hLu, Option.some.injEq, Prod.mk.injEq] at hI
                              rcases hI with ⟨rfl, rfl, rfl⟩
                              simp only [wpOps]
                              refine sep_exists_pushed [] ⟨rfl, ?_⟩
                              simp only [List.nil_append, beq_self_eq_true, ↓reduceIte]
                              rw [← hlen2, envGet_append_shift, ← hlen1, envGet_append_shift]
                              exact readReg64_of_envMatches hMatch hr hLu
                refine AtomSep.Entails.trans (hIdxStep _) ?_
                refine AtomSep.sepExists_elim fun p3 => AtomSep.pure_sepConj_elim_left fun ⟨hlen3, hIv3⟩ => ?_
                refine AtomSep.Entails.trans
                  (wpOps_extendIdxOps lm envCtx cfg ab onExit _ ext amount hAmt _ _ hIv3 _) ?_
                refine AtomSep.sepExists_elim fun p4 => AtomSep.pure_sepConj_elim_left fun ⟨hlen4, hEv4⟩ => ?_
                have hBv4 : envGet (p4 ++ (p3 ++ (p2 ++ (p1 ++ env))))
                    ((baseSpOps base bVar).2.2 + ki +
                      (extendIdxOps (if ki == 0 then iVar0 + kb + (baseSpOps base bVar).2.1 else iVar0)
                        ext amount).2.1) =
                    .int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 base) := by
                  rw [← hlen4, envGet_append_shift, ← hlen3, envGet_append_shift]
                  exact hBv2
                simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map_cons, List.map_nil,
                  argAt, Val.asInt, evalBinOp, BinOp.isDiv, Bool.false_eq_true,
                  ↓reduceIte, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                  Option.getD_some, ↓reduceDIte, hBv4, hEv4]
                let eaVal := (AtomSep.MachineRegs.ofState s).readReg64 base +
                  extendVal .W64 ((AtomSep.MachineRegs.ofState s).readReg64 index) ext amount
                have hAssoc : .int .w64 eaVal :: (p4 ++ (p3 ++ (p2 ++ (p1 ++ env)))) =
                    (.int .w64 eaVal :: (p4 ++ p3 ++ p2 ++ p1)) ++ env := by
                  simp [List.append_assoc]
                rw [hAssoc]
                refine sep_exists_pushed
                  (k := fun e => wpOps arm64V4Arch lm envCtx cfg ab onExit res.restOps e k)
                  (.int .w64 eaVal :: (p4 ++ p3 ++ p2 ++ p1))
                  ⟨by simp only [List.length_cons, List.length_append, hlen1, hlen2, hlen3, hlen4, hP]; ac_rfl, ?_, ?_, by simp [AtomSep.evalAddrModePure, hW]⟩
                · rw [hE]; rfl
                · simpa [AtomSep.checkAddrSPAlignedPure, AddrMode.baseReg] using hSpAl
      · simp [hAmt] at hChk

/-! ## 5. `LDXR`, Pair `LDP`/`STP`, and Prologue/Epilogue Soundness -/

private theorem wpWritable_to_uninit (ea : BitVec 64) (n : Nat) :
    wpWritable arm64V4Arch.logic ea n ⊢ AtomSep.bupd (AtomSep.ptsToUninit ea n) := by
  dsimp only [wpWritable, arm64V4Arch]
  refine AtomSep.sepOr_elim (AtomSep.bupd_intro _) ?_
  refine AtomSep.sepExists_elim fun oldBs => AtomSep.pure_sepConj_elim_left fun hlen => ?_
  rw [← hlen]
  exact AtomSep.ptsTo_uninit_of_full ea oldBs

private theorem wpWritable_merge_bupd (ea : BitVec 64) (m n : Nat) (hBound : m + n ≤ 2 ^ 64) :
    (wpWritable arm64V4Arch.logic ea m ∗ wpWritable arm64V4Arch.logic (ea + BitVec.ofNat 64 m) n) ⊢
      AtomSep.bupd (wpWritable arm64V4Arch.logic ea (m + n)) := by
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono (wpWritable_to_uninit ea m) (wpWritable_to_uninit _ n)) ?_
  refine AtomSep.Entails.trans (AtomSep.bupd_frame_r _ _) ?_
  refine AtomSep.Entails.trans (AtomSep.bupd_mono (AtomSep.bupd_frame_l _ _)) ?_
  rw [AtomSep.bupd_trans]
  refine AtomSep.bupd_mono ?_
  rw [← AtomSep.ptsToUninit_add hBound]
  exact AtomSep.sepOr_intro_left _ _

@[expose] public def ldxrRegWidth (sz : MemWidth) : RegWidth :=
  match sz with | .X64 => .W64 | _ => .W32

private theorem execInstPure_ldxr_eq (sz : MemWidth) (acq : Bool) (rn rt : Reg) (u : _root_.Arm64.State) :
    execInstPure (.ldxr sz acq rn rt) u =
      if !checkRegSPAligned u rn then u.setStatus (.Exception "SP alignment fault")
      else
        let ea' := u.readReg64 rn
        if !sz.isAligned ea' then u.setStatus (.Exception "alignment fault")
        else if !u.mem.canRead ea' sz.bytes then u.setStatus (.Exception "permission fault")
        else
          (u.writeReg (ldxrRegWidth sz) rt (u.mem.readSized sz false ea')).advancePC := by
  cases sz <;> rfl

private theorem arm64_step_loadAtm_wp
    (useTpidr : Bool) (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc ea : BitVec 64} {insn : _root_.Arm64.Instr} {sz : MemWidth} {rn rt : Reg}
    {s : _root_.Arm64.State} {dq : AtomSep.Dfrac} {bs : List (BitVec 8)}
    {tr : List (AsmCore.Effect RegWidth)}
    (hExecEq : ∀ u : _root_.Arm64.State, execInstPure insn u = execInstPure (.ldxr sz true rn rt) u)
    (hNotSvc : insn ≠ .system false 0#16)
    (hDitCov : isDitCovered insn = true)
    (hEffEq : ∀ u u' : _root_.Arm64.State,
      checkRegSPAligned u rn = true → u.readReg64 rn = ea → u.mem.canRead ea sz.bytes = true →
      instEffectsBase u u' insn = [.memRead ea sz.bytes])
    (hsp : AtomSep.checkRegSPAlignedPure (AtomSep.MachineRegs.ofState s) rn = true)
    (hea : (AtomSep.MachineRegs.ofState s).readReg64 rn = ea)
    (hal : sz.isAligned ea = true)
    (hlen : bs.length = sz.bytes) :
    let rb' := (AtomSep.MachineRegs.ofState s).writeReg (ldxrRegWidth sz) rt
      (AtomSep.decodeMemSizedPure sz false bs 0)
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits sz.bytes) ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗ AtomSep.ptsTo ea dq bs) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memRead ea sz.bytes]) ∗
          AtomSep.ptsTo ea dq bs) := by
  dsimp only [arm64DecodedAt, arm64StateOwnOpt]
  have hPull :
      (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
        (∃ₛ word : BitVec 32,
          ⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some insn ∧
            (insn = .system false 0#16 → word = AtomSep.svc0InstrWord)⌝ ∗
          AtomSep.codeAt pc (AsmCore.leBytes32 word)) ∗
        (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits sz.bytes) ∗
        (AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
        (arm64L0MachineOpt useTpidr).leakRes lm tr ∗ AtomSep.ptsTo ea dq bs) ⊢
      ∃ₛ word : BitVec 32,
        ⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some insn⌝ ∗
        (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
          (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits sz.bytes) ∗
          AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
          (arm64L0MachineOpt useTpidr).leakRes lm tr ∗ AtomSep.ptsTo ea dq bs) := by
    rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right]
    refine AtomSep.sepExists_elim fun word => ?_
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ word)
    have hPerm :
        (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
          (⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some insn ∧
            (insn = .system false 0#16 → word = AtomSep.svc0InstrWord)⌝ ∗
            AtomSep.codeAt pc (AsmCore.leBytes32 word)) ∗
          (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits sz.bytes) ∗
          (AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
          (arm64L0MachineOpt useTpidr).leakRes lm tr ∗ AtomSep.ptsTo ea dq bs) =
        (⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some insn ∧
            (insn = .system false 0#16 → word = AtomSep.svc0InstrWord)⌝ ∗
          (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
            (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits sz.bytes) ∗
            AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
            (arm64L0MachineOpt useTpidr).leakRes lm tr ∗ AtomSep.ptsTo ea dq bs)) := by sep_perm
    rw [hPerm]
    refine AtomSep.pure_sepConj_elim_left fun ⟨hAl, hDec, _⟩ => ?_
    exact AtomSep.pure_sepConj_intro_left ⟨hAl, hDec⟩ (AtomSep.Entails.refl _)
  have hEval : ∀ (Pdit : Bool → Prop) (hDitImp : ∀ b, Pdit b → lm = .traced → b = true),
      ∀ u : _root_.Arm64.State, u.status = .Running → u.pc = pc →
        AtomSep.MachineRegs.ofState u = AtomSep.MachineRegs.ofState s →
        Pdit u.dit →
        u.mem.canRead ea bs.length = true →
        u.mem.readBytes ea bs.length = bs →
        (∀ (i : Nat) (hi : i < bs.length), u.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
        let u' := execInstPure insn u
        let rb' := (AtomSep.MachineRegs.ofState s).writeReg (ldxrRegWidth sz) rt
          (AtomSep.decodeMemSizedPure sz false bs 0)
        u'.status = .Running ∧
        u'.pc = pc + 4#64 ∧
        AtomSep.MachineRegs.ofState u' = rb' ∧
        (lm = .traced → .pc pc :: instEffects u u' insn = [.pc pc, .memRead ea sz.bytes]) ∧
        u'.mem = u.mem ∧
        u'.tpidrEl0 = u.tpidrEl0 ∧
        u'.brkStart = u.brkStart ∧
        u'.brk = u.brk ∧
        u'.physMemAvail = u.physMemAvail ∧
        u'.fs = u.fs ∧
        u'.trace = u.trace ∧
        u'.sigActions = u.sigActions ∧
        u'.sigAltStack = u.sigAltStack ∧
        u'.sigMask = u.sigMask ∧
        u'.sigPending = u.sigPending ∧
        u'.exclFails = u.exclFails ∧
        u'.dit = u.dit := by
    intro Pdit hDitImp u hRun hPc hRb hDit hCan _ hRead8
    have hSpU : checkRegSPAligned u rn = true := by
      rw [← AtomSep.checkRegSPAlignedPure_ofState, hRb]; exact hsp
    have hEaU : u.readReg64 rn = ea := by
      rw [← AtomSep.MachineRegs.readReg64_ofState, hRb]; exact hea
    have hCanSz : u.mem.canRead ea sz.bytes = true := by rwa [← hlen]
    have hReadVal : u.mem.readSized sz false ea = AtomSep.decodeMemSizedPure sz false bs 0 :=
      AtomSep.mem_readSized_zero u.mem ea bs hRead8 sz false (by omega)
    have hExec : execInstPure insn u =
        (u.writeReg (ldxrRegWidth sz) rt (AtomSep.decodeMemSizedPure sz false bs 0)).advancePC := by
      rw [hExecEq, execInstPure_ldxr_eq]
      simp only [hSpU, hEaU, hal, hCanSz, hReadVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    dsimp only
    rw [hExec]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hRun
    · exact congrArg (· + 4#64) hPc
    · have hAdv : AtomSep.MachineRegs.ofState
          ((u.writeReg (ldxrRegWidth sz) rt (AtomSep.decodeMemSizedPure sz false bs 0)).advancePC) =
          AtomSep.MachineRegs.ofState
            (u.writeReg (ldxrRegWidth sz) rt (AtomSep.decodeMemSizedPure sz false bs 0)) := rfl
      rw [hAdv, AtomSep.MachineRegs.ofState_writeReg, hRb]
    · intro hTr
      have hDitT : u.dit = true := hDitImp u.dit hDit hTr
      have hBase0 := hEffEq u
        ((u.writeReg (ldxrRegWidth sz) rt (AtomSep.decodeMemSizedPure sz false bs 0)).advancePC)
        hSpU hEaU hCanSz
      simp only [instEffects, hDitT, hDitCov, hBase0, Bool.and_self, ↓reduceIte]
    all_goals rfl
  refine AtomSep.Entails.trans hPull ?_
  refine AtomSep.sepExists_elim fun word => AtomSep.pure_sepConj_elim_left fun ⟨hAlign, hDec⟩ => ?_
  cases lm with
  | erased =>
      simp only [arm64ModeCtx, arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased,
        AtomSep.emp_sepConj]
      have hEff : AtomSep.EffStep (fun _ => True) (fun _ => True) id
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.syscallTraceIgnored ∗
            AtomSep.emp ∗ AtomSep.memCreditsUnbounded)
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.syscallTraceIgnored ∗
            AtomSep.emp ∗ AtomSep.memCreditsUnbounded) :=
        AtomSep.EffStep.ofChannels .ignored .ignored .ignored .any .unbounded
      have hStep := AtomSep.Effects.wpAtEff_of_reachesEff
        (AtomSep.ReachesEff.step_mem_read_eff (onExit := onExit) (dq := dq) (bs := bs)
          hAlign hDec hEff (fun u h1 h2 h3 h4 h5 h6 h7 => by
            have := hEval (fun _ => True) (fun _ _ h => by cases h) u h1 h2 h3 h4 h5 h6 h7
            exact ⟨this.1, this.2.1, this.2.2.1, trivial, this.2.2.2.2⟩)
          hNotSvc)
      have hFrame := AtomSep.Entails.trans
        (AtomSep.sepConj_mono hStep (AtomSep.Entails.refl (arm64TpidrOwnOpt useTpidr s.tpidrEl0)))
        (AtomSep.Effects.wpAtEff_frame (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0))
      refine AtomSep.Entails.trans ?_
        (AtomSep.Entails.trans hFrame (AtomSep.Effects.wpAtEff_mono fun pc' => ?_))
      · have hL :
            ((AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.syscallTraceIgnored ∗
              AtomSep.memCreditsUnbounded) ∗ AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
              AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
              AtomSep.ptsTo ea dq bs) =
            ((AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
              (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.syscallTraceIgnored ∗
                AtomSep.emp ∗ AtomSep.memCreditsUnbounded) ∗
              (AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ AtomSep.ptsTo ea dq bs)) ∗
              arm64TpidrOwnOpt useTpidr s.tpidrEl0) := by
          simp only [AtomSep.emp_sepConj]; sep_perm
        rw [hL]; exact AtomSep.Entails.refl _
      · have hLeak : (arm64L0MachineOpt useTpidr).leakRes .erased (tr ++ [.pc pc, .memRead ea sz.bytes]) = AtomSep.emp :=
          arm64L0MachineOpt_leakRes_erased useTpidr _
        rw [hLeak, arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
        simp only [AtomSep.emp_sepConj]
        have hR :
            ((⌜pc' = pc + 4#64⌝ ∗
              ((AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.syscallTraceIgnored ∗
                AtomSep.memCreditsUnbounded) ∗
                (AtomSep.regsOwn ((AtomSep.MachineRegs.ofState s).writeReg
                  (ldxrRegWidth sz) rt (AtomSep.decodeMemSizedPure sz false bs 0)) ∗
                  AtomSep.ptsTo ea dq bs))) ∗
              arm64TpidrOwnOpt useTpidr s.tpidrEl0) =
            ((⌜pc' = pc + 4#64⌝ ∗
              ((AtomSep.regsOwn ((AtomSep.MachineRegs.ofState s).writeReg
                  (ldxrRegWidth sz) rt (AtomSep.decodeMemSizedPure sz false bs 0)) ∗
                arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗ AtomSep.ptsTo ea dq bs)) ∗
              (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.syscallTraceIgnored ∗
                AtomSep.memCreditsUnbounded)) := by sep_perm
        rw [hR]; exact AtomSep.sepConj_elim_left _ _
  | traced =>
      simp only [arm64ModeCtx, arm64L0MachineOpt_ditCtx_traced, arm64L0MachineOpt_leakRes_traced, arm64LeakInv]
      have hPullInv :
          (AtomSep.effectsIgnored ∗ AtomSep.ditOwn .discarded true ∗ AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
            AtomSep.memCredits sz.bytes ∗ AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗
            arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
            (AtomSep.ctTraceOwn tr ∗ ⌜AsmCore.ctTrace? tr = some tr⌝) ∗ AtomSep.ptsTo ea dq bs) =
          (⌜AsmCore.ctTrace? tr = some tr⌝ ∗
            ((AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
              (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗ AtomSep.ditOwn .discarded true ∗
                AtomSep.memCredits sz.bytes) ∗
              (AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ AtomSep.ptsTo ea dq bs)) ∗
              arm64TpidrOwnOpt useTpidr s.tpidrEl0)) := by sep_perm
      rw [hPullInv]
      refine AtomSep.pure_sepConj_elim_left fun hCtTr => ?_
      let ctD : List (AsmCore.Effect RegWidth) := [.pc pc, .memRead ea sz.bytes]
      have hEff : AtomSep.EffStep (fun d => d = ctD) (fun d => d = true) id
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗ AtomSep.ditOwn .discarded true ∗
            AtomSep.memCredits sz.bytes)
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ ctD) ∗ AtomSep.ditOwn .discarded true ∗
            AtomSep.memSpent sz.bytes) :=
        AtomSep.EffStep.ct_spend
          (fun d hd => by subst hd; rfl)
          (fun d hd => by subst hd; rfl)
          (fun d hd => by subst hd; simp [ctD, AsmCore.memAccessBytes])
      have hStep := AtomSep.Effects.wpAtEff_of_reachesEff
        (AtomSep.ReachesEff.step_mem_read_eff (onExit := onExit) (dq := dq) (bs := bs)
          hAlign hDec hEff (fun u h1 h2 h3 h4 h5 h6 h7 => by
            have := hEval (fun d => d = true) (fun _ hb _ => hb) u h1 h2 h3 h4 h5 h6 h7
            exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1 rfl, this.2.2.2.2⟩)
          hNotSvc)
      have hFrame := AtomSep.Entails.trans
        (AtomSep.sepConj_mono hStep (AtomSep.Entails.refl (arm64TpidrOwnOpt useTpidr s.tpidrEl0)))
        (AtomSep.Effects.wpAtEff_frame (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0))
      have hCtPost : AsmCore.ctTrace? (tr ++ ctD) = some (tr ++ ctD) :=
        ctTrace?_append hCtTr rfl
      refine AtomSep.Entails.trans hFrame (AtomSep.Effects.wpAtEff_mono fun pc' => ?_)
      have hLeak : (arm64L0MachineOpt useTpidr).leakRes .traced (tr ++ [.pc pc, .memRead ea sz.bytes]) =
          (AtomSep.ctTraceOwn (tr ++ ctD) ∗ ⌜AsmCore.ctTrace? (tr ++ ctD) = some (tr ++ ctD)⌝) :=
        arm64L0MachineOpt_leakRes_traced useTpidr _
      rw [hLeak, arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
      have hR :
          ((⌜pc' = pc + 4#64⌝ ∗
            ((AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ ctD) ∗ AtomSep.ditOwn .discarded true ∗
              AtomSep.memSpent sz.bytes) ∗
              (AtomSep.regsOwn ((AtomSep.MachineRegs.ofState s).writeReg
                (ldxrRegWidth sz) rt (AtomSep.decodeMemSizedPure sz false bs 0)) ∗
                AtomSep.ptsTo ea dq bs))) ∗
            arm64TpidrOwnOpt useTpidr s.tpidrEl0) =
          ((⌜pc' = pc + 4#64⌝ ∗
            ((AtomSep.regsOwn ((AtomSep.MachineRegs.ofState s).writeReg
                (ldxrRegWidth sz) rt (AtomSep.decodeMemSizedPure sz false bs 0)) ∗
              arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
              AtomSep.ctTraceOwn (tr ++ ctD) ∗ AtomSep.ptsTo ea dq bs)) ∗
            (AtomSep.effectsIgnored ∗ AtomSep.ditOwn .discarded true ∗ AtomSep.memSpent sz.bytes)) := by sep_perm
      rw [hR]
      refine AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _) ?_
      refine AtomSep.pure_sepConj_elim_left fun hPc' => ?_
      refine AtomSep.pure_sepConj_intro_left hPc' ?_
      have hIns :
          ((AtomSep.regsOwn ((AtomSep.MachineRegs.ofState s).writeReg
              (ldxrRegWidth sz) rt (AtomSep.decodeMemSizedPure sz false bs 0)) ∗
            arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
            AtomSep.ctTraceOwn (tr ++ ctD) ∗ AtomSep.ptsTo ea dq bs) ⊢
          (⌜AsmCore.ctTrace? (tr ++ ctD) = some (tr ++ ctD)⌝ ∗
            ((AtomSep.regsOwn ((AtomSep.MachineRegs.ofState s).writeReg
              (ldxrRegWidth sz) rt (AtomSep.decodeMemSizedPure sz false bs 0)) ∗
              arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
              AtomSep.ctTraceOwn (tr ++ ctD) ∗ AtomSep.ptsTo ea dq bs)) :=
        AtomSep.pure_sepConj_intro_left hCtPost (AtomSep.Entails.refl _)
      refine AtomSep.Entails.trans hIns ?_
      have hFin :
          (⌜AsmCore.ctTrace? (tr ++ ctD) = some (tr ++ ctD)⌝ ∗
            ((AtomSep.regsOwn ((AtomSep.MachineRegs.ofState s).writeReg
              (ldxrRegWidth sz) rt (AtomSep.decodeMemSizedPure sz false bs 0)) ∗
              arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
              AtomSep.ctTraceOwn (tr ++ ctD) ∗ AtomSep.ptsTo ea dq bs)) =
          ((AtomSep.regsOwn ((AtomSep.MachineRegs.ofState s).writeReg
              (ldxrRegWidth sz) rt (AtomSep.decodeMemSizedPure sz false bs 0)) ∗
            arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
            (AtomSep.ctTraceOwn (tr ++ ctD) ∗ ⌜AsmCore.ctTrace? (tr ++ ctD) = some (tr ++ ctD)⌝) ∗
            AtomSep.ptsTo ea dq bs) := by sep_perm
      rw [hFin]; exact AtomSep.Entails.refl _

private theorem entails_of_eq {P Q : AtomSep.SepProp} (h : P = Q) : P ⊢ Q :=
  h ▸ AtomSep.Entails.refl P

/-- Map `(acq, rel)` booleans from AArch64 LSE atomic instructions to V4 `AtomOrd`. -/
@[expose] public def acqRelToAtomOrd (acq rel : Bool) : AtomOrd :=
  match acq, rel with
  | true, true => .acqRel
  | true, false => .acquire
  | false, true => .release
  | false, false => .relaxed

/-- Map an AArch64 LSE `AtomicOp` to the corresponding V4 `RmwOp` (`CLR` lowers to bitwise NOT
    followed by `RmwOp.and`). -/
@[expose] public def atomicOpToRmwOp : AtomicOp → RmwOp
  | .ADD => .add
  | .CLR => .and
  | .EOR => .xor
  | .SET => .or
  | .SMAX => .smax
  | .SMIN => .smin
  | .UMAX => .umax
  | .UMIN => .umin
  | .SWP => .xchg

private theorem execInstPure_ldar_eq (sz : MemWidth) (rn rt : Reg) (u : _root_.Arm64.State) :
    execInstPure (.ldarStlr sz true rn rt) u =
      if !checkRegSPAligned u rn then u.setStatus (.Exception "SP alignment fault")
      else
        let ea' := u.readReg64 rn
        if !sz.isAligned ea' then u.setStatus (.Exception "alignment fault")
        else if !u.mem.canRead ea' sz.bytes then u.setStatus (.Exception "permission fault")
        else
          (u.writeReg (ldxrRegWidth sz) rt (u.mem.readSized sz false ea')).advancePC := by
  cases sz <;> rfl

private theorem execInstPure_stlr_eq (sz : MemWidth) (rn rt : Reg) (u : _root_.Arm64.State) :
    execInstPure (.ldarStlr sz false rn rt) u =
      if !checkRegSPAligned u rn then u.setStatus (.Exception "SP alignment fault")
      else
        let ea' := u.readReg64 rn
        if !sz.isAligned ea' then u.setStatus (.Exception "alignment fault")
        else if !u.mem.canWrite ea' sz.bytes then u.setStatus (.Exception "permission fault")
        else
          (u.setMem (u.mem.writeSized sz ea' (u.readReg64 rt))).advancePC := by
  cases sz <;> rfl

private theorem arm64_step_stlr_wp
    (useTpidr : Bool) (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc ea : BitVec 64} {sz : MemWidth} {rn rt : Reg}
    {s : _root_.Arm64.State} {newBs : List (BitVec 8)}
    {tr : List (AsmCore.Effect RegWidth)}
    (hsp : AtomSep.checkRegSPAlignedPure (AtomSep.MachineRegs.ofState s) rn = true)
    (hea : (AtomSep.MachineRegs.ofState s).readReg64 rn = ea)
    (hal : sz.isAligned ea = true)
    (hlen : newBs.length = sz.bytes)
    (hwrite : ∀ m : AsmCore.Memory,
      m.writeSized sz ea ((AtomSep.MachineRegs.ofState s).readReg64 rt) = m.writeBytes ea newBs) :
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.ldarStlr sz false rn rt) ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits sz.bytes) ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗ wpWritable arm64V4Arch.logic ea sz.bytes) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
        (arm64StateOwnOpt useTpidr s ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memWrite ea sz.bytes]) ∗
          AtomSep.ptsTo ea .full newBs) := by
  let mc : AtomSep.SepProp := match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits sz.bytes
  change (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.ldarStlr sz false rn rt) ∗
    mc ∗ arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗ wpWritable arm64V4Arch.logic ea sz.bytes) ⊢ _
  dsimp only [arm64DecodedAt, arm64StateOwnOpt, wpWritable]
  change (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ _ ∗ mc ∗ _ ∗ _ ∗
    (AtomSep.ptsToUninit ea sz.bytes ∨ₛ
      ∃ₛ oldBs : List (BitVec 8), ⌜oldBs.length = sz.bytes⌝ ∗ AtomSep.ptsTo ea .full oldBs)) ⊢ _
  have hEval : ∀ (Pdit : Bool → Prop) (hDitImp : ∀ b, Pdit b → lm = .traced → b = true),
      ∀ u : _root_.Arm64.State, u.status = .Running → u.pc = pc →
        AtomSep.MachineRegs.ofState u = AtomSep.MachineRegs.ofState s →
        Pdit u.dit →
        u.mem.canWrite ea newBs.length = true →
        let u' := execInstPure (.ldarStlr sz false rn rt) u
        u'.status = .Running ∧
        u'.pc = pc + 4#64 ∧
        AtomSep.MachineRegs.ofState u' = AtomSep.MachineRegs.ofState s ∧
        (lm = .traced → .pc pc :: instEffects u u' (.ldarStlr sz false rn rt) = [.pc pc, .memWrite ea sz.bytes]) ∧
        u'.mem = u.mem.writeBytes ea newBs ∧
        u'.tpidrEl0 = u.tpidrEl0 ∧
        u'.brkStart = u.brkStart ∧
        u'.brk = u.brk ∧
        u'.physMemAvail = u.physMemAvail ∧
        u'.fs = u.fs ∧
        u'.trace = u.trace ∧
        u'.sigActions = u.sigActions ∧
        u'.sigAltStack = u.sigAltStack ∧
        u'.sigMask = u.sigMask ∧
        u'.sigPending = u.sigPending ∧
        u'.exclFails = u.exclFails ∧
        u'.dit = u.dit := by
    intro Pdit hDitImp u hRun hPc hRb hDit hCan
    have hSpU : checkRegSPAligned u rn = true := by
      rw [← AtomSep.checkRegSPAlignedPure_ofState, hRb]; exact hsp
    have hEaU : u.readReg64 rn = ea := by
      rw [← AtomSep.MachineRegs.readReg64_ofState, hRb]; exact hea
    have hRtU : u.readReg64 rt = (AtomSep.MachineRegs.ofState s).readReg64 rt := by
      rw [← AtomSep.MachineRegs.readReg64_ofState, hRb]
    have hCanSz : u.mem.canWrite ea sz.bytes = true := by rwa [← hlen]
    have hExec : execInstPure (.ldarStlr sz false rn rt) u =
        (u.setMem (u.mem.writeBytes ea newBs)).advancePC := by
      rw [execInstPure_stlr_eq]
      simp only [hSpU, hEaU, hal, hCanSz, hRtU, hwrite, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    dsimp only
    rw [hExec]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hRun
    · exact congrArg (· + 4#64) hPc
    · simpa [AtomSep.MachineRegs.ofState_advancePC, AtomSep.MachineRegs.ofState_setMem] using hRb
    · intro hTr
      have hDitT : u.dit = true := hDitImp u.dit hDit hTr
      have hCov : isDitCovered (.ldarStlr sz false rn rt) = true := rfl
      have hBase0 : instEffectsBase u
          ((u.setMem (u.mem.writeBytes ea newBs)).advancePC) (.ldarStlr sz false rn rt) =
          (if !checkRegSPAligned u rn then []
          else let ea' := u.readReg64 rn
            if !sz.isAligned ea' then []
            else if u.mem.canWrite ea' sz.bytes then [.memWrite ea' sz.bytes] else []) := rfl
      simp only [instEffects, hDitT, hCov, hBase0, hSpU, hEaU, hal, hCanSz,
        Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    all_goals rfl
  refine AtomSep.Entails.trans (entails_of_eq (Q :=
    (∃ₛ word : BitVec 32,
      ⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some (.ldarStlr sz false rn rt) ∧
        (Instr.ldarStlr sz false rn rt = .system false 0#16 → word = AtomSep.svc0InstrWord)⌝ ∗
      AtomSep.codeAt pc (AsmCore.leBytes32 word)) ∗
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ mc ∗
      AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
      (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
      (AtomSep.ptsToUninit ea sz.bytes ∨ₛ
        ∃ₛ oldBs : List (BitVec 8), ⌜oldBs.length = sz.bytes⌝ ∗ AtomSep.ptsTo ea .full oldBs))) (by sep_perm)) ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun word => ?_
  refine AtomSep.Entails.trans (entails_of_eq (Q :=
    ⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some (.ldarStlr sz false rn rt) ∧
      (Instr.ldarStlr sz false rn rt = .system false 0#16 → word = AtomSep.svc0InstrWord)⌝ ∗
    ((AtomSep.ptsToUninit ea sz.bytes ∨ₛ
      ∃ₛ oldBs : List (BitVec 8), ⌜oldBs.length = sz.bytes⌝ ∗ AtomSep.ptsTo ea .full oldBs) ∗
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗ mc ∗
      AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
      (arm64L0MachineOpt useTpidr).leakRes lm tr))) (by sep_perm)) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨hAlign, hDec, _⟩ => ?_
  rw [AtomSep.sepOr_sepConj_left]
  refine AtomSep.sepOr_elim ?_ ?_
  · cases lm with
    | erased =>
        simp only [mc, arm64ModeCtx, arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased,
          AtomSep.emp_sepConj]
        have hEff : AtomSep.EffStep (fun _ => True) (fun _ => True) id
            (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.syscallTraceIgnored ∗
              AtomSep.emp ∗ AtomSep.memCreditsUnbounded)
            (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.syscallTraceIgnored ∗
              AtomSep.emp ∗ AtomSep.memCreditsUnbounded) :=
          AtomSep.EffStep.ofChannels .ignored .ignored .ignored .any .unbounded
        have hStep := AtomSep.Effects.wpAtEff_of_reachesEff
          (AtomSep.ReachesEff.step_mem_write_uninit_eff (onExit := onExit) (newBs := newBs)
            hAlign hDec hEff (fun u h1 h2 h3 h4 h5 => by
              have := hEval (fun _ => True) (fun _ _ h => by cases h) u h1 h2 h3 h4 h5
              exact ⟨this.1, this.2.1, this.2.2.1, trivial, this.2.2.2.2⟩))
        rw [hlen] at hStep
        have hFrame := AtomSep.Entails.trans
          (AtomSep.sepConj_mono hStep (AtomSep.Entails.refl (arm64TpidrOwnOpt useTpidr s.tpidrEl0)))
          (AtomSep.Effects.wpAtEff_frame (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0))
        refine AtomSep.Entails.trans (entails_of_eq (by simp only [AtomSep.emp_sepConj]; sep_perm))
          (AtomSep.Entails.trans hFrame (AtomSep.Effects.wpAtEff_mono fun pc' => ?_))
        change _ ⊢ (⌜pc' = pc + 4#64⌝ ∗ _)
        have hLeak : (arm64L0MachineOpt useTpidr).leakRes .erased (tr ++ [.pc pc, .memWrite ea sz.bytes]) = AtomSep.emp :=
          arm64L0MachineOpt_leakRes_erased useTpidr _
        rw [hLeak]
        simp only [AtomSep.emp_sepConj]
        refine AtomSep.Entails.trans (entails_of_eq (Q :=
          (⌜pc' = pc + 4#64⌝ ∗
            ((AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
              AtomSep.ptsTo ea .full newBs)) ∗
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.syscallTraceIgnored ∗
            AtomSep.memCreditsUnbounded)) (by sep_perm)) (AtomSep.sepConj_elim_left _ _)
    | traced =>
        simp only [mc, arm64ModeCtx, arm64L0MachineOpt_ditCtx_traced, arm64L0MachineOpt_leakRes_traced, arm64LeakInv]
        refine AtomSep.Entails.trans (entails_of_eq (Q :=
          ⌜AsmCore.ctTrace? tr = some tr⌝ ∗
          ((AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
            (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗ AtomSep.ditOwn .discarded true ∗
              AtomSep.memCredits sz.bytes) ∗
            (AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ AtomSep.ptsToUninit ea sz.bytes)) ∗
            arm64TpidrOwnOpt useTpidr s.tpidrEl0)) (by sep_perm)) ?_
        refine AtomSep.pure_sepConj_elim_left fun hCtTr => ?_
        let ctD : List (AsmCore.Effect RegWidth) := [.pc pc, .memWrite ea sz.bytes]
        have hEff : AtomSep.EffStep (fun d => d = ctD) (fun d => d = true) id
            (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗ AtomSep.ditOwn .discarded true ∗
              AtomSep.memCredits sz.bytes)
            (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ ctD) ∗ AtomSep.ditOwn .discarded true ∗
              AtomSep.memSpent sz.bytes) :=
          AtomSep.EffStep.ct_spend
            (fun d hd => by subst hd; rfl)
            (fun d hd => by subst hd; rfl)
            (fun d hd => by subst hd; simp [ctD, AsmCore.memAccessBytes])
        have hStep := AtomSep.Effects.wpAtEff_of_reachesEff
          (AtomSep.ReachesEff.step_mem_write_uninit_eff (onExit := onExit) (newBs := newBs)
            hAlign hDec hEff (fun u h1 h2 h3 h4 h5 => by
              have := hEval (fun d => d = true) (fun _ hb _ => hb) u h1 h2 h3 h4 h5
              exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1 rfl, this.2.2.2.2⟩))
        rw [hlen] at hStep
        have hFrame := AtomSep.Entails.trans
          (AtomSep.sepConj_mono hStep (AtomSep.Entails.refl (arm64TpidrOwnOpt useTpidr s.tpidrEl0)))
          (AtomSep.Effects.wpAtEff_frame (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0))
        have hCtPost : AsmCore.ctTrace? (tr ++ ctD) = some (tr ++ ctD) :=
          ctTrace?_append hCtTr rfl
        refine AtomSep.Entails.trans hFrame (AtomSep.Effects.wpAtEff_mono fun pc' => ?_)
        change _ ⊢ (⌜pc' = pc + 4#64⌝ ∗ _)
        have hLeak : (arm64L0MachineOpt useTpidr).leakRes .traced (tr ++ [.pc pc, .memWrite ea sz.bytes]) =
            (AtomSep.ctTraceOwn (tr ++ ctD) ∗ ⌜AsmCore.ctTrace? (tr ++ ctD) = some (tr ++ ctD)⌝) :=
          arm64L0MachineOpt_leakRes_traced useTpidr _
        rw [hLeak]
        refine AtomSep.Entails.trans (entails_of_eq (Q :=
          (⌜pc' = pc + 4#64⌝ ∗
            ((AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
              AtomSep.ctTraceOwn (tr ++ ctD) ∗ AtomSep.ptsTo ea .full newBs)) ∗
          (AtomSep.effectsIgnored ∗ AtomSep.ditOwn .discarded true ∗ AtomSep.memSpent sz.bytes)) (by sep_perm)) ?_
        refine AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _) ?_
        refine AtomSep.pure_sepConj_elim_left fun hPc' => AtomSep.pure_sepConj_intro_left hPc' ?_
        refine AtomSep.Entails.trans (AtomSep.pure_sepConj_intro_left hCtPost (AtomSep.Entails.refl _)) ?_
        exact entails_of_eq (by sep_perm)
  · rw [AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun oldBs => ?_
    refine AtomSep.Entails.trans (entails_of_eq (Q :=
      ⌜oldBs.length = sz.bytes⌝ ∗
      (AtomSep.ptsTo ea .full oldBs ∗
        arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗ mc ∗
        AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
        (arm64L0MachineOpt useTpidr).leakRes lm tr)) (by sep_perm)) ?_
    refine AtomSep.pure_sepConj_elim_left fun hOldLen => ?_
    have hEqLen : oldBs.length = newBs.length := by omega
    cases lm with
    | erased =>
        simp only [mc, arm64ModeCtx, arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased,
          AtomSep.emp_sepConj]
        have hEff : AtomSep.EffStep (fun _ => True) (fun _ => True) id
            (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.syscallTraceIgnored ∗
              AtomSep.emp ∗ AtomSep.memCreditsUnbounded)
            (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.syscallTraceIgnored ∗
              AtomSep.emp ∗ AtomSep.memCreditsUnbounded) :=
          AtomSep.EffStep.ofChannels .ignored .ignored .ignored .any .unbounded
        have hStep := AtomSep.Effects.wpAtEff_of_reachesEff
          (AtomSep.ReachesEff.step_mem_write_eff (onExit := onExit) (oldBs := oldBs) (newBs := newBs)
            hAlign hDec hEqLen hEff (fun u h1 h2 h3 h4 h5 => by
              have := hEval (fun _ => True) (fun _ _ h => by cases h) u h1 h2 h3 h4 h5
              exact ⟨this.1, this.2.1, this.2.2.1, trivial, this.2.2.2.2⟩))
        have hFrame := AtomSep.Entails.trans
          (AtomSep.sepConj_mono hStep (AtomSep.Entails.refl (arm64TpidrOwnOpt useTpidr s.tpidrEl0)))
          (AtomSep.Effects.wpAtEff_frame (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0))
        refine AtomSep.Entails.trans (entails_of_eq (by simp only [AtomSep.emp_sepConj]; sep_perm))
          (AtomSep.Entails.trans hFrame (AtomSep.Effects.wpAtEff_mono fun pc' => ?_))
        change _ ⊢ (⌜pc' = pc + 4#64⌝ ∗ _)
        have hLeak : (arm64L0MachineOpt useTpidr).leakRes .erased (tr ++ [.pc pc, .memWrite ea sz.bytes]) = AtomSep.emp :=
          arm64L0MachineOpt_leakRes_erased useTpidr _
        rw [hLeak]
        simp only [AtomSep.emp_sepConj]
        refine AtomSep.Entails.trans (entails_of_eq (Q :=
          (⌜pc' = pc + 4#64⌝ ∗
            ((AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
              AtomSep.ptsTo ea .full newBs)) ∗
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.syscallTraceIgnored ∗
            AtomSep.memCreditsUnbounded)) (by sep_perm)) (AtomSep.sepConj_elim_left _ _)
    | traced =>
        simp only [mc, arm64ModeCtx, arm64L0MachineOpt_ditCtx_traced, arm64L0MachineOpt_leakRes_traced, arm64LeakInv]
        refine AtomSep.Entails.trans (entails_of_eq (Q :=
          ⌜AsmCore.ctTrace? tr = some tr⌝ ∗
          ((AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
            (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗ AtomSep.ditOwn .discarded true ∗
              AtomSep.memCredits sz.bytes) ∗
            (AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ AtomSep.ptsTo ea .full oldBs)) ∗
            arm64TpidrOwnOpt useTpidr s.tpidrEl0)) (by sep_perm)) ?_
        refine AtomSep.pure_sepConj_elim_left fun hCtTr => ?_
        let ctD : List (AsmCore.Effect RegWidth) := [.pc pc, .memWrite ea sz.bytes]
        have hEff : AtomSep.EffStep (fun d => d = ctD) (fun d => d = true) id
            (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗ AtomSep.ditOwn .discarded true ∗
              AtomSep.memCredits sz.bytes)
            (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ ctD) ∗ AtomSep.ditOwn .discarded true ∗
              AtomSep.memSpent sz.bytes) :=
          AtomSep.EffStep.ct_spend
            (fun d hd => by subst hd; rfl)
            (fun d hd => by subst hd; rfl)
            (fun d hd => by subst hd; simp [ctD, AsmCore.memAccessBytes])
        have hStep := AtomSep.Effects.wpAtEff_of_reachesEff
          (AtomSep.ReachesEff.step_mem_write_eff (onExit := onExit) (oldBs := oldBs) (newBs := newBs)
            hAlign hDec hEqLen hEff (fun u h1 h2 h3 h4 h5 => by
              have := hEval (fun d => d = true) (fun _ hb _ => hb) u h1 h2 h3 h4 h5
              exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1 rfl, this.2.2.2.2⟩))
        have hFrame := AtomSep.Entails.trans
          (AtomSep.sepConj_mono hStep (AtomSep.Entails.refl (arm64TpidrOwnOpt useTpidr s.tpidrEl0)))
          (AtomSep.Effects.wpAtEff_frame (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0))
        have hCtPost : AsmCore.ctTrace? (tr ++ ctD) = some (tr ++ ctD) :=
          ctTrace?_append hCtTr rfl
        refine AtomSep.Entails.trans hFrame (AtomSep.Effects.wpAtEff_mono fun pc' => ?_)
        change _ ⊢ (⌜pc' = pc + 4#64⌝ ∗ _)
        have hLeak : (arm64L0MachineOpt useTpidr).leakRes .traced (tr ++ [.pc pc, .memWrite ea sz.bytes]) =
            (AtomSep.ctTraceOwn (tr ++ ctD) ∗ ⌜AsmCore.ctTrace? (tr ++ ctD) = some (tr ++ ctD)⌝) :=
          arm64L0MachineOpt_leakRes_traced useTpidr _
        rw [hLeak]
        refine AtomSep.Entails.trans (entails_of_eq (Q :=
          (⌜pc' = pc + 4#64⌝ ∗
            ((AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
              AtomSep.ctTraceOwn (tr ++ ctD) ∗ AtomSep.ptsTo ea .full newBs)) ∗
          (AtomSep.effectsIgnored ∗ AtomSep.ditOwn .discarded true ∗ AtomSep.memSpent sz.bytes)) (by sep_perm)) ?_
        refine AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _) ?_
        refine AtomSep.pure_sepConj_elim_left fun hPc' => AtomSep.pure_sepConj_intro_left hPc' ?_
        refine AtomSep.Entails.trans (AtomSep.pure_sepConj_intro_left hCtPost (AtomSep.Entails.refl _)) ?_
        exact entails_of_eq (by sep_perm)

private theorem arm64_step_rmw_erased_wp
    (useTpidr : Bool)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc ea : BitVec 64} {insn : _root_.Arm64.Instr} {width : Nat}
    {s : _root_.Arm64.State} {rb' : AtomSep.MachineRegs}
    {oldBs newBs : List (BitVec 8)} {tr : List (AsmCore.Effect RegWidth)}
    (hal : AtomSep.checkAtomicAligned insn (AtomSep.MachineRegs.ofState s) = true)
    (had : AtomSep.evalMemRmwAddr? insn (AtomSep.MachineRegs.ofState s) = some (ea, width))
    (hlen : oldBs.length = width)
    (hfin : AtomSep.evalMemRmwFinish? pc insn (AtomSep.MachineRegs.ofState s) oldBs =
      some (newBs, pc + 4#64, rb'))
    (hdit : ∀ u : _root_.Arm64.State, (execInstPure insn u).dit = u.dit)
    (h_not_svc : insn ≠ .system false 0#16) :
    (arm64ModeCtx .erased ∗ (arm64L0MachineOpt useTpidr).ditCtx .erased ∗ arm64DecodedAt pc insn ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes .erased tr ∗ AtomSep.ptsTo ea .full oldBs) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes .erased tr ∗ AtomSep.ptsTo ea .full newBs) := by
  have hLenEq : oldBs.length = newBs.length :=
    (AtomSep.evalMemRmw_length_and_pc had hlen hfin).1
  dsimp only [arm64DecodedAt, arm64StateOwnOpt]
  refine AtomSep.Entails.trans (entails_of_eq (Q :=
    (∃ₛ word : BitVec 32,
      ⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some insn ∧
        (insn = .system false 0#16 → word = AtomSep.svc0InstrWord)⌝ ∗
      AtomSep.codeAt pc (AsmCore.leBytes32 word)) ∗
    (arm64ModeCtx .erased ∗ (arm64L0MachineOpt useTpidr).ditCtx .erased ∗
      AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
      (arm64L0MachineOpt useTpidr).leakRes .erased tr ∗ AtomSep.ptsTo ea .full oldBs)) (by sep_perm)) ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun word => ?_
  refine AtomSep.Entails.trans (entails_of_eq (Q :=
    ⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some insn ∧
      (insn = .system false 0#16 → word = AtomSep.svc0InstrWord)⌝ ∗
    (arm64ModeCtx .erased ∗ (arm64L0MachineOpt useTpidr).ditCtx .erased ∗ AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
      AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
      (arm64L0MachineOpt useTpidr).leakRes .erased tr ∗ AtomSep.ptsTo ea .full oldBs)) (by sep_perm)) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨hAlign, hDec, _⟩ => ?_
  simp only [arm64ModeCtx, arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased,
    AtomSep.emp_sepConj]
  have hEff : AtomSep.EffStep (fun _ => True) (fun _ => True) id
      (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.syscallTraceIgnored ∗
        AtomSep.emp ∗ AtomSep.memCreditsUnbounded)
      (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.syscallTraceIgnored ∗
        AtomSep.emp ∗ AtomSep.memCreditsUnbounded) :=
    AtomSep.EffStep.ofChannels .ignored .ignored .ignored .any .unbounded
  have hEval := AtomSep.evalMemRmw_sound hal had hlen hfin
  have hStep := AtomSep.Effects.wpAtEff_of_reachesEff
    (AtomSep.ReachesEff.step_mem_rmw_ptsTo_eff (onExit := onExit) (oldBs := oldBs) (newBs := newBs)
      hAlign hDec hLenEq hEff
      (fun u h1 h2 h3 _ h4 h5 h6 => by
        have h := hEval u h1 h2 h3 h4 h5 h6
        exact ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
          h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hdit u⟩)
      h_not_svc)
  have hFrame := AtomSep.Entails.trans
    (AtomSep.sepConj_mono hStep (AtomSep.Entails.refl (arm64TpidrOwnOpt useTpidr s.tpidrEl0)))
    (AtomSep.Effects.wpAtEff_frame (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0))
  refine AtomSep.Entails.trans (entails_of_eq (by simp only [AtomSep.emp_sepConj]; sep_perm))
    (AtomSep.Entails.trans hFrame (AtomSep.Effects.wpAtEff_mono fun pc' => ?_))
  change _ ⊢ (⌜pc' = pc + 4#64⌝ ∗ _)
  rw [arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
  simp only [AtomSep.emp_sepConj]
  refine AtomSep.Entails.trans (entails_of_eq (Q :=
    (⌜pc' = pc + 4#64⌝ ∗
      ((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
        AtomSep.ptsTo ea .full newBs)) ∗
    (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.syscallTraceIgnored ∗
      AtomSep.memCreditsUnbounded)) (by sep_perm)) (AtomSep.sepConj_elim_left _ _)

public section

/-- Parameterized 64-bit `LDP Xt1, Xt2, addr` single-step WP splitting/combining two consecutive
    8-byte `ptsTo` slices via `AtomSep.ptsTo_append` (both `.erased` and `.traced`). -/
public theorem arm64_ldp64_pair_wp_opt
    (useTpidr : Bool) (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc ea : BitVec 64} {rt1 rt2 : Reg} {addr : AddrMode}
    {s : _root_.Arm64.State} {dq : AtomSep.Dfrac}
    {bs1 bs2 : List (BitVec 8)} {tr : List (AsmCore.Effect RegWidth)}
    (hsp : AtomSep.checkAddrSPAlignedPure (AtomSep.MachineRegs.ofState s) addr = true)
    (hea : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 = ea)
    (hlen1 : bs1.length = 8) (hlen2 : bs2.length = 8) :
    let rb := AtomSep.MachineRegs.ofState s
    let rb1 := AtomSep.applyAddrWritebackPure rb (AtomSep.evalAddrModePure rb addr).2
    let v1 := AsmCore.word64OfBytesLE bs1 0
    let v2 := AsmCore.word64OfBytesLE bs2 0
    let rb' := (rb1.writeReg .W64 rt1 v1).writeReg .W64 rt2 v2
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.ldp .W64 false rt1 rt2 addr) ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 16) ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
      AtomSep.ptsTo ea dq bs1 ∗ AtomSep.ptsTo (ea + 8#64) dq bs2) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memRead ea 8, .memRead (ea + 8#64) 8]) ∗
          AtomSep.ptsTo ea dq bs1 ∗ AtomSep.ptsTo (ea + 8#64) dq bs2) := by
  dsimp only
  rcases hAddr : AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr with ⟨ea0, wb0⟩
  simp only [hAddr] at hea
  subst hea
  have hBound : bs1.length + bs2.length ≤ 2 ^ 64 := by omega
  have hApp : AtomSep.ptsTo ea0 dq (bs1 ++ bs2) =
      (AtomSep.ptsTo ea0 dq bs1 ∗ AtomSep.ptsTo (ea0 + 8#64) dq bs2) := by
    simpa [hlen1] using AtomSep.ptsTo_append (addr := ea0) (dq := dq) (bs1 := bs1) (bs2 := bs2) hBound
  have hbs1 : bs1 = AsmCore.leBytes64 (AsmCore.word64OfBytesLE bs1 0) := by
    have h1 := (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs1) (off := 0) (by omega)).symm
    simpa [← hlen1] using h1
  have hW1 : AsmCore.word64OfBytesLE (bs1 ++ bs2) 0 = AsmCore.word64OfBytesLE bs1 0 := by
    rw [hbs1]; rfl
  have hW2 : AsmCore.word64OfBytesLE (bs1 ++ bs2) 8 = AsmCore.word64OfBytesLE bs2 0 := by
    rw [hbs1]; exact AtomSep.word64OfBytesLE_append_leBytes64_eight _ bs2
  let rb := AtomSep.MachineRegs.ofState s
  let rb' := ((AtomSep.applyAddrWritebackPure rb wb0).writeReg .W64 rt1 (AsmCore.word64OfBytesLE bs1 0)).writeReg
    .W64 rt2 (AsmCore.word64OfBytesLE bs2 0)
  have hStep := arm64_step_mem_read_wp_opt useTpidr lm (onExit := onExit) (pc := pc) (nextPc := pc + 4#64)
    (ea := ea0) (insn := .ldp .W64 false rt1 rt2 addr) (s := s) (rb' := rb') (dq := dq) (width := 16)
    (bs := bs1 ++ bs2) (tr := tr) (effs := [.memRead ea0 8, .memRead (ea0 + 8#64) 8])
    (by simpa [AtomSep.checkMemSPAligned] using hsp)
    (by dsimp only [AtomSep.evalMemReadAddr?]; rw [hAddr]; rfl)
    (by simp [hlen1, hlen2])
    (by
      dsimp only [AtomSep.evalMemReadFinish?]
      rw [hAddr]
      simp only [MemWidth.bytes, AtomSep.decodeMemSizedPure, Bool.false_eq_true, ↓reduceIte]
      rw [hW1, hW2])
    (by dsimp only [AtomSep.Effects.evalMemReadEff?]; rw [hAddr]; rfl)
    rfl rfl
  refine AtomSep.Entails.trans ?_
    (AtomSep.Entails.trans hStep ((arm64L0MachineOpt useTpidr).wpAtEffAt_conseq (AtomSep.Entails.refl _) (AtomSep.Entails.refl _) ?_))
  · refine AtomSep.sepConj_mono (AtomSep.Entails.refl _)
      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
        (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
          (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
            (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _) ?_)))))
    rw [hApp]; exact AtomSep.Entails.refl _
  · refine AtomSep.sepConj_mono (AtomSep.Entails.refl _)
      (AtomSep.sepConj_mono (AtomSep.Entails.refl _) ?_)
    rw [hApp]; exact AtomSep.Entails.refl _

/-- General 64-bit `LDP Xt1, Xt2, addr` single-step WP splitting/combining two consecutive 8-byte
    `ptsTo` slices via `AtomSep.ptsTo_append` (both `.erased` and `.traced`). -/
public theorem arm64_ldp64_pair_wp
    (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc ea : BitVec 64} {rt1 rt2 : Reg} {addr : AddrMode}
    {s : _root_.Arm64.State} {dq : AtomSep.Dfrac}
    {bs1 bs2 : List (BitVec 8)} {tr : List (AsmCore.Effect RegWidth)}
    (hsp : AtomSep.checkAddrSPAlignedPure (AtomSep.MachineRegs.ofState s) addr = true)
    (hea : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 = ea)
    (hlen1 : bs1.length = 8) (hlen2 : bs2.length = 8) :
    let rb := AtomSep.MachineRegs.ofState s
    let rb1 := AtomSep.applyAddrWritebackPure rb (AtomSep.evalAddrModePure rb addr).2
    let v1 := AsmCore.word64OfBytesLE bs1 0
    let v2 := AsmCore.word64OfBytesLE bs2 0
    let rb' := (rb1.writeReg .W64 rt1 v1).writeReg .W64 rt2 v2
    (arm64ModeCtx lm ∗ arm64L0Machine.ditCtx lm ∗ arm64DecodedAt pc (.ldp .W64 false rt1 rt2 addr) ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 16) ∗
      arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr ∗
      AtomSep.ptsTo ea dq bs1 ∗ AtomSep.ptsTo (ea + 8#64) dq bs2) ⊢
      arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
        (arm64StateOwn (arm64ApplyRegs rb' s) ∗
          arm64L0Machine.leakRes lm (tr ++ [.pc pc, .memRead ea 8, .memRead (ea + 8#64) 8]) ∗
          AtomSep.ptsTo ea dq bs1 ∗ AtomSep.ptsTo (ea + 8#64) dq bs2) :=
  arm64_ldp64_pair_wp_opt true lm hsp hea hlen1 hlen2

/-- Parameterized 64-bit `STP Xt1, Xt2, addr` single-step WP merging two consecutive 8-byte
    `wpWritable` resources via `bupd` and splitting the updated 16-byte `ptsTo` back via
    `AtomSep.ptsTo_append` (both `.erased` and `.traced`). -/
public theorem arm64_stp64_pair_wp_opt
    (useTpidr : Bool) (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc ea : BitVec 64} {rt1 rt2 : Reg} {addr : AddrMode}
    {s : _root_.Arm64.State} {tr : List (AsmCore.Effect RegWidth)}
    (hsp : AtomSep.checkAddrSPAlignedPure (AtomSep.MachineRegs.ofState s) addr = true)
    (hea : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 = ea) :
    let rb := AtomSep.MachineRegs.ofState s
    let rb' := AtomSep.applyAddrWritebackPure rb (AtomSep.evalAddrModePure rb addr).2
    let bs1 := AsmCore.leBytes64 (rb.readReg64 rt1)
    let bs2 := AsmCore.leBytes64 (rb.readReg64 rt2)
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.stp .W64 rt1 rt2 addr) ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 16) ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
      wpWritable arm64V4Arch.logic ea 8 ∗ wpWritable arm64V4Arch.logic (ea + 8#64) 8) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memWrite ea 8, .memWrite (ea + 8#64) 8]) ∗
          AtomSep.ptsTo ea .full bs1 ∗ AtomSep.ptsTo (ea + 8#64) .full bs2) := by
  dsimp only
  rcases hAddr : AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr with ⟨ea0, wb0⟩
  simp only [hAddr] at hea
  subst hea
  let rb := AtomSep.MachineRegs.ofState s
  let bs1 := AsmCore.leBytes64 (rb.readReg64 rt1)
  let bs2 := AsmCore.leBytes64 (rb.readReg64 rt2)
  have hlen1 : bs1.length = 8 := by simp [bs1, AsmCore.leBytes64]
  have hlen2 : bs2.length = 8 := by simp [bs2, AsmCore.leBytes64]
  have hMerge :
      (wpWritable arm64V4Arch.logic ea0 8 ∗ wpWritable arm64V4Arch.logic (ea0 + 8#64) 8) ⊢
        AtomSep.bupd (wpWritable arm64V4Arch.logic ea0 16) :=
    wpWritable_merge_bupd ea0 8 8 (by decide)
  let mc : AtomSep.SepProp := match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 16
  let prefixP : AtomSep.SepProp :=
    arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.stp .W64 rt1 rt2 addr) ∗
      mc ∗ arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr
  have hPre :
      (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.stp .W64 rt1 rt2 addr) ∗
        mc ∗ arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
        wpWritable arm64V4Arch.logic ea0 8 ∗ wpWritable arm64V4Arch.logic (ea0 + 8#64) 8) ⊢
      AtomSep.bupd
        (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.stp .W64 rt1 rt2 addr) ∗
          mc ∗ arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗ wpWritable arm64V4Arch.logic ea0 16) := by
    have hAssoc :
        (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.stp .W64 rt1 rt2 addr) ∗
          mc ∗ arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
          wpWritable arm64V4Arch.logic ea0 8 ∗ wpWritable arm64V4Arch.logic (ea0 + 8#64) 8) =
        (prefixP ∗ (wpWritable arm64V4Arch.logic ea0 8 ∗ wpWritable arm64V4Arch.logic (ea0 + 8#64) 8)) := by
      dsimp only [prefixP]; sep_perm
    have hR :
        (prefixP ∗ wpWritable arm64V4Arch.logic ea0 16) =
        (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.stp .W64 rt1 rt2 addr) ∗
          mc ∗ arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗ wpWritable arm64V4Arch.logic ea0 16) := by
      dsimp only [prefixP]; sep_perm
    rw [hAssoc]
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hMerge) ?_
    refine AtomSep.Entails.trans (AtomSep.bupd_frame_l _ _) ?_
    refine AtomSep.bupd_mono ?_
    rw [hR]; exact AtomSep.Entails.refl _
  let rb' := AtomSep.applyAddrWritebackPure rb wb0
  have hStep := arm64_step_mem_write_wp_opt useTpidr lm (onExit := onExit) (pc := pc) (nextPc := pc + 4#64)
    (ea := ea0) (insn := .stp .W64 rt1 rt2 addr) (s := s) (rb' := rb') (newBs := bs1 ++ bs2) (tr := tr)
    (effs := [.memWrite ea0 8, .memWrite (ea0 + 8#64) 8])
    (by simpa [AtomSep.checkMemSPAligned] using hsp)
    (by dsimp only [AtomSep.evalMemWrite?]; rw [hAddr]; rfl)
    (by dsimp only [AtomSep.Effects.evalMemWriteEff?]; rw [hAddr]; rfl)
    rfl
  have hLen16 : (bs1 ++ bs2).length = 16 := by simp [hlen1, hlen2]
  rw [hLen16] at hStep
  have hSplit : AtomSep.ptsTo ea0 .full (bs1 ++ bs2) =
      (AtomSep.ptsTo ea0 .full bs1 ∗ AtomSep.ptsTo (ea0 + 8#64) .full bs2) := by
    simpa [hlen1] using AtomSep.ptsTo_append (addr := ea0) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)
  refine AtomSep.Entails.trans hPre ?_
  refine AtomSep.Entails.trans (AtomSep.bupd_mono hStep) ?_
  refine AtomSep.Entails.trans (arm64L0MachineOpt useTpidr).wpAtEff_bupd ?_
  refine (arm64L0MachineOpt useTpidr).wpAtEffAt_conseq (AtomSep.Entails.refl _) (AtomSep.Entails.refl _) ?_
  refine AtomSep.sepConj_mono (AtomSep.Entails.refl _)
    (AtomSep.sepConj_mono (AtomSep.Entails.refl _) ?_)
  rw [hSplit]; exact AtomSep.Entails.refl _

/-- General 64-bit `STP Xt1, Xt2, addr` single-step WP merging two consecutive 8-byte `wpWritable`
    resources via `bupd` and splitting the updated 16-byte `ptsTo` back via `AtomSep.ptsTo_append`
    (both `.erased` and `.traced`). -/
public theorem arm64_stp64_pair_wp
    (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc ea : BitVec 64} {rt1 rt2 : Reg} {addr : AddrMode}
    {s : _root_.Arm64.State} {tr : List (AsmCore.Effect RegWidth)}
    (hsp : AtomSep.checkAddrSPAlignedPure (AtomSep.MachineRegs.ofState s) addr = true)
    (hea : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 = ea) :
    let rb := AtomSep.MachineRegs.ofState s
    let rb' := AtomSep.applyAddrWritebackPure rb (AtomSep.evalAddrModePure rb addr).2
    let bs1 := AsmCore.leBytes64 (rb.readReg64 rt1)
    let bs2 := AsmCore.leBytes64 (rb.readReg64 rt2)
    (arm64ModeCtx lm ∗ arm64L0Machine.ditCtx lm ∗ arm64DecodedAt pc (.stp .W64 rt1 rt2 addr) ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 16) ∗
      arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr ∗
      wpWritable arm64V4Arch.logic ea 8 ∗ wpWritable arm64V4Arch.logic (ea + 8#64) 8) ⊢
      arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
        (arm64StateOwn (arm64ApplyRegs rb' s) ∗
          arm64L0Machine.leakRes lm (tr ++ [.pc pc, .memWrite ea 8, .memWrite (ea + 8#64) 8]) ∗
          AtomSep.ptsTo ea .full bs1 ∗ AtomSep.ptsTo (ea + 8#64) .full bs2) :=
  arm64_stp64_pair_wp_opt true lm hsp hea

end

private theorem arm64_l1StepRel_elim_opt
    (useTpidr : Bool)
    (lm : LeakModel) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc)
    (locMap : LocMap Arm64Loc) (savedMap : PreservedMap Arm64Loc) (retState : SavedLocState)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State) :
    L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs locMap savedMap retState env tr s ⊢
      (⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s ∧
          s.sp = fs.currentSp ∧ s.tpidrEl0 = cfg.tlsBase⌝ ∗
        (arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
          PreservedMap.interp (arm64L0MachineOpt useTpidr) fs savedMap s ∗
          retAddrRes (arm64L0MachineOpt useTpidr) cc fs retState s)) := AtomSep.Entails.refl _

private theorem arm64_l1StepRel_elim
    (lm : LeakModel) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc)
    (locMap : LocMap Arm64Loc) (savedMap : PreservedMap Arm64Loc) (retState : SavedLocState)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State) :
    L1StepRel arm64L0Machine lm cfg cc fs locMap savedMap retState env tr s ⊢
      (⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s ∧
          s.sp = fs.currentSp ∧ s.tpidrEl0 = cfg.tlsBase⌝ ∗
        (arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr ∗
          PreservedMap.interp arm64L0Machine fs savedMap s ∗
          retAddrRes arm64L0Machine cc fs retState s)) := AtomSep.Entails.refl _

private theorem arm64_l1StepRel_intro_opt
    (useTpidr : Bool)
    (lm : LeakModel) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc)
    (locMap : LocMap Arm64Loc) (savedMap : PreservedMap Arm64Loc) (retState : SavedLocState)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State) :
    (⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s ∧
        s.sp = fs.currentSp ∧ s.tpidrEl0 = cfg.tlsBase⌝ ∗
      (arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
        PreservedMap.interp (arm64L0MachineOpt useTpidr) fs savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc fs retState s)) ⊢
    L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs locMap savedMap retState env tr s := AtomSep.Entails.refl _

private theorem arm64_l1StepRel_intro
    (lm : LeakModel) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc)
    (locMap : LocMap Arm64Loc) (savedMap : PreservedMap Arm64Loc) (retState : SavedLocState)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State) :
    (⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s ∧
        s.sp = fs.currentSp ∧ s.tpidrEl0 = cfg.tlsBase⌝ ∗
      (arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr ∗
        PreservedMap.interp arm64L0Machine fs savedMap s ∗
        retAddrRes arm64L0Machine cc fs retState s)) ⊢
    L1StepRel arm64L0Machine lm cfg cc fs locMap savedMap retState env tr s := AtomSep.Entails.refl _

private theorem arm64_l1Ctx_elim_opt (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) :
    l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ⊢ (AtomSep.pers ctx ∗ (arm64L0MachineOpt useTpidr).ditCtx lm) :=
  AtomSep.Entails.refl _

private theorem arm64_l1Ctx_elim (lm : LeakModel) (ctx : AtomSep.SepProp) :
    l1Ctx arm64L0Machine lm ctx ⊢ (AtomSep.pers ctx ∗ arm64L0Machine.ditCtx lm) := AtomSep.Entails.refl _

private theorem bv64_add_intToBv64_add (base : BitVec 64) (a b : Int) :
    base + intToBv64 (a + b) = (base + intToBv64 a) + intToBv64 b := by
  simp only [intToBv64, BitVec.ofInt_add, BitVec.add_assoc]

private theorem readLoc_of_arm64GprLoc? {r : Reg} {loc : Arm64Loc} (h : arm64GprLoc? r = some loc)
    (s : _root_.Arm64.State) :
    Arm64Loc.readLoc s loc = .int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 r) := by
  rw [AtomSep.MachineRegs.readReg64_ofState]
  cases r with
  | gpr idx =>
      simp only [arm64GprLoc?] at h
      split at h
      · rename_i hlt
        simp only [Option.some.injEq] at h
        subst h
        have hne : (idx == 31#5) = false := by
          simp only [beq_eq_false_iff_ne]
          intro heq
          have : idx.toNat = 31 := by subst heq; rfl
          omega
        have hIdxEq : BitVec.ofNat 5 idx.toNat = idx :=
          BitVec.eq_of_toNat_eq (by simp)
        simp only [Arm64Loc.readLoc, CpuState.readReg64, hne, Bool.false_eq_true, ↓reduceIte, hIdxEq]
      · cases h
  | sp | xzr => cases h

private theorem arm64GprLoc?_ne {r1 r2 : Reg} {l1 l2 : Arm64Loc}
    (h1 : arm64GprLoc? r1 = some l1) (h2 : arm64GprLoc? r2 = some l2) (hne : r1 ≠ r2) :
    l1 ≠ l2 := by
  cases r1 <;> cases r2 <;> simp only [arm64GprLoc?] at h1 h2
  all_goals try cases h1
  all_goals try cases h2
  rename_i i1 i2
  split at h1
  · split at h2
    · simp only [Option.some.injEq] at h1 h2
      subst h1; subst h2
      intro heq
      apply hne
      have hval : i1.toNat = i2.toNat := by
        simpa using congrArg (fun | Arm64Loc.x k => k.val | _ => 0) heq
      exact congrArg Reg.gpr (BitVec.eq_of_toNat_eq hval)
    · cases h2
  · cases h1

private theorem val_eq_int64_of_ty {v : Val} (h : v.ty = .int .w64) :
    ∃ x : BitVec 64, v = .int .w64 x := by
  cases v with
  | int w x => cases w <;> simp_all [Val.ty]
  | bool _ => simp [Val.ty] at h
  | v128 _ => simp [Val.ty] at h

private theorem savedLocState_beq_iff (a b : SavedLocState) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> simp [BEq.beq, SavedLocState.beq]
  rename_i o1 w1 o2 w2
  cases w1 <;> cases w2 <;> simp [memWEq]

private theorem spillSingleReg_sound
    (useTpidr : Bool) (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc) (r : Reg) (off : Int)
    (st st' : Arm64StepState) (s : _root_.Arm64.State)
    (hSpill : spillSingleReg cc r off st = some st') :
    st'.locMap = st.locMap ∧ st'.spOffset = st.spOffset ∧
    (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s ∗
      AtomSep.ptsTo (fs.entrySp + intToBv64 off) .full
        (AsmCore.leBytes64 ((AtomSep.MachineRegs.ofState s).readReg64 r))) ⊢
    (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st'.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs st'.retState s) := by
  dsimp only [spillSingleReg] at hSpill
  rcases hLoc : arm64GprLoc? r with _ | loc
  · rw [hLoc] at hSpill; cases hSpill
  · rw [hLoc] at hSpill
    dsimp only at hSpill
    have hRead := readLoc_of_arm64GprLoc? hLoc s
    have hEnc : Val.encodeLE .w64 ((arm64L0MachineOpt useTpidr).readLoc s loc) =
        AsmCore.leBytes64 ((AtomSep.MachineRegs.ofState s).readReg64 r) := by
      change Val.encodeLE .w64 (Arm64Loc.readLoc s loc) = _
      rw [hRead]; rfl
    split at hSpill
    · rename_i hCond
      simp only [Option.some.injEq] at hSpill; subst hSpill
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, savedLocState_beq_iff] at hCond
      rcases hCond with ⟨⟨hNoSlot, hX30⟩, hInReg⟩
      subst hX30; rw [hInReg]
      refine ⟨rfl, rfl, ?_⟩
      rw [← hEnc]
      exact AtomSep.sepConj_mono (AtomSep.Entails.refl _)
        (retAddrRes_spill (arm64L0MachineOpt useTpidr) cc fs Arm64Loc.x30 off .w64 s hNoSlot rfl)
    · split at hSpill
      · rename_i hLk
        simp only [Option.some.injEq] at hSpill; subst hSpill
        have hLkEq : @PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap loc = some .inReg := by
          rcases h : @PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap loc with _ | v
          · rw [h] at hLk; cases hLk
          · rw [h] at hLk
            cases v with
            | inReg => rfl
            | spilled _ _ => cases hLk
        refine ⟨rfl, rfl, ?_⟩
        rw [← hEnc]
        have hPerm :
            (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s ∗
              retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s ∗
              AtomSep.ptsTo (fs.entrySp + intToBv64 off) .full
                (Val.encodeLE .w64 ((arm64L0MachineOpt useTpidr).readLoc s loc))) =
            ((PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s ∗
              AtomSep.ptsTo (fs.entrySp + intToBv64 off) .full
                (Val.encodeLE .w64 ((arm64L0MachineOpt useTpidr).readLoc s loc))) ∗
              retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s) := by sep_perm
        rw [hPerm]
        exact AtomSep.sepConj_mono
          (PreservedMap.spill (arm64L0MachineOpt useTpidr) fs st.savedMap loc off .w64 s hLkEq)
          (AtomSep.Entails.refl _)
      · cases hSpill

private def preservedMapRemoveFirst (pm : PreservedMap Arm64Loc) (l : Arm64Loc) : PreservedMap Arm64Loc :=
  letI : DecidableEq Arm64Loc := arm64LocDecEq
  match pm with
  | [] => []
  | (l', st) :: rest =>
      if l' = l then rest
      else (l', st) :: preservedMapRemoveFirst rest l

private theorem preservedMap_interp_split_spilled
    (useTpidr : Bool) (fs : FrameState Arm64Loc) (pm : PreservedMap Arm64Loc) (l : Arm64Loc) (off : Int) (w : MemW)
    (s : _root_.Arm64.State)
    (hL : @PreservedMap.lookup Arm64Loc arm64LocDecEq pm l = some (.spilled off w)) :
    PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s =
      (AtomSep.ptsTo (fs.entrySp + intToBv64 off) .full (Val.encodeLE w (fs.savedPreserved l)) ∗
        PreservedMap.interp (arm64L0MachineOpt useTpidr) fs (preservedMapRemoveFirst pm l) s) := by
  letI : DecidableEq Arm64Loc := arm64LocDecEq
  induction pm with
  | nil => simp [PreservedMap.lookup] at hL
  | cons p rest ih =>
      rcases p with ⟨l', st⟩
      by_cases hEq : l' = l
      · subst hEq
        simp only [PreservedMap.lookup, ↓reduceIte, Option.some.injEq] at hL
        subst hL
        simp only [PreservedMap.interp, PreservedMap.entryRes, preservedMapRemoveFirst, ↓reduceIte]
        rfl
      · simp only [PreservedMap.lookup, hEq, ↓reduceIte] at hL
        simp only [PreservedMap.interp, preservedMapRemoveFirst, hEq, ↓reduceIte]
        rw [ih hL]
        change (PreservedMap.entryRes (arm64L0MachineOpt useTpidr) fs l' st s ∗
            (AtomSep.ptsTo (fs.entrySp + intToBv64 off) .full (Val.encodeLE w (fs.savedPreserved l)) ∗
              PreservedMap.interp (arm64L0MachineOpt useTpidr) fs (preservedMapRemoveFirst rest l) s)) =
          (AtomSep.ptsTo (fs.entrySp + intToBv64 off) .full (Val.encodeLE w (fs.savedPreserved l)) ∗
            (PreservedMap.entryRes (arm64L0MachineOpt useTpidr) fs l' st s ∗
              PreservedMap.interp (arm64L0MachineOpt useTpidr) fs (preservedMapRemoveFirst rest l) s))
        sep_perm

private theorem preservedMapRemoveFirst_lookup_ne
    (pm : PreservedMap Arm64Loc) {l1 l2 : Arm64Loc} (hne : l2 ≠ l1) :
    @PreservedMap.lookup Arm64Loc arm64LocDecEq (preservedMapRemoveFirst pm l1) l2 =
      @PreservedMap.lookup Arm64Loc arm64LocDecEq pm l2 := by
  letI : DecidableEq Arm64Loc := arm64LocDecEq
  induction pm with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨l', st⟩
      by_cases hEq : l' = l1
      · subst hEq
        have hNe2 : l' ≠ l2 := hne.symm
        simp only [preservedMapRemoveFirst, ↓reduceIte, PreservedMap.lookup, hNe2]
      · simp only [preservedMapRemoveFirst, hEq, ↓reduceIte, PreservedMap.lookup]
        by_cases hEq2 : l' = l2
        · simp only [hEq2, ↓reduceIte]
        · simp only [hEq2, ↓reduceIte, ih]

private theorem preservedMap_lookup_setState_ne
    (pm : PreservedMap Arm64Loc) {l1 l2 : Arm64Loc} (st : SavedLocState) (hne : l2 ≠ l1) :
    @PreservedMap.lookup Arm64Loc arm64LocDecEq
        (@PreservedMap.setState Arm64Loc arm64LocDecEq pm l1 st) l2 =
      @PreservedMap.lookup Arm64Loc arm64LocDecEq pm l2 := by
  letI : DecidableEq Arm64Loc := arm64LocDecEq
  induction pm with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨l', s0⟩
      by_cases hEq : l' = l1
      · subst hEq
        have hNe2 : l' ≠ l2 := hne.symm
        simp only [PreservedMap.setState, ↓reduceIte, PreservedMap.lookup, hNe2]
      · simp only [PreservedMap.setState, hEq, ↓reduceIte, PreservedMap.lookup]
        by_cases hEq2 : l' = l2
        · simp only [hEq2, ↓reduceIte]
        · simp only [hEq2, ↓reduceIte, ih]

private theorem preservedMap_interp_writeSp_of_not_hasInReg
    (useTpidr : Bool) (fs : FrameState Arm64Loc) (pm : PreservedMap Arm64Loc)
    (s : _root_.Arm64.State) (v : BitVec 64)
    (hNot : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm .sp = false) :
    PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm
      (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg64 .sp v) s) =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s := by
  have hRead : ∀ l,
      Arm64Loc.readLoc (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg64 .sp v) s) l =
        Arm64Loc.readLoc (Arm64Loc.writeLoc s .sp (.int .w64 v)) l := by
    intro l
    rw [arm64ApplyRegs_readLoc, readMachineRegs_writeReg64_sp]
    by_cases hEq : l = .sp
    · subst hEq; simp [Arm64Loc.readLoc_writeLoc_same s .sp (.int .w64 v) rfl]
    · simp [hEq, Arm64Loc.readMachineRegs_ofState, Arm64Loc.readLoc_writeLoc_other s (Ne.symm hEq)]
  rw [preservedMap_interp_congr_readLoc useTpidr fs pm _ _ hRead]
  exact PreservedMap.interp_writeLoc_eq (arm64L0MachineOpt useTpidr) fs pm s .sp (.int .w64 v) hNot

private theorem retAddrRes_writeSp_eq
    (useTpidr : Bool) (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc) (retState : SavedLocState)
    (s : _root_.Arm64.State) (v : BitVec 64) :
    retAddrRes (arm64L0MachineOpt useTpidr) cc fs retState
      (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg64 .sp v) s) =
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs retState s := by
  have hRead : ∀ l,
      Arm64Loc.readLoc (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg64 .sp v) s) l =
        Arm64Loc.readLoc (Arm64Loc.writeLoc s .sp (.int .w64 v)) l := by
    intro l
    rw [arm64ApplyRegs_readLoc, readMachineRegs_writeReg64_sp]
    by_cases hEq : l = .sp
    · subst hEq; simp [Arm64Loc.readLoc_writeLoc_same s .sp (.int .w64 v) rfl]
    · simp [hEq, Arm64Loc.readMachineRegs_ofState, Arm64Loc.readLoc_writeLoc_other s (Ne.symm hEq)]
  rw [retAddrRes_congr_readLoc useTpidr cc fs retState _ _ hRead]
  exact retAddrRes_writeLoc_eq (arm64L0MachineOpt useTpidr) cc fs retState s .sp (.int .w64 v) (by
    simp only [retAddrDisjoint]
    cases cc.callerReturnSlot <;> cases retState <;> rfl)

private theorem preservedMap_interp_spOffset_irrel
    (useTpidr : Bool) (fs : FrameState Arm64Loc) (o1 o2 : Int) (pm : PreservedMap Arm64Loc) (s : _root_.Arm64.State) :
    PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := o1 } pm s =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := o2 } pm s := by
  induction pm with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨l, sl⟩
      cases sl <;> simp only [PreservedMap.interp, PreservedMap.entryRes, ih]

public section

/-- Parameterized soundness of prologue callee-saved `STP Xt1, Xt2, [SP, #imm]` / `[SP, #-imm]!`
    (`checkArm64PrologueStpSpill`) over `arm64L0MachineOpt useTpidr`. -/
public theorem checkArm64PrologueStpSpill_soundOpt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (eaOff : Int)
    (fs : FrameState Arm64Loc) (env : List Val)
    (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (hChk : checkArm64PrologueStpSpill cc insn st = some (eaOff, st'))
    (hSpAl : (s.sp &&& 0xf#64) == 0#64) :
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 16) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 eaOff) 8 ∗
      wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 (eaOff + 8)) 8) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
          st'.locMap st'.savedMap st'.retState env tr' s') := by
  cases insn with
  | stp w rt1 rt2 addr =>
      cases w with
      | W32 => simp [checkArm64PrologueStpSpill] at hChk
      | W64 =>
          dsimp only [checkArm64PrologueStpSpill] at hChk
          split at hChk
          · cases hChk
          · rename_i hNeRt
            have hAddrInfo : ∃ newSpOff isPre,
                (match addr with
                  | .PreIndex .sp imm => some (st.spOffset + imm.toInt, st.spOffset + imm.toInt, true)
                  | .Offset .sp imm | .UnscaledOffset .sp imm => some (st.spOffset + imm.toInt, st.spOffset, false)
                  | _ => none) = some (eaOff, newSpOff, isPre) ∧
                (isPre = true → @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp = false) ∧
                ∃ st1 st2,
                  spillSingleReg cc rt1 eaOff st = some st1 ∧
                  spillSingleReg cc rt2 (eaOff + 8) st1 = some st2 ∧
                  st' = { st2 with
                    locMap := if isPre then @LocMap.kill Arm64Loc arm64LocDecEq st2.locMap .sp else st2.locMap
                    spOffset := newSpOff } := by
              have hStepInner : ∀ (e0 ns : Int) (ip : Bool),
                  (if ip && @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp then none
                    else match spillSingleReg cc rt1 e0 st with
                      | none => none
                      | some st1 => match spillSingleReg cc rt2 (e0 + 8) st1 with
                        | none => none
                        | some st2 =>
                            some (e0, { st2 with
                              locMap := if ip then @LocMap.kill Arm64Loc arm64LocDecEq st2.locMap .sp else st2.locMap
                              spOffset := ns })) = some (eaOff, st') →
                  e0 = eaOff ∧
                  (ip = true → @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp = false) ∧
                  ∃ st1 st2,
                    spillSingleReg cc rt1 eaOff st = some st1 ∧
                    spillSingleReg cc rt2 (eaOff + 8) st1 = some st2 ∧
                    st' = { st2 with
                      locMap := if ip then @LocMap.kill Arm64Loc arm64LocDecEq st2.locMap .sp else st2.locMap
                      spOffset := ns } := by
                intro e0 ns ip hI
                cases hBad : (ip && @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp)
                · rw [hBad] at hI
                  simp only [Bool.false_eq_true, ↓reduceIte] at hI
                  rcases hS1 : spillSingleReg cc rt1 e0 st with _ | st1
                  · rw [hS1] at hI; cases hI
                  · rw [hS1] at hI; dsimp only at hI
                    rcases hS2 : spillSingleReg cc rt2 (e0 + 8) st1 with _ | st2
                    · rw [hS2] at hI; cases hI
                    · rw [hS2] at hI; dsimp only at hI
                      simp only [Option.some.injEq, Prod.mk.injEq] at hI
                      rcases hI with ⟨rfl, rfl⟩
                      refine ⟨rfl, fun hip => ?_, st1, st2, hS1, hS2, rfl⟩
                      subst hip; simpa using hBad
                · rw [hBad] at hI; simp at hI
              cases addr with
              | PreIndex rn imm =>
                  cases rn with
                  | sp =>
                      rcases hStepInner _ _ true hChk with ⟨he0, hNotSp, rest⟩
                      exact ⟨st.spOffset + imm.toInt, true, by simp [he0], hNotSp, rest⟩
                  | gpr _ | xzr => cases hChk
              | Offset rn imm | UnscaledOffset rn imm =>
                  cases rn with
                  | sp =>
                      rcases hStepInner _ _ false hChk with ⟨he0, hNotSp, rest⟩
                      exact ⟨st.spOffset, false, by simp [he0], hNotSp, rest⟩
                  | gpr _ | xzr => cases hChk
              | PostIndex _ _ | RegOffset _ _ _ _ => cases hChk
            rcases hAddrInfo with ⟨newSpOff, isPre, hA, hNotSp, st1, st2, hS1, hS2, hSt'⟩
            -- Unpack L1StepRel pure invariants
            let mc : AtomSep.SepProp := match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 16
            have hUnpack :
                ((AtomSep.pers ctx ∗ (arm64L0MachineOpt useTpidr).ditCtx lm) ∗ arm64ModeCtx lm ∗
                  arm64DecodedAt pc (.stp .W64 rt1 rt2 addr) ∗ mc ∗
                  (⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                      s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp ∧
                      s.tpidrEl0 = cfg.tlsBase⌝ ∗
                    (arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s)) ∗
                  wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 eaOff) 8 ∗
                  wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 (eaOff + 8)) 8) ⊢
                (⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                    s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp ∧
                    s.tpidrEl0 = cfg.tlsBase⌝ ∗
                  ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.stp .W64 rt1 rt2 addr) ∗
                    mc ∗ arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                    wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 eaOff) 8 ∗
                    wpWritable arm64V4Arch.logic ((fs.entrySp + intToBv64 eaOff) + 8#64) 8) ∗
                    (AtomSep.pers ctx ∗
                      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s))) := by
              have hOff8 : fs.entrySp + intToBv64 (eaOff + 8) = (fs.entrySp + intToBv64 eaOff) + 8#64 :=
                bv64_add_intToBv64_add fs.entrySp eaOff 8
              rw [hOff8]
              have hEq :
                  ((AtomSep.pers ctx ∗ (arm64L0MachineOpt useTpidr).ditCtx lm) ∗ arm64ModeCtx lm ∗
                    arm64DecodedAt pc (.stp .W64 rt1 rt2 addr) ∗ mc ∗
                    (⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                        s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp ∧
                        s.tpidrEl0 = cfg.tlsBase⌝ ∗
                      (arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                        PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                        retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s)) ∗
                    wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 eaOff) 8 ∗
                    wpWritable arm64V4Arch.logic ((fs.entrySp + intToBv64 eaOff) + 8#64) 8) =
                  (⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                      s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp ∧
                      s.tpidrEl0 = cfg.tlsBase⌝ ∗
                    ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.stp .W64 rt1 rt2 addr) ∗
                      mc ∗ arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                      wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 eaOff) 8 ∗
                      wpWritable arm64V4Arch.logic ((fs.entrySp + intToBv64 eaOff) + 8#64) 8) ∗
                      (AtomSep.pers ctx ∗
                        PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                        retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s))) := by sep_perm
              rw [hEq]; exact AtomSep.Entails.refl _
            refine AtomSep.Entails.trans
              (AtomSep.sepConj_mono (arm64_l1Ctx_elim_opt useTpidr lm ctx)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono
                        (arm64_l1StepRel_elim_opt useTpidr lm cfg cc { fs with spOffset := st.spOffset }
                          st.locMap st.savedMap st.retState env tr s)
                        (AtomSep.Entails.refl _)))))) ?_
            refine AtomSep.Entails.trans hUnpack ?_
            refine AtomSep.pure_sepConj_elim_left fun ⟨hMatch, hSp, hTls⟩ => ?_
            -- Case split on the 3 valid addressing modes
            have hEaAndWb :
                AtomSep.checkAddrSPAlignedPure (AtomSep.MachineRegs.ofState s) addr = true ∧
                (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 =
                  fs.entrySp + intToBv64 eaOff ∧
                let rb' := AtomSep.applyAddrWritebackPure (AtomSep.MachineRegs.ofState s)
                  (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2
                let s' := arm64ApplyRegs rb' s
                @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st'.locMap env s' ∧
                s'.sp = ({ fs with spOffset := st'.spOffset } : FrameState Arm64Loc).currentSp ∧
                s'.tpidrEl0 = cfg.tlsBase ∧
                (AtomSep.MachineRegs.ofState s').readReg64 rt1 = (AtomSep.MachineRegs.ofState s).readReg64 rt1 ∧
                (AtomSep.MachineRegs.ofState s').readReg64 rt2 = (AtomSep.MachineRegs.ofState s).readReg64 rt2 ∧
                PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s' =
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∧
                retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s' =
                  retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s := by
              have hS1' := spillSingleReg_sound useTpidr cc { fs with spOffset := st.spOffset } rt1 eaOff st st1 s hS1
              have hS2' := spillSingleReg_sound useTpidr cc { fs with spOffset := st.spOffset } rt2 (eaOff + 8) st1 st2 s hS2
              have hLocMap2 : st2.locMap = st.locMap := hS2'.1.trans hS1'.1
              have hSpAl' : (AtomSep.MachineRegs.ofState s).sp &&& 0xf#64 == 0#64 := hSpAl
              cases addr with
              | PreIndex rn imm =>
                  cases rn with
                  | gpr _ | xzr => cases hA
                  | sp =>
                  simp only [Option.some.injEq, Prod.mk.injEq] at hA
                  rcases hA with ⟨rfl, rfl, rfl⟩
                  have hEa : s.sp + imm = fs.entrySp + intToBv64 (st.spOffset + imm.toInt) := by
                    rw [hSp, FrameState.currentSp, bv64_add_intToBv64_add, intToBv64_toInt]
                  have hRb' : AtomSep.applyAddrWritebackPure (AtomSep.MachineRegs.ofState s)
                      (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) (.PreIndex .sp imm)).2 =
                      (AtomSep.MachineRegs.ofState s).writeReg64 .sp (s.sp + imm) := by
                    simp [AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure,
                      AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.ofState]
                  have hRg : ∀ r : Reg, r ≠ .sp →
                      ((AtomSep.MachineRegs.ofState s).writeReg64 .sp (s.sp + imm)).readReg64 r =
                        (AtomSep.MachineRegs.ofState s).readReg64 r := fun r hr => by
                    rw [← AtomSep.MachineRegs.ofState_writeReg64, AtomSep.MachineRegs.readReg64_ofState,
                      AtomSep.MachineRegs.readReg64_ofState]
                    cases r <;> simp [CpuState.readReg64, CpuState.writeReg64] at hr ⊢
                  refine ⟨by exact hSpAl,
                    by simpa [AtomSep.evalAddrModePure, AtomSep.MachineRegs.readReg64,
                      AtomSep.MachineRegs.ofState] using hEa, ?_⟩
                  dsimp only
                  rw [hRb']
                  refine ⟨?_, ?_, by rw [arm64ApplyRegs_tpidr]; exact hTls, ?_, ?_, ?_, ?_⟩
                  · letI : DecidableEq Arm64Loc := arm64LocDecEq
                    simp only [hSt', ↓reduceIte, hLocMap2]
                    intro l v hlk
                    by_cases hl : l = .sp
                    · subst hl; simp [LocMap.lookup_kill_self] at hlk
                    · rw [LocMap.lookup_kill_ne _ hl] at hlk
                      rw [arm64ApplyRegs_readLoc, readMachineRegs_writeReg64_sp]
                      simp only [hl, ↓reduceIte, Arm64Loc.readMachineRegs_ofState]
                      exact hMatch l v hlk
                  · rw [arm64ApplyRegs_sp, AtomSep.MachineRegs.writeReg64]
                    simp only [hSt', FrameState.currentSp, hEa]
                  · rw [arm64ApplyRegs_ofState]
                    exact hRg rt1 (by rintro rfl; simp [spillSingleReg, arm64GprLoc?] at hS1)
                  · rw [arm64ApplyRegs_ofState]
                    exact hRg rt2 (by rintro rfl; simp [spillSingleReg, arm64GprLoc?] at hS2)
                  · exact preservedMap_interp_writeSp_of_not_hasInReg useTpidr _ _ s _ (hNotSp rfl)
                  · exact retAddrRes_writeSp_eq useTpidr cc _ _ s _
              | Offset rn imm | UnscaledOffset rn imm =>
                  cases rn with
                  | gpr _ | xzr => cases hA
                  | sp =>
                  simp only [Option.some.injEq, Prod.mk.injEq] at hA
                  rcases hA with ⟨rfl, rfl, rfl⟩
                  have hEa : s.sp + imm = fs.entrySp + intToBv64 (st.spOffset + imm.toInt) := by
                    rw [hSp, FrameState.currentSp, bv64_add_intToBv64_add, intToBv64_toInt]
                  refine ⟨by exact hSpAl,
                    by simpa [AtomSep.evalAddrModePure, AtomSep.MachineRegs.readReg64,
                      AtomSep.MachineRegs.ofState] using hEa, ?_⟩
                  dsimp only [AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure]
                  have hSameLoc : ∀ l, Arm64Loc.readLoc (arm64ApplyRegs (AtomSep.MachineRegs.ofState s) s) l =
                      Arm64Loc.readLoc s l := fun l => by
                    rw [readLoc_eq_of_arm64ApplyRegs_ofState]
                  refine ⟨?_, ?_, by rw [arm64ApplyRegs_tpidr]; exact hTls,
                    by simp [arm64ApplyRegs_ofState], by simp [arm64ApplyRegs_ofState],
                    preservedMap_interp_congr_readLoc useTpidr _ _ _ _ hSameLoc,
                    retAddrRes_congr_readLoc useTpidr cc _ _ _ _ hSameLoc⟩
                  · simp only [hSt', Bool.false_eq_true, ↓reduceIte, hLocMap2]
                    intro l v hlk; rw [hSameLoc]; exact hMatch l v hlk
                  · rw [arm64ApplyRegs_sp]; simpa [hSt'] using hSp
              | PostIndex _ _ | RegOffset _ _ _ _ => simp at hA
            rcases hEaAndWb with ⟨hSpChk, hEaEq, hMatch', hSp', hTls', hRt1Eq, hRt2Eq, hPmEq, hRetEq⟩
            have hStep := arm64_stp64_pair_wp_opt useTpidr lm (onExit := onExit) (pc := pc)
              (ea := fs.entrySp + intToBv64 eaOff) (rt1 := rt1) (rt2 := rt2) (addr := addr)
              (s := s) (tr := tr) hSpChk hEaEq
            refine AtomSep.Entails.trans ((arm64L0MachineOpt useTpidr).wpAtEffAt_frame _ hStep) ?_
            refine (arm64L0MachineOpt useTpidr).wpAtEffAt_conseq (AtomSep.Entails.refl _) (AtomSep.Entails.refl _) ?_
            let rb' := AtomSep.applyAddrWritebackPure (AtomSep.MachineRegs.ofState s)
              (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2
            let s' := arm64ApplyRegs rb' s
            let tr' := tr ++ [.pc pc, .memWrite (fs.entrySp + intToBv64 eaOff) 8,
              .memWrite (fs.entrySp + intToBv64 (eaOff + 8)) 8]
            have hSpill1 := (spillSingleReg_sound useTpidr cc { fs with spOffset := st'.spOffset } rt1 eaOff st st1 s' hS1).2.2
            have hSpill2 := (spillSingleReg_sound useTpidr cc { fs with spOffset := st'.spOffset } rt2 (eaOff + 8) st1 st2 s' hS2).2.2
            have hOff8 : (fs.entrySp + intToBv64 eaOff) + 8#64 = fs.entrySp + intToBv64 (eaOff + 8) :=
              (bv64_add_intToBv64_add fs.entrySp eaOff 8).symm
            have hPmSp : PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s =
                PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st'.spOffset } st.savedMap s' := by
              rw [← hPmEq]
              exact preservedMap_interp_spOffset_irrel useTpidr fs st.spOffset st'.spOffset st.savedMap s'
            have hRetSp : retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s =
                retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st'.spOffset } st.retState s' := by
              rw [← hRetEq]
              cases cc.callerReturnSlot <;> cases st.retState <;> rfl
            have hSt'Saved : st'.savedMap = st2.savedMap := by rw [hSt']
            have hSt'Ret : st'.retState = st2.retState := by rw [hSt']
            rw [hPmSp, hRetSp, hOff8, ← hRt1Eq, ← hRt2Eq]
            refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ s')
            refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ tr')
            refine AtomSep.Entails.trans ?_
              (arm64_l1StepRel_intro_opt useTpidr lm cfg cc { fs with spOffset := st'.spOffset }
                st'.locMap st'.savedMap st'.retState env tr' s')
            refine AtomSep.pure_sepConj_intro_left ⟨hMatch', hSp', hTls'⟩ ?_
            have hReorg :
                ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                  AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 ((AtomSep.MachineRegs.ofState s').readReg64 rt1)) ∗
                  AtomSep.ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full (AsmCore.leBytes64 ((AtomSep.MachineRegs.ofState s').readReg64 rt2))) ∗
                  (AtomSep.pers ctx ∗
                    PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st'.spOffset } st.savedMap s' ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st'.spOffset } st.retState s')) ⊢
                (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                  ((PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st'.spOffset } st.savedMap s' ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st'.spOffset } st.retState s' ∗
                    AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 ((AtomSep.MachineRegs.ofState s').readReg64 rt1))) ∗
                    AtomSep.ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full (AsmCore.leBytes64 ((AtomSep.MachineRegs.ofState s').readReg64 rt2)))) := by
              have hEq :
                  ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                    AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 ((AtomSep.MachineRegs.ofState s').readReg64 rt1)) ∗
                    AtomSep.ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full (AsmCore.leBytes64 ((AtomSep.MachineRegs.ofState s').readReg64 rt2))) ∗
                    (AtomSep.pers ctx ∗
                      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st'.spOffset } st.savedMap s' ∗
                      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st'.spOffset } st.retState s')) =
                  ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                    ((PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st'.spOffset } st.savedMap s' ∗
                      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st'.spOffset } st.retState s' ∗
                      AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 ((AtomSep.MachineRegs.ofState s').readReg64 rt1))) ∗
                      AtomSep.ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full (AsmCore.leBytes64 ((AtomSep.MachineRegs.ofState s').readReg64 rt2)))) ∗
                    AtomSep.pers ctx) := by sep_perm
              rw [hEq]; exact AtomSep.sepConj_elim_left _ _
            refine AtomSep.Entails.trans hReorg ?_
            refine AtomSep.sepConj_mono (AtomSep.Entails.refl _)
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _) ?_)
            refine AtomSep.Entails.trans (AtomSep.sepConj_mono hSpill1 (AtomSep.Entails.refl _)) ?_
            rw [AtomSep.sepConj_assoc, hSt'Saved, hSt'Ret]
            exact hSpill2
  | _ => simp [checkArm64PrologueStpSpill] at hChk

/-- Soundness of prologue callee-saved `STP Xt1, Xt2, [SP, #imm]` / `[SP, #-imm]!` (`checkArm64PrologueStpSpill`):
    consumes two carved 8-byte stack slots (`wpWritable`) plus 16 bytes of `memCredits` in `.traced`
    mode, steps the hardware `STP` instruction, transitions both registers from `.inReg` to `.spilled`
    via `PreservedMap.spill` / `retAddrRes_spill`, and updates `spOffset` on `.PreIndex`. -/
public theorem checkArm64PrologueStpSpill_sound
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (eaOff : Int)
    (fs : FrameState Arm64Loc) (env : List Val)
    (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (hChk : checkArm64PrologueStpSpill cc insn st = some (eaOff, st'))
    (hSpAl : (s.sp &&& 0xf#64) == 0#64) :
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 16) ∗
      L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 eaOff) 8 ∗
      wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 (eaOff + 8)) 8) ⊢
    arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st'.spOffset }
          st'.locMap st'.savedMap st'.retState env tr' s') :=
  checkArm64PrologueStpSpill_soundOpt true lm ctx cfg cc onExit pc insn st st' eaOff fs env tr s hChk hSpAl

end

private theorem option_savedLocState_beq_some (x : Option SavedLocState) (v : SavedLocState)
    (h : (x == some v) = true) : x = some v := by
  cases x with
  | none => cases h
  | some a =>
      congr 1
      cases a <;> cases v
      · rfl
      · cases h
      · cases h
      · rename_i o1 w1 o2 w2
        have h' : decide (o1 = o2) = true ∧ memWEq w1 w2 = true := by
          have : (decide (o1 = o2) && memWEq w1 w2) = true := h
          exact Bool.and_eq_true_iff.mp this
        have ho : o1 = o2 := of_decide_eq_true h'.1
        subst ho
        cases w1 <;> cases w2 <;> first | rfl | cases h'.2

private theorem arm64LocDecEq_eq_decide (a b : Arm64Loc) :
    @decide (a = b) (arm64LocDecEq a b) = decide (a = b) := by
  cases arm64LocDecEq a b <;> simp [*]

private theorem reloadSingleReg_restore
    (useTpidr : Bool) (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc) (r : Reg) (loc : Arm64Loc) (off : Int)
    (st st' : Arm64StepState) (s : _root_.Arm64.State) (v : BitVec 64)
    (hLoc : arm64GprLoc? r = some loc)
    (hRel : reloadSingleReg cc r off st = some st')
    (hVal : (if !cc.callerReturnSlot && decide (loc = Arm64Loc.x30) && (st.retState == .spilled off .w64)
        then fs.retAddr = v
        else fs.savedPreserved loc = .int .w64 v))
    (hLoaded : Arm64Loc.readLoc s loc = .int .w64 v) :
    st'.locMap = st.locMap ∧ st'.spOffset = st.spOffset ∧
    (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s) ⊢
    (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st'.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs st'.retState s ∗
      AtomSep.ptsTo (fs.entrySp + intToBv64 off) .full (AsmCore.leBytes64 v)) := by
  dsimp only [reloadSingleReg] at hRel
  rw [hLoc] at hRel; dsimp only at hRel
  rw [arm64LocDecEq_eq_decide] at hRel
  split at hRel
  · rename_i hCond
    simp only [hCond, ↓reduceIte] at hVal
    simp only [Option.some.injEq] at hRel; subst hRel
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, savedLocState_beq_iff] at hCond
    rcases hCond with ⟨⟨hNoSlot, hX30⟩, hSpilled⟩
    subst hX30; subst hVal; rw [hSpilled]
    refine ⟨rfl, rfl, ?_⟩
    exact AtomSep.sepConj_mono (AtomSep.Entails.refl _)
      (retAddrRes_reload (arm64L0MachineOpt useTpidr) cc fs Arm64Loc.x30 off .w64 s hNoSlot rfl hLoaded)
  · rename_i hNotCond
    have hCondF : (!cc.callerReturnSlot && decide (loc = Arm64Loc.x30) && (st.retState == .spilled off .w64)) = false := by
      cases h : (!cc.callerReturnSlot && decide (loc = Arm64Loc.x30) && (st.retState == .spilled off .w64))
      · rfl
      · exact (hNotCond h).elim
    simp only [hCondF, Bool.false_eq_true, ↓reduceIte] at hVal
    split at hRel
    · rename_i hLk
      simp only [Option.some.injEq] at hRel; subst hRel
      have hLkEq : @PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap loc = some (.spilled off .w64) :=
        option_savedLocState_beq_some _ _ hLk
      refine ⟨rfl, rfl, ?_⟩
      have hLoadEq : (arm64L0MachineOpt useTpidr).readLoc s loc = fs.savedPreserved loc := by
        change Arm64Loc.readLoc s loc = _; rw [hLoaded, hVal]
      have hStep := PreservedMap.reload (arm64L0MachineOpt useTpidr) fs st.savedMap loc off .w64 s hLkEq hLoadEq
      have hStep' :
          PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s ⊢
          (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs
              (@PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap loc .inReg) s ∗
            AtomSep.ptsTo (fs.entrySp + intToBv64 off) .full (AsmCore.leBytes64 v)) := by
        rw [hVal] at hStep; exact hStep
      refine AtomSep.Entails.trans (AtomSep.sepConj_mono hStep' (AtomSep.Entails.refl _)) ?_
      have hPerm :
          ((PreservedMap.interp (arm64L0MachineOpt useTpidr) fs
              (@PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap loc .inReg) s ∗
            AtomSep.ptsTo (fs.entrySp + intToBv64 off) .full (AsmCore.leBytes64 v)) ∗
            retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s) =
          (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs
              (@PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap loc .inReg) s ∗
            retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s ∗
            AtomSep.ptsTo (fs.entrySp + intToBv64 off) .full (AsmCore.leBytes64 v)) := by sep_perm
      rw [hPerm]; exact AtomSep.Entails.refl _
    · cases hRel

private theorem reloadPair_borrow
    (useTpidr : Bool) (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc)
    (r1 r2 : Reg) (l1 l2 : Arm64Loc) (off1 off2 : Int)
    (st st1 st2 : Arm64StepState) (s : _root_.Arm64.State)
    (hLoc1 : arm64GprLoc? r1 = some l1) (hLoc2 : arm64GprLoc? r2 = some l2)
    (hNe : l1 ≠ l2)
    (hR1 : reloadSingleReg cc r1 off1 st = some st1)
    (hR2 : reloadSingleReg cc r2 off2 st1 = some st2)
    (hSavedTy : ∀ l : Arm64Loc, (fs.savedPreserved l).ty = l.ty) :
    ∃ (v1 v2 : BitVec 64) (R : AtomSep.SepProp),
      (if !cc.callerReturnSlot && decide (l1 = Arm64Loc.x30) && (st.retState == .spilled off1 .w64)
        then fs.retAddr = v1 else fs.savedPreserved l1 = .int .w64 v1) ∧
      (if !cc.callerReturnSlot && decide (l2 = Arm64Loc.x30) && (st1.retState == .spilled off2 .w64)
        then fs.retAddr = v2 else fs.savedPreserved l2 = .int .w64 v2) ∧
      (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s) =
      (AtomSep.ptsTo (fs.entrySp + intToBv64 off1) .full (AsmCore.leBytes64 v1) ∗
        AtomSep.ptsTo (fs.entrySp + intToBv64 off2) .full (AsmCore.leBytes64 v2) ∗ R) := by
  have hExtract1 :
      ∃ (v1 : BitVec 64) (pmRem : PreservedMap Arm64Loc) (retRem : AtomSep.SepProp),
        (if !cc.callerReturnSlot && decide (l1 = Arm64Loc.x30) && (st.retState == .spilled off1 .w64)
          then fs.retAddr = v1 else fs.savedPreserved l1 = .int .w64 v1) ∧
        (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s ∗
          retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s) =
        (AtomSep.ptsTo (fs.entrySp + intToBv64 off1) .full (AsmCore.leBytes64 v1) ∗
          PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pmRem s ∗ retRem) ∧
        (@PreservedMap.lookup Arm64Loc arm64LocDecEq pmRem l2 =
          @PreservedMap.lookup Arm64Loc arm64LocDecEq st1.savedMap l2) ∧
        (st1.retState = .spilled off2 .w64 → cc.callerReturnSlot = false →
          retRem = AtomSep.ptsTo (fs.entrySp + intToBv64 off2) .full (AsmCore.leBytes64 fs.retAddr)) := by
    dsimp only [reloadSingleReg] at hR1
    rw [hLoc1] at hR1; dsimp only at hR1
    rw [arm64LocDecEq_eq_decide] at hR1
    split at hR1
    · rename_i hCond
      simp only [Option.some.injEq] at hR1; subst hR1
      have hCond' := hCond
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, savedLocState_beq_iff] at hCond'
      rcases hCond' with ⟨⟨hNoSlot, hX30⟩, hSpilled⟩
      refine ⟨fs.retAddr, st.savedMap, AtomSep.emp, by simp only [hCond, ↓reduceIte], ?_, rfl, fun h _ => by cases h⟩
      have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s =
          AtomSep.ptsTo (fs.entrySp + intToBv64 off1) .full (AsmCore.leBytes64 fs.retAddr) := by
        simp only [retAddrRes, hNoSlot, Bool.false_eq_true, ↓reduceIte, hSpilled]; rfl
      rw [hRetEq]; simp only [AtomSep.sepConj_emp]; sep_perm
    · rename_i hNotCond
      have hCondF : (!cc.callerReturnSlot && decide (l1 = Arm64Loc.x30) && (st.retState == .spilled off1 .w64)) = false := by
        cases h : (!cc.callerReturnSlot && decide (l1 = Arm64Loc.x30) && (st.retState == .spilled off1 .w64))
        · rfl
        · exact (hNotCond h).elim
      split at hR1
      · rename_i hLk
        simp only [Option.some.injEq] at hR1; subst hR1
        have hLkEq : @PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap l1 = some (.spilled off1 .w64) :=
          option_savedLocState_beq_some _ _ hLk
        rcases val_eq_int64_of_ty ((hSavedTy l1).trans (arm64GprLoc?_ty hLoc1)) with ⟨v1, hv1⟩
        refine ⟨v1, preservedMapRemoveFirst st.savedMap l1, retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s,
          by simp only [hCondF, Bool.false_eq_true, ↓reduceIte, hv1], ?_, ?_, fun hSp hNo => by
            change st.retState = .spilled off2 .w64 at hSp
            simp only [retAddrRes, hNo, Bool.false_eq_true, ↓reduceIte, hSp]; rfl⟩
        · have hSplit := preservedMap_interp_split_spilled useTpidr fs st.savedMap l1 off1 .w64 s hLkEq
          rw [hv1] at hSplit
          rw [hSplit]; change _ = _; sep_perm
        · rw [preservedMapRemoveFirst_lookup_ne _ (Ne.symm hNe),
            preservedMap_lookup_setState_ne _ _ (Ne.symm hNe)]
      · cases hR1
  rcases hExtract1 with ⟨v1, pmRem, retRem, hv1, hEq1, hLk2, hRetRem⟩
  dsimp only [reloadSingleReg] at hR2
  rw [hLoc2] at hR2; dsimp only at hR2
  rw [arm64LocDecEq_eq_decide] at hR2
  split at hR2
  · rename_i hCond2
    have hCond2' := hCond2
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, savedLocState_beq_iff] at hCond2'
    rcases hCond2' with ⟨⟨hNoSlot, hX30⟩, hSpilled2⟩
    refine ⟨v1, fs.retAddr, PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pmRem s, hv1,
      by simp only [hCond2, ↓reduceIte], ?_⟩
    rw [hEq1, hRetRem hSpilled2 hNoSlot]; sep_perm
  · rename_i hNotCond2
    have hCond2F : (!cc.callerReturnSlot && decide (l2 = Arm64Loc.x30) && (st1.retState == .spilled off2 .w64)) = false := by
      cases h : (!cc.callerReturnSlot && decide (l2 = Arm64Loc.x30) && (st1.retState == .spilled off2 .w64))
      · rfl
      · exact (hNotCond2 h).elim
    split at hR2
    · rename_i hLk
      have hLkEq : @PreservedMap.lookup Arm64Loc arm64LocDecEq st1.savedMap l2 = some (.spilled off2 .w64) :=
        option_savedLocState_beq_some _ _ hLk
      rw [← hLk2] at hLkEq
      rcases val_eq_int64_of_ty ((hSavedTy l2).trans (arm64GprLoc?_ty hLoc2)) with ⟨v2, hv2⟩
      have hSplit2 := preservedMap_interp_split_spilled useTpidr fs pmRem l2 off2 .w64 s hLkEq
      rw [hv2] at hSplit2
      refine ⟨v1, v2, PreservedMap.interp (arm64L0MachineOpt useTpidr) fs (preservedMapRemoveFirst pmRem l2) s ∗ retRem,
        hv1, by simp only [hCond2F, Bool.false_eq_true, ↓reduceIte, hv2], ?_⟩
      rw [hEq1, hSplit2]; change _ = _; sep_perm
    · cases hR2

public section

/-- Parameterized soundness of epilogue callee-saved `LDP Xt1, Xt2, [SP], #imm` / `[SP, #imm]`
    (`checkArm64EpilogueLdpReload`) over `arm64L0MachineOpt useTpidr`. -/
public theorem checkArm64EpilogueLdpReload_soundOpt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (eaOff : Int)
    (fs : FrameState Arm64Loc) (env : List Val)
    (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (hChk : checkArm64EpilogueLdpReload cc insn st = some (eaOff, st'))
    (hSpAl : (s.sp &&& 0xf#64) == 0#64)
    (hSavedTy : ∀ l : Arm64Loc, (fs.savedPreserved l).ty = l.ty) :
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 16) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        ∃ₛ bs1 bs2 : List (BitVec 8),
          ⌜bs1.length = 8 ∧ bs2.length = 8⌝ ∗
          L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env tr' s' ∗
          AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ∗
          AtomSep.ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full bs2) := by
  cases insn with
  | ldp w signed rt1 rt2 addr =>
      cases w with
      | W32 => simp [checkArm64EpilogueLdpReload] at hChk
      | W64 =>
          cases signed with
          | true => simp [checkArm64EpilogueLdpReload] at hChk
          | false =>
              dsimp only [checkArm64EpilogueLdpReload] at hChk
              split at hChk
              · cases hChk
              · rename_i hNeRt
                have hNeRt' : rt1 ≠ rt2 := by simpa using hNeRt
                have hInfo : ∃ newSpOff isPost l1 l2 st1 st2,
                    (match addr with
                      | .PostIndex .sp imm => some (st.spOffset, st.spOffset + imm.toInt, true)
                      | .Offset .sp imm | .UnscaledOffset .sp imm => some (st.spOffset + imm.toInt, st.spOffset, false)
                      | _ => none) = some (eaOff, newSpOff, isPost) ∧
                    arm64GprLoc? rt1 = some l1 ∧
                    arm64GprLoc? rt2 = some l2 ∧
                    @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap l1 = false ∧
                    @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap l2 = false ∧
                    (isPost = true → @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp = false) ∧
                    @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [l1, l2] = true ∧
                    reloadSingleReg cc rt1 eaOff st = some st1 ∧
                    reloadSingleReg cc rt2 (eaOff + 8) st1 = some st2 ∧
                    st' = { st2 with
                      locMap :=
                        let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st2.locMap l1
                        let lm2 := @LocMap.kill Arm64Loc arm64LocDecEq lm1 l2
                        if isPost then @LocMap.kill Arm64Loc arm64LocDecEq lm2 .sp else lm2
                      spOffset := newSpOff } := by
                  have hInner : ∀ (e0 ns : Int) (ip : Bool),
                      (match arm64GprLoc? rt1, arm64GprLoc? rt2 with
                        | some l1, some l2 =>
                            if @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap l1 ||
                                @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap l2 ||
                                (ip && @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp) ||
                                !@retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [l1, l2] then
                              none
                            else match reloadSingleReg cc rt1 e0 st with
                              | none => none
                              | some st1 => match reloadSingleReg cc rt2 (e0 + 8) st1 with
                                | none => none
                                | some st2 =>
                                    let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st2.locMap l1
                                    let lm2 := @LocMap.kill Arm64Loc arm64LocDecEq lm1 l2
                                    let lm3 := if ip then @LocMap.kill Arm64Loc arm64LocDecEq lm2 .sp else lm2
                                    some (e0, { st2 with locMap := lm3, spOffset := ns })
                        | _, _ => none) = some (eaOff, st') →
                      e0 = eaOff ∧
                      ∃ l1 l2 st1 st2,
                        arm64GprLoc? rt1 = some l1 ∧ arm64GprLoc? rt2 = some l2 ∧
                        @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap l1 = false ∧
                        @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap l2 = false ∧
                        (ip = true → @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp = false) ∧
                        @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [l1, l2] = true ∧
                        reloadSingleReg cc rt1 eaOff st = some st1 ∧
                        reloadSingleReg cc rt2 (eaOff + 8) st1 = some st2 ∧
                        st' = { st2 with
                          locMap :=
                            let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st2.locMap l1
                            let lm2 := @LocMap.kill Arm64Loc arm64LocDecEq lm1 l2
                            if ip then @LocMap.kill Arm64Loc arm64LocDecEq lm2 .sp else lm2
                          spOffset := ns } := by
                    intro e0 ns ip hI
                    rcases hL1 : arm64GprLoc? rt1 with _ | l1
                    · rw [hL1] at hI; cases hI
                    · rw [hL1] at hI
                      rcases hL2 : arm64GprLoc? rt2 with _ | l2
                      · rw [hL2] at hI; cases hI
                      · rw [hL2] at hI; dsimp only at hI
                        cases hBad :
                            (@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap l1 ||
                              @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap l2 ||
                              (ip && @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp) ||
                              !@retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [l1, l2])
                        · rw [hBad] at hI; simp only [Bool.false_eq_true, ↓reduceIte] at hI
                          rcases hR1 : reloadSingleReg cc rt1 e0 st with _ | st1
                          · rw [hR1] at hI; cases hI
                          · rw [hR1] at hI; dsimp only at hI
                            rcases hR2 : reloadSingleReg cc rt2 (e0 + 8) st1 with _ | st2
                            · rw [hR2] at hI; cases hI
                            · rw [hR2] at hI; dsimp only at hI
                              simp only [Option.some.injEq, Prod.mk.injEq] at hI
                              rcases hI with ⟨rfl, rfl⟩
                              simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hBad
                              refine ⟨rfl, l1, l2, st1, st2, rfl, rfl, hBad.1.1.1, hBad.1.1.2,
                                fun hip => by subst hip; simpa using hBad.1.2, hBad.2, hR1, hR2, rfl⟩
                        · rw [hBad] at hI; simp at hI
                  cases addr with
                  | PostIndex rn imm =>
                      cases rn with
                      | sp =>
                          rcases hInner _ _ true hChk with ⟨he0, rest⟩
                          exact ⟨st.spOffset + imm.toInt, true, by
                            rcases rest with ⟨l1, l2, st1, st2, hr⟩
                            exact ⟨l1, l2, st1, st2, by simp [he0], hr⟩⟩
                      | gpr _ | xzr => cases hChk
                  | Offset rn imm | UnscaledOffset rn imm =>
                      cases rn with
                      | sp =>
                          rcases hInner _ _ false hChk with ⟨he0, rest⟩
                          exact ⟨st.spOffset, false, by
                            rcases rest with ⟨l1, l2, st1, st2, hr⟩
                            exact ⟨l1, l2, st1, st2, by simp [he0], hr⟩⟩
                      | gpr _ | xzr => cases hChk
                  | PreIndex _ _ | RegOffset _ _ _ _ => cases hChk
                rcases hInfo with ⟨newSpOff, isPost, l1, l2, st1, st2, hA, hL1, hL2,
                  hNot1, hNot2, hNotSp, hRetDisj, hR1, hR2, hSt'⟩
                have hNeLoc : l1 ≠ l2 := arm64GprLoc?_ne hL1 hL2 hNeRt'
                rcases reloadPair_borrow useTpidr cc { fs with spOffset := st.spOffset } rt1 rt2 l1 l2
                  eaOff (eaOff + 8) st st1 st2 s hL1 hL2 hNeLoc hR1 hR2 hSavedTy with
                  ⟨v1, v2, R, hv1, hv2, hBorrow⟩
                dsimp only at hv1 hv2 hBorrow
                let mc : AtomSep.SepProp := match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 16
                have hOff8 : fs.entrySp + intToBv64 (eaOff + 8) = (fs.entrySp + intToBv64 eaOff) + 8#64 :=
                  bv64_add_intToBv64_add fs.entrySp eaOff 8
                have hBorrowEq :
                    (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s) =
                    (AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 v1) ∗
                      AtomSep.ptsTo ((fs.entrySp + intToBv64 eaOff) + 8#64) .full (AsmCore.leBytes64 v2) ∗ R) :=
                  hOff8 ▸ hBorrow
                have hBorrow8 :
                    (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s) ⊢
                    (AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 v1) ∗
                      AtomSep.ptsTo ((fs.entrySp + intToBv64 eaOff) + 8#64) .full (AsmCore.leBytes64 v2) ∗ R) :=
                  hBorrowEq ▸ AtomSep.Entails.refl _
                have hBorrow8Inv :
                    (AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 v1) ∗
                      AtomSep.ptsTo ((fs.entrySp + intToBv64 eaOff) + 8#64) .full (AsmCore.leBytes64 v2) ∗ R) ⊢
                    (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s) :=
                  hBorrowEq.symm ▸ AtomSep.Entails.refl _
                have hUnpack :
                    ((AtomSep.pers ctx ∗ (arm64L0MachineOpt useTpidr).ditCtx lm) ∗ arm64ModeCtx lm ∗
                      arm64DecodedAt pc (.ldp .W64 false rt1 rt2 addr) ∗ mc ∗
                      (⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                          s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp ∧
                          s.tpidrEl0 = cfg.tlsBase⌝ ∗
                        (arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                          PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                          retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s))) ⊢
                    (⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                        s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp ∧
                        s.tpidrEl0 = cfg.tlsBase⌝ ∗
                      ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
                        arm64DecodedAt pc (.ldp .W64 false rt1 rt2 addr) ∗ mc ∗
                        arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                        AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 v1) ∗
                        AtomSep.ptsTo ((fs.entrySp + intToBv64 eaOff) + 8#64) .full (AsmCore.leBytes64 v2)) ∗
                        (AtomSep.pers ctx ∗ R))) := by
                  refine AtomSep.Entails.trans
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                        (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                          (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                            (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                              (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                                (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hBorrow8))))))) ?_
                  have hEq :
                      ((AtomSep.pers ctx ∗ (arm64L0MachineOpt useTpidr).ditCtx lm) ∗ arm64ModeCtx lm ∗
                        arm64DecodedAt pc (.ldp .W64 false rt1 rt2 addr) ∗ mc ∗
                        (⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                            s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp ∧
                            s.tpidrEl0 = cfg.tlsBase⌝ ∗
                          (arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                            AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 v1) ∗
                            AtomSep.ptsTo ((fs.entrySp + intToBv64 eaOff) + 8#64) .full (AsmCore.leBytes64 v2) ∗ R))) =
                      (⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                          s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp ∧
                          s.tpidrEl0 = cfg.tlsBase⌝ ∗
                        ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
                          arm64DecodedAt pc (.ldp .W64 false rt1 rt2 addr) ∗ mc ∗
                          arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                          AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 v1) ∗
                          AtomSep.ptsTo ((fs.entrySp + intToBv64 eaOff) + 8#64) .full (AsmCore.leBytes64 v2)) ∗
                          (AtomSep.pers ctx ∗ R))) := by sep_perm
                  rw [hEq]; exact AtomSep.Entails.refl _
                refine AtomSep.Entails.trans
                  (AtomSep.sepConj_mono (arm64_l1Ctx_elim_opt useTpidr lm ctx)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                        (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                          (arm64_l1StepRel_elim_opt useTpidr lm cfg cc { fs with spOffset := st.spOffset }
                            st.locMap st.savedMap st.retState env tr s))))) ?_
                refine AtomSep.Entails.trans hUnpack ?_
                refine AtomSep.pure_sepConj_elim_left fun ⟨hMatch, hSp, hTls⟩ => ?_
                have hLen1 : (AsmCore.leBytes64 v1).length = 8 := by simp [AsmCore.leBytes64]
                have hLen2 : (AsmCore.leBytes64 v2).length = 8 := by simp [AsmCore.leBytes64]
                have hW1 : AsmCore.word64OfBytesLE (AsmCore.leBytes64 v1) 0 = v1 :=
                  AtomSep.Pure.word64OfBytesLE_leBytes64 v1
                have hW2 : AsmCore.word64OfBytesLE (AsmCore.leBytes64 v2) 0 = v2 :=
                  AtomSep.Pure.word64OfBytesLE_leBytes64 v2
                have hRetD1 : @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc st.retState [l1] = true := by
                  cases hC : cc.callerReturnSlot <;> cases hR : st.retState <;>
                    simp_all [retAddrDisjoint]
                have hRetD2 : @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc st.retState [l2] = true := by
                  cases hC : cc.callerReturnSlot <;> cases hR : st.retState <;>
                    simp_all [retAddrDisjoint]
                have hNotSp1 : rt1 ≠ .sp := by rintro rfl; simp [arm64GprLoc?] at hL1
                have hNotSp2 : rt2 ≠ .sp := by rintro rfl; simp [arm64GprLoc?] at hL2
                have hLoc1Sp : l1 ≠ .sp := by
                  cases rt1 with
                  | sp | xzr => cases hL1
                  | gpr idx =>
                      simp only [arm64GprLoc?] at hL1
                      split at hL1
                      · cases hL1; intro h; cases h
                      · cases hL1
                have hLoc2Sp : l2 ≠ .sp := by
                  cases rt2 with
                  | sp | xzr => cases hL2
                  | gpr idx =>
                      simp only [arm64GprLoc?] at hL2
                      split at hL2
                      · cases hL2; intro h; cases h
                      · cases hL2
                have hEaAndWb :
                    AtomSep.checkAddrSPAlignedPure (AtomSep.MachineRegs.ofState s) addr = true ∧
                    (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 =
                      fs.entrySp + intToBv64 eaOff ∧
                    let rb := AtomSep.MachineRegs.ofState s
                    let rb1 := AtomSep.applyAddrWritebackPure rb (AtomSep.evalAddrModePure rb addr).2
                    let rb' := (rb1.writeReg .W64 rt1 (AsmCore.word64OfBytesLE (AsmCore.leBytes64 v1) 0)).writeReg
                      .W64 rt2 (AsmCore.word64OfBytesLE (AsmCore.leBytes64 v2) 0)
                    let s' := arm64ApplyRegs rb' s
                    @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st'.locMap env s' ∧
                    s'.sp = ({ fs with spOffset := st'.spOffset } : FrameState Arm64Loc).currentSp ∧
                    s'.tpidrEl0 = cfg.tlsBase ∧
                    Arm64Loc.readLoc s' l1 = .int .w64 v1 ∧
                    Arm64Loc.readLoc s' l2 = .int .w64 v2 ∧
                    PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s' =
                      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∧
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s' =
                      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s := by
                  have hLocMap2 : st2.locMap = st.locMap := by
                    have h1 : st1.locMap = st.locMap := by
                      dsimp only [reloadSingleReg] at hR1; rw [hL1] at hR1; dsimp only at hR1
                      split at hR1
                      · cases hR1; rfl
                      · split at hR1
                        · cases hR1; rfl
                        · cases hR1
                    have h2 : st2.locMap = st1.locMap := by
                      dsimp only [reloadSingleReg] at hR2; rw [hL2] at hR2; dsimp only at hR2
                      split at hR2
                      · cases hR2; rfl
                      · split at hR2
                        · cases hR2; rfl
                        · cases hR2
                    exact h2.trans h1
                  have hWritePair : ∀ (s0 : _root_.Arm64.State),
                      let rb0 := AtomSep.MachineRegs.ofState s0
                      let s' := arm64ApplyRegs ((rb0.writeReg .W64 rt1 v1).writeReg .W64 rt2 v2) s0
                      Arm64Loc.readLoc s' l1 = .int .w64 v1 ∧
                      Arm64Loc.readLoc s' l2 = .int .w64 v2 ∧
                      s'.sp = s0.sp ∧
                      (∀ l, l ≠ l1 → l ≠ l2 → Arm64Loc.readLoc s' l = Arm64Loc.readLoc s0 l) ∧
                      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s' =
                        PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s0 ∧
                      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s' =
                        retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s0 := by
                    intro s0
                    let s1 := arm64ApplyRegs ((AtomSep.MachineRegs.ofState s0).writeReg .W64 rt1 v1) s0
                    have hS1Of : AtomSep.MachineRegs.ofState s1 = (AtomSep.MachineRegs.ofState s0).writeReg .W64 rt1 v1 :=
                      arm64ApplyRegs_ofState _ s0
                    have hS2Eq : arm64ApplyRegs (((AtomSep.MachineRegs.ofState s0).writeReg .W64 rt1 v1).writeReg .W64 rt2 v2) s0 =
                        arm64ApplyRegs ((AtomSep.MachineRegs.ofState s1).writeReg .W64 rt2 v2) s1 := by
                      rw [hS1Of]; rfl
                    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
                    · rw [arm64ApplyRegs_readLoc, readMachineRegs_writeReg_gpr _ .W64 rt2 v2 l2 hL2 l1]
                      simp only [hNeLoc, ↓reduceIte]
                      rw [readMachineRegs_writeReg_gpr _ .W64 rt1 v1 l1 hL1 l1]
                      simp
                    · rw [arm64ApplyRegs_readLoc, readMachineRegs_writeReg_gpr _ .W64 rt2 v2 l2 hL2 l2]
                      simp
                    · have hSpLoc := arm64ApplyRegs_readLoc
                        (((AtomSep.MachineRegs.ofState s0).writeReg .W64 rt1 v1).writeReg .W64 rt2 v2) s0 .sp
                      rw [readMachineRegs_writeReg_gpr _ .W64 rt2 v2 l2 hL2 .sp] at hSpLoc
                      simp only [hLoc2Sp.symm, ↓reduceIte] at hSpLoc
                      rw [readMachineRegs_writeReg_gpr _ .W64 rt1 v1 l1 hL1 .sp] at hSpLoc
                      simp only [hLoc1Sp.symm, ↓reduceIte, Arm64Loc.readMachineRegs_ofState] at hSpLoc
                      simpa [Arm64Loc.readLoc] using hSpLoc
                    · intro l hl1 hl2
                      rw [arm64ApplyRegs_readLoc, readMachineRegs_writeReg_gpr _ .W64 rt2 v2 l2 hL2 l]
                      simp only [hl2, ↓reduceIte]
                      rw [readMachineRegs_writeReg_gpr _ .W64 rt1 v1 l1 hL1 l]
                      simp only [hl1, ↓reduceIte, Arm64Loc.readMachineRegs_ofState]
                    · rw [hS2Eq]
                      exact (preservedMap_interp_writeReg_eq useTpidr _ _ s1 .W64 rt2 v2 (fun l hl => by
                          rw [hL2] at hl; cases hl; exact hNot2) hNotSp2).trans
                        (preservedMap_interp_writeReg_eq useTpidr _ _ s0 .W64 rt1 v1 (fun l hl => by
                          rw [hL1] at hl; cases hl; exact hNot1) hNotSp1)
                    · rw [hS2Eq]
                      exact (retAddrRes_writeReg_eq useTpidr cc _ _ s1 .W64 rt2 v2 (fun l hl => by
                          rw [hL2] at hl; cases hl; exact hRetD2) hNotSp2).trans
                        (retAddrRes_writeReg_eq useTpidr cc _ _ s0 .W64 rt1 v1 (fun l hl => by
                          rw [hL1] at hl; cases hl; exact hRetD1) hNotSp1)
                  cases addr with
                  | PostIndex rn imm =>
                      cases rn with
                      | gpr _ | xzr => cases hA
                      | sp =>
                      simp only [Option.some.injEq, Prod.mk.injEq] at hA
                      rcases hA with ⟨rfl, rfl, rfl⟩
                      have hEa : s.sp = fs.entrySp + intToBv64 st.spOffset := hSp
                      let s0 := arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg64 .sp (s.sp + imm)) s
                      have hS0Of : AtomSep.MachineRegs.ofState s0 = (AtomSep.MachineRegs.ofState s).writeReg64 .sp (s.sp + imm) :=
                        arm64ApplyRegs_ofState _ s
                      have hS0Sp : s0.sp = fs.entrySp + intToBv64 (st.spOffset + imm.toInt) := by
                        rw [arm64ApplyRegs_sp, AtomSep.MachineRegs.writeReg64]
                        dsimp only
                        rw [hSp, FrameState.currentSp, bv64_add_intToBv64_add, intToBv64_toInt]
                      have hWP := hWritePair s0
                      dsimp only at hWP
                      refine ⟨by exact hSpAl,
                        by simpa [AtomSep.evalAddrModePure, AtomSep.MachineRegs.readReg64,
                          AtomSep.MachineRegs.ofState] using hEa, ?_⟩
                      dsimp only [AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure,
                        AtomSep.MachineRegs.readReg64]
                      rw [hW1, hW2]
                      have hEqS' :
                          arm64ApplyRegs ((((AtomSep.MachineRegs.ofState s).writeReg64 .sp ((AtomSep.MachineRegs.ofState s).sp + imm)).writeReg .W64 rt1 v1).writeReg .W64 rt2 v2) s =
                          arm64ApplyRegs (((AtomSep.MachineRegs.ofState s0).writeReg .W64 rt1 v1).writeReg .W64 rt2 v2) s0 := by
                        rw [hS0Of]; rfl
                      rw [hEqS']
                      refine ⟨?_, ?_, by rw [arm64ApplyRegs_tpidr, arm64ApplyRegs_tpidr]; exact hTls,
                        hWP.1, hWP.2.1, ?_, ?_⟩
                      · letI : DecidableEq Arm64Loc := arm64LocDecEq
                        simp only [hSt', ↓reduceIte, hLocMap2]
                        intro l v hlk
                        by_cases hsp' : l = .sp
                        · subst hsp'; simp [LocMap.lookup_kill_self] at hlk
                        · rw [LocMap.lookup_kill_ne _ hsp'] at hlk
                          by_cases hl2 : l = l2
                          · subst hl2; simp [LocMap.lookup_kill_self] at hlk
                          · rw [LocMap.lookup_kill_ne _ hl2] at hlk
                            by_cases hl1 : l = l1
                            · subst hl1; simp [LocMap.lookup_kill_self] at hlk
                            · rw [LocMap.lookup_kill_ne _ hl1] at hlk
                              rw [hWP.2.2.2.1 l hl1 hl2, arm64ApplyRegs_readLoc, readMachineRegs_writeReg64_sp]
                              simp only [hsp', ↓reduceIte, Arm64Loc.readMachineRegs_ofState]
                              exact hMatch l v hlk
                      · rw [hWP.2.2.1, hS0Sp]; simp only [hSt', FrameState.currentSp]
                      · rw [hWP.2.2.2.2.1]
                        exact preservedMap_interp_writeSp_of_not_hasInReg useTpidr _ _ s _ (hNotSp rfl)
                      · rw [hWP.2.2.2.2.2]
                        exact retAddrRes_writeSp_eq useTpidr cc _ _ s _
                  | Offset rn imm | UnscaledOffset rn imm =>
                      cases rn with
                      | gpr _ | xzr => cases hA
                      | sp =>
                      simp only [Option.some.injEq, Prod.mk.injEq] at hA
                      rcases hA with ⟨rfl, rfl, rfl⟩
                      have hEa : s.sp + imm = fs.entrySp + intToBv64 (st.spOffset + imm.toInt) := by
                        rw [hSp, FrameState.currentSp, bv64_add_intToBv64_add, intToBv64_toInt]
                      have hWP := hWritePair s
                      dsimp only at hWP
                      refine ⟨by exact hSpAl,
                        by simpa [AtomSep.evalAddrModePure, AtomSep.MachineRegs.readReg64,
                          AtomSep.MachineRegs.ofState] using hEa, ?_⟩
                      dsimp only [AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure]
                      rw [hW1, hW2]
                      refine ⟨?_, ?_, by rw [arm64ApplyRegs_tpidr]; exact hTls,
                        hWP.1, hWP.2.1, hWP.2.2.2.2.1, hWP.2.2.2.2.2⟩
                      · letI : DecidableEq Arm64Loc := arm64LocDecEq
                        simp only [hSt', Bool.false_eq_true, ↓reduceIte, hLocMap2]
                        intro l v hlk
                        by_cases hl2 : l = l2
                        · subst hl2; simp [LocMap.lookup_kill_self] at hlk
                        · rw [LocMap.lookup_kill_ne _ hl2] at hlk
                          by_cases hl1 : l = l1
                          · subst hl1; simp [LocMap.lookup_kill_self] at hlk
                          · rw [LocMap.lookup_kill_ne _ hl1] at hlk
                            rw [hWP.2.2.2.1 l hl1 hl2]
                            exact hMatch l v hlk
                      · rw [hWP.2.2.1]; simpa [hSt'] using hSp
                  | PreIndex _ _ | RegOffset _ _ _ _ => cases hA
                rcases hEaAndWb with ⟨hSpChk, hEaEq, hMatch', hSp', hTls', hRd1, hRd2, hPmEq, hRetEq⟩
                have hStep := arm64_ldp64_pair_wp_opt useTpidr lm (onExit := onExit) (pc := pc)
                  (ea := fs.entrySp + intToBv64 eaOff) (rt1 := rt1) (rt2 := rt2) (addr := addr)
                  (s := s) (dq := .full) (bs1 := AsmCore.leBytes64 v1) (bs2 := AsmCore.leBytes64 v2)
                  (tr := tr) hSpChk hEaEq hLen1 hLen2
                refine AtomSep.Entails.trans ((arm64L0MachineOpt useTpidr).wpAtEffAt_frame _ hStep) ?_
                refine (arm64L0MachineOpt useTpidr).wpAtEffAt_conseq (AtomSep.Entails.refl _) (AtomSep.Entails.refl _) ?_
                let rb := AtomSep.MachineRegs.ofState s
                let rb1 := AtomSep.applyAddrWritebackPure rb (AtomSep.evalAddrModePure rb addr).2
                let rb' := (rb1.writeReg .W64 rt1 (AsmCore.word64OfBytesLE (AsmCore.leBytes64 v1) 0)).writeReg
                  .W64 rt2 (AsmCore.word64OfBytesLE (AsmCore.leBytes64 v2) 0)
                let s' := arm64ApplyRegs rb' s
                let tr' := tr ++ [.pc pc, .memRead (fs.entrySp + intToBv64 eaOff) 8,
                  .memRead ((fs.entrySp + intToBv64 eaOff) + 8#64) 8]
                refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ s')
                refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ tr')
                refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ (AsmCore.leBytes64 v1))
                refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ (AsmCore.leBytes64 v2))
                refine AtomSep.pure_sepConj_intro_left ⟨hLen1, hLen2⟩ ?_
                have hReassemble :
                    ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                      AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 v1) ∗
                      AtomSep.ptsTo ((fs.entrySp + intToBv64 eaOff) + 8#64) .full (AsmCore.leBytes64 v2)) ∗
                      (AtomSep.pers ctx ∗ R)) ⊢
                    (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                      (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                        retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s)) := by
                  have hEq :
                      ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                        AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 v1) ∗
                        AtomSep.ptsTo ((fs.entrySp + intToBv64 eaOff) + 8#64) .full (AsmCore.leBytes64 v2)) ∗
                        (AtomSep.pers ctx ∗ R)) =
                      ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                        (AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 v1) ∗
                          AtomSep.ptsTo ((fs.entrySp + intToBv64 eaOff) + 8#64) .full (AsmCore.leBytes64 v2) ∗ R)) ∗
                        AtomSep.pers ctx) := by sep_perm
                  rw [hEq]
                  refine AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _) ?_
                  exact AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hBorrow8Inv)
                refine AtomSep.Entails.trans hReassemble ?_
                have hPmSp : PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s =
                    PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st'.spOffset } st.savedMap s' := by
                  rw [← hPmEq]
                  exact preservedMap_interp_spOffset_irrel useTpidr fs st.spOffset st'.spOffset st.savedMap s'
                have hRetSp : retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s =
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st'.spOffset } st.retState s' := by
                  rw [← hRetEq]
                  cases cc.callerReturnSlot <;> cases st.retState <;> rfl
                have hRes1 := (reloadSingleReg_restore useTpidr cc { fs with spOffset := st'.spOffset }
                  rt1 l1 eaOff st st1 s' v1 hL1 hR1 hv1 hRd1).2.2
                have hRes2 := (reloadSingleReg_restore useTpidr cc { fs with spOffset := st'.spOffset }
                  rt2 l2 (eaOff + 8) st1 st2 s' v2 hL2 hR2 hv2 hRd2).2.2
                dsimp only at hRes1 hRes2
                have hSt'Saved : st'.savedMap = st2.savedMap := by rw [hSt']
                have hSt'Ret : st'.retState = st2.retState := by rw [hSt']
                refine AtomSep.Entails.trans ?_
                  (AtomSep.sepConj_mono
                    (arm64_l1StepRel_intro_opt useTpidr lm cfg cc { fs with spOffset := st'.spOffset }
                      st'.locMap st'.savedMap st'.retState env tr' s')
                    (AtomSep.Entails.refl _))
                rw [hPmSp, hRetSp]
                refine AtomSep.Entails.trans
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hRes1)) ?_
                have hPermMid :
                    (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st'.spOffset } st1.savedMap s' ∗
                      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st'.spOffset } st1.retState s' ∗
                      AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 v1)) ⊢
                    (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                      AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 v1) ∗
                      (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st'.spOffset } st1.savedMap s' ∗
                        retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st'.spOffset } st1.retState s')) := by
                  have hEq :
                      (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                        PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st'.spOffset } st1.savedMap s' ∗
                        retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st'.spOffset } st1.retState s' ∗
                        AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 v1)) =
                      (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                        AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 v1) ∗
                        (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st'.spOffset } st1.savedMap s' ∗
                          retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st'.spOffset } st1.retState s')) := by sep_perm
                  rw [hEq]; exact AtomSep.Entails.refl _
                refine AtomSep.Entails.trans hPermMid ?_
                refine AtomSep.Entails.trans
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hRes2))) ?_
                rw [← hSt'Saved, ← hSt'Ret]
                have hFin :
                    (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                      AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 v1) ∗
                      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st'.spOffset } st'.savedMap s' ∗
                      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st'.spOffset } st'.retState s' ∗
                      AtomSep.ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full (AsmCore.leBytes64 v2)) ⊢
                    ((⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st'.locMap env s' ∧
                        s'.sp = ({ fs with spOffset := st'.spOffset } : FrameState Arm64Loc).currentSp ∧
                        s'.tpidrEl0 = cfg.tlsBase⌝ ∗
                      (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                        PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st'.spOffset } st'.savedMap s' ∗
                        retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st'.spOffset } st'.retState s')) ∗
                      AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 v1) ∗
                      AtomSep.ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full (AsmCore.leBytes64 v2)) := by
                  have hEq :
                      (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                        AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 v1) ∗
                        PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st'.spOffset } st'.savedMap s' ∗
                        retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st'.spOffset } st'.retState s' ∗
                        AtomSep.ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full (AsmCore.leBytes64 v2)) =
                      ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                        PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st'.spOffset } st'.savedMap s' ∗
                        retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st'.spOffset } st'.retState s') ∗
                        AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 v1) ∗
                        AtomSep.ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full (AsmCore.leBytes64 v2)) := by sep_perm
                  rw [hEq]
                  exact AtomSep.sepConj_mono
                    (AtomSep.pure_sepConj_intro_left ⟨hMatch', hSp', hTls'⟩ (AtomSep.Entails.refl _))
                    (AtomSep.Entails.refl _)
                exact hFin
  | _ => simp [checkArm64EpilogueLdpReload] at hChk

/-- Soundness of epilogue callee-saved `LDP Xt1, Xt2, [SP], #imm` / `[SP, #imm]`
    (`checkArm64EpilogueLdpReload`): borrows the two `.spilled` 8-byte stack slots from
    `PreservedMap.interp`/`retAddrRes`, steps hardware `LDP` via `arm64_ldp64_pair_wp`, restores
    both registers to `.inReg` via `PreservedMap.reload` / `retAddrRes_reload`, updates `spOffset`
    on `.PostIndex`, and returns ownership of the two released 8-byte stack slots for frame
    reclamation (both `.erased` and `.traced`). -/
public theorem checkArm64EpilogueLdpReload_sound
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (eaOff : Int)
    (fs : FrameState Arm64Loc) (env : List Val)
    (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (hChk : checkArm64EpilogueLdpReload cc insn st = some (eaOff, st'))
    (hSpAl : (s.sp &&& 0xf#64) == 0#64)
    (hSavedTy : ∀ l : Arm64Loc, (fs.savedPreserved l).ty = l.ty) :
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 16) ∗
      L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s) ⊢
    arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        ∃ₛ bs1 bs2 : List (BitVec 8),
          ⌜bs1.length = 8 ∧ bs2.length = 8⌝ ∗
          L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env tr' s' ∗
          AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ∗
          AtomSep.ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full bs2) :=
  checkArm64EpilogueLdpReload_soundOpt true lm ctx cfg cc onExit pc insn st st' eaOff fs env tr s hChk hSpAl hSavedTy

end

/-! ## 6. Unified Memory & Frame Instruction Checker (`checkArm64MemInsn` & Soundness) -/

private theorem arm64EmitLeak_memRead_to_credits (lm : LeakModel) (ea : BitVec 64) (w : MemW) :
    arm64V4Arch.emitLeak lm (.memRead ea w) ⊢
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits w.bytes) := by
  cases lm
  · exact AtomSep.Entails.refl _
  · exact AtomSep.sepConj_elim_left _ _

private theorem arm64EmitLeak_memWrite_to_credits (lm : LeakModel) (ea : BitVec 64) (w : MemW) :
    arm64V4Arch.emitLeak lm (.memWrite ea w) ⊢
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits w.bytes) := by
  cases lm
  · exact AtomSep.Entails.refl _
  · exact AtomSep.sepConj_elim_left _ _

private theorem arm64ApplyRegs_comp (rb1 rb2 : AtomSep.MachineRegs) (s : _root_.Arm64.State) :
    arm64ApplyRegs rb2 (arm64ApplyRegs rb1 s) = arm64ApplyRegs rb2 s := by
  rfl

private theorem elim_pure_at_8 {A1 A2 A3 A4 A5 A6 A7 B C : AtomSep.SepProp} {P : Prop}
    (h : P → (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ B) ⊢ C) :
    (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ (⌜P⌝ ∗ B)) ⊢ C := by
  refine AtomSep.Entails.trans
    (entails_of_eq (Q := ⌜P⌝ ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ B)) (by sep_perm)) ?_
  exact AtomSep.pure_sepConj_elim_left h

private theorem elim_pure_at_5 {A1 A2 A3 A4 B C : AtomSep.SepProp} {P : Prop}
    (h : P → (A1 ∗ A2 ∗ A3 ∗ A4 ∗ B) ⊢ C) :
    (A1 ∗ A2 ∗ A3 ∗ A4 ∗ (⌜P⌝ ∗ B)) ⊢ C := by
  refine AtomSep.Entails.trans
    (entails_of_eq (Q := ⌜P⌝ ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ B)) (by sep_perm)) ?_
  exact AtomSep.pure_sepConj_elim_left h

private theorem pack32_extract_lo (v1 v2 : BitVec 64) :
    (((v1 &&& 0xffffffff#64) ||| (v2 <<< 32#64)).extractLsb' 0 32) = v1.truncate 32 := by
  have hMaskAll : ∀ i : Fin 32, (0xffffffff#64).getLsbD i.val = true := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hMask : (0xffffffff#64).getLsbD i = true := hMaskAll ⟨i, hi⟩
  have hSh : (v2 <<< 32#64).getLsbD i = false := by
    simp [BitVec.getLsbD_shiftLeft, show ¬ (32 ≤ i) by omega]
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.truncate, BitVec.getLsbD_setWidth, Nat.zero_add, hMask, hSh, hi,
    Bool.and_true, Bool.or_false, decide_true, Bool.true_and]

private theorem pack32_extract_hi (v1 v2 : BitVec 64) :
    (((v1 &&& 0xffffffff#64) ||| (v2 <<< 32#64)).extractLsb' 32 32) = v2.truncate 32 := by
  have hMaskAll : ∀ i : Fin 32, (0xffffffff#64).getLsbD (32 + i.val) = false := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hMask : (0xffffffff#64).getLsbD (32 + i) = false := hMaskAll ⟨i, hi⟩
  have hSh : (v2 <<< 32#64).getLsbD (32 + i) = v2.getLsbD i := by
    rw [show v2 <<< 32#64 = v2 <<< (32 : Nat) from rfl, BitVec.getLsbD_shiftLeft]
    simp only [show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega,
      decide_true, decide_false, Bool.not_false, Bool.true_and, Nat.add_sub_cancel_left]
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.truncate, BitVec.getLsbD_setWidth, hMask, hSh, hi,
    Bool.and_false, Bool.false_or, decide_true, Bool.true_and]

private theorem leBytes64_pack32 (v1 v2 : BitVec 64) :
    AsmCore.leBytes64 ((v1 &&& 0xffffffff#64) ||| (v2 <<< 32#64)) =
      AsmCore.leBytes32 (v1.truncate 32) ++ AsmCore.leBytes32 (v2.truncate 32) := by
  rw [AtomSep.leBytes64_eq_append32, pack32_extract_lo, pack32_extract_hi]

private theorem word64_truncate32_eq_word32_lo {bs : List (BitVec 8)} (hlen : bs.length = 8) :
    (AsmCore.word64OfBytesLE bs 0).truncate 32 = AsmCore.word32OfBytesLE bs 0 := by
  have hbs : bs = AsmCore.leBytes64 (AsmCore.word64OfBytesLE bs 0) := by
    have h1 := (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)).symm
    simpa [← hlen] using h1
  have hR : AsmCore.word32OfBytesLE bs 0 = (AsmCore.word64OfBytesLE bs 0).extractLsb' 0 32 := by
    calc AsmCore.word32OfBytesLE bs 0
        = AsmCore.word32OfBytesLE (AsmCore.leBytes64 (AsmCore.word64OfBytesLE bs 0)) 0 := by rw [← hbs]
      _ = AsmCore.word32OfBytesLE (AsmCore.leBytes32 ((AsmCore.word64OfBytesLE bs 0).extractLsb' 0 32) ++
            AsmCore.leBytes32 ((AsmCore.word64OfBytesLE bs 0).extractLsb' 32 32)) 0 := by
          rw [AtomSep.leBytes64_eq_append32]
      _ = (AsmCore.word64OfBytesLE bs 0).extractLsb' 0 32 := AtomSep.word32OfBytesLE_append_leBytes32_zero _ _
  rw [hR]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, hi]

private theorem word64_shr32_truncate32_eq_word32_hi {bs : List (BitVec 8)} (hlen : bs.length = 8) :
    ((AsmCore.word64OfBytesLE bs 0) >>> (32#64).toNat).truncate 32 = AsmCore.word32OfBytesLE bs 4 := by
  have hbs : bs = AsmCore.leBytes64 (AsmCore.word64OfBytesLE bs 0) := by
    have h1 := (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)).symm
    simpa [← hlen] using h1
  have hR : AsmCore.word32OfBytesLE bs 4 = (AsmCore.word64OfBytesLE bs 0).extractLsb' 32 32 := by
    calc AsmCore.word32OfBytesLE bs 4
        = AsmCore.word32OfBytesLE (AsmCore.leBytes64 (AsmCore.word64OfBytesLE bs 0)) 4 := by rw [← hbs]
      _ = AsmCore.word32OfBytesLE (AsmCore.leBytes32 ((AsmCore.word64OfBytesLE bs 0).extractLsb' 0 32) ++
            AsmCore.leBytes32 ((AsmCore.word64OfBytesLE bs 0).extractLsb' 32 32)) 4 := by
          rw [AtomSep.leBytes64_eq_append32]
      _ = (AsmCore.word64OfBytesLE bs 0).extractLsb' 32 32 := by
          rw [AtomSep.word32OfBytesLE_append_leBytes32_four, AtomSep.Pure.word32OfBytesLE_leBytes32]
  rw [hR]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.getLsbD_ushiftRight, hi]

public section

/-- Update `locMap` and `spOffset` for an optional address writeback (`.PreIndex` / `.PostIndex`). -/
@[expose] public def checkAddrWbUpdate (cc : CallConv Arm64Loc) (st : Arm64StepState)
    (addr : AddrMode) (lmCur : LocMap Arm64Loc) (wbVar? : Option VarId) :
    Option (LocMap Arm64Loc × Int) :=
  match addr, wbVar? with
  | .PreIndex base imm, some wbV | .PostIndex base imm, some wbV =>
      match base with
      | .sp =>
          if @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp then none
          else some (@LocMap.set Arm64Loc arm64LocDecEq lmCur .sp wbV, st.spOffset + imm.toInt)
      | .xzr => some (lmCur, st.spOffset)
      | .gpr idx =>
          match arm64GprLoc? (.gpr idx) with
          | none => some (lmCur, st.spOffset)
          | some loc =>
              if canClobberLoc cc st loc then
                some (@LocMap.set Arm64Loc arm64LocDecEq lmCur loc wbV, st.spOffset)
              else none
  | .Offset _ _, none | .UnscaledOffset _ _, none | .RegOffset _ _ _ _, none =>
      some (lmCur, st.spOffset)
  | _, _ => none

/-- Update `locMap` for writing a GPR destination `rt` (`rt ≠ .sp`). -/
@[expose] public def checkGprWriteUpdate (cc : CallConv Arm64Loc) (st : Arm64StepState)
    (rt : Reg) (lmCur : LocMap Arm64Loc) (valVar : VarId) : Option (LocMap Arm64Loc) :=
  match rt with
  | .sp => none
  | .xzr => some lmCur
  | .gpr idx =>
      match arm64GprLoc? (.gpr idx) with
      | none => some lmCur
      | some loc =>
          if canClobberLoc cc st loc then
            some (@LocMap.set Arm64Loc arm64LocDecEq lmCur loc valVar)
          else none

end

private theorem canClobberLoc_split {cc : CallConv Arm64Loc} {st : Arm64StepState} {loc : Arm64Loc}
    (h : canClobberLoc cc st loc = true) :
    @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap loc = false ∧
    @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc st.retState [loc] = true := by
  simp only [canClobberLoc, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h

private def WbEnvMatch (wbVar? : Option VarId) (wb : Option (Reg × BitVec 64)) (env : List Val) : Prop :=
  match wbVar?, wb with
  | none, none => True
  | some wv, some (_, wbVal) => envGet env wv = .int .w64 wbVal
  | _, _ => False

private theorem checkAddrWbUpdate_sound
    (useTpidr : Bool) (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc) (st : Arm64StepState)
    (addr : AddrMode) (lmCur lm' : LocMap Arm64Loc) (spOff' : Int)
    (wbVar? : Option VarId) (env' : List Val) (s : _root_.Arm64.State)
    (hUpd : checkAddrWbUpdate cc st addr lmCur wbVar? = some (lm', spOff'))
    (hMatch : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lmCur env' s)
    (hSp : s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp)
    (hWbMatch : WbEnvMatch wbVar? (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 env') :
    let rb1 := AtomSep.applyAddrWritebackPure (AtomSep.MachineRegs.ofState s)
      (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2
    let s1 := arm64ApplyRegs rb1 s
    @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm' env' s1 ∧
    s1.sp = ({ fs with spOffset := spOff' } : FrameState Arm64Loc).currentSp ∧
    s1.tpidrEl0 = s.tpidrEl0 ∧
    PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := spOff' } st.savedMap s1 =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∧
    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := spOff' } st.retState s1 =
      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s := by
  letI : DecidableEq Arm64Loc := arm64LocDecEq
  have hPrePost : ∀ (base : Reg) (imm : BitVec 64) (wbV : VarId),
      (match base with
        | .sp =>
            if @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp then none
            else some (@LocMap.set Arm64Loc arm64LocDecEq lmCur .sp wbV, st.spOffset + imm.toInt)
        | .xzr => some (lmCur, st.spOffset)
        | .gpr idx =>
            match arm64GprLoc? (.gpr idx) with
            | none => some (lmCur, st.spOffset)
            | some loc =>
                if canClobberLoc cc st loc then
                  some (@LocMap.set Arm64Loc arm64LocDecEq lmCur loc wbV, st.spOffset)
                else none) = some (lm', spOff') →
      envGet env' wbV = .int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 base + imm) →
      let s1 := arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg64 base
        ((AtomSep.MachineRegs.ofState s).readReg64 base + imm)) s
      @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm' env' s1 ∧
      s1.sp = ({ fs with spOffset := spOff' } : FrameState Arm64Loc).currentSp ∧
      s1.tpidrEl0 = s.tpidrEl0 ∧
      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := spOff' } st.savedMap s1 =
        PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∧
      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := spOff' } st.retState s1 =
        retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s := by
    intro base imm wbV hB hEnvWb
    cases base with
    | sp =>
        dsimp only at hB
        cases hHas : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp
        · rw [hHas] at hB; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hB
          rcases hB with ⟨rfl, rfl⟩
          have hSpVal : (AtomSep.MachineRegs.ofState s).readReg64 .sp + imm = s.sp + imm := rfl
          rw [hSpVal] at hEnvWb ⊢
          refine ⟨?_, ?_, arm64ApplyRegs_tpidr _ s, ?_, ?_⟩
          · intro l v hlk
            by_cases hl : l = .sp
            · subst hl
              rw [LocMap.lookup_set_self] at hlk; cases hlk
              rw [arm64ApplyRegs_readLoc, readMachineRegs_writeReg64_sp]
              simp only [↓reduceIte, hEnvWb]
            · rw [LocMap.lookup_set_ne _ _ hl] at hlk
              rw [arm64ApplyRegs_readLoc, readMachineRegs_writeReg64_sp]
              simp only [hl, ↓reduceIte, Arm64Loc.readMachineRegs_ofState]
              exact hMatch l v hlk
          · rw [arm64ApplyRegs_sp, AtomSep.MachineRegs.writeReg64]
            dsimp only
            rw [hSp, FrameState.currentSp, FrameState.currentSp, bv64_add_intToBv64_add, intToBv64_toInt]
          · rw [preservedMap_interp_spOffset_irrel useTpidr fs (st.spOffset + imm.toInt) st.spOffset]
            exact preservedMap_interp_writeSp_of_not_hasInReg useTpidr _ _ s _ hHas
          · change retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState _ = _
            exact retAddrRes_writeSp_eq useTpidr cc _ _ s _
        · rw [hHas] at hB; simp at hB
    | xzr =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hB
        rcases hB with ⟨rfl, rfl⟩
        have hNoop : (AtomSep.MachineRegs.ofState s).writeReg64 .xzr
            ((AtomSep.MachineRegs.ofState s).readReg64 .xzr + imm) = AtomSep.MachineRegs.ofState s :=
          readMachineRegs_writeReg_xzr _ .W64 .xzr _ rfl (by decide)
        rw [hNoop]
        refine ⟨fun l v hlk => by rw [readLoc_eq_of_arm64ApplyRegs_ofState]; exact hMatch l v hlk,
          by rw [arm64ApplyRegs_sp]; exact hSp, arm64ApplyRegs_tpidr _ s,
          preservedMap_interp_congr_readLoc useTpidr _ _ _ _ (readLoc_eq_of_arm64ApplyRegs_ofState s),
          retAddrRes_congr_readLoc useTpidr cc _ _ _ _ (readLoc_eq_of_arm64ApplyRegs_ofState s)⟩
    | gpr idx =>
        dsimp only at hB
        rcases hLoc : arm64GprLoc? (.gpr idx) with _ | loc
        · rw [hLoc] at hB; simp only [Option.some.injEq, Prod.mk.injEq] at hB
          rcases hB with ⟨rfl, rfl⟩
          have hNoop : (AtomSep.MachineRegs.ofState s).writeReg64 (.gpr idx)
              ((AtomSep.MachineRegs.ofState s).readReg64 (.gpr idx) + imm) = AtomSep.MachineRegs.ofState s :=
            readMachineRegs_writeReg_xzr _ .W64 (.gpr idx) _ hLoc (by intro h; cases h)
          rw [hNoop]
          refine ⟨fun l v hlk => by rw [readLoc_eq_of_arm64ApplyRegs_ofState]; exact hMatch l v hlk,
            by rw [arm64ApplyRegs_sp]; exact hSp, arm64ApplyRegs_tpidr _ s,
            preservedMap_interp_congr_readLoc useTpidr _ _ _ _ (readLoc_eq_of_arm64ApplyRegs_ofState s),
            retAddrRes_congr_readLoc useTpidr cc _ _ _ _ (readLoc_eq_of_arm64ApplyRegs_ofState s)⟩
        · rw [hLoc] at hB; dsimp only at hB
          cases hClob : canClobberLoc cc st loc
          · rw [hClob] at hB; simp at hB
          · rw [hClob] at hB; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hB
            rcases hB with ⟨rfl, rfl⟩
            rcases canClobberLoc_split hClob with ⟨hNotIn, hRetD⟩
            have hW64 : (AtomSep.MachineRegs.ofState s).writeReg64 (.gpr idx)
                ((AtomSep.MachineRegs.ofState s).readReg64 (.gpr idx) + imm) =
                (AtomSep.MachineRegs.ofState s).writeReg .W64 (.gpr idx)
                  ((AtomSep.MachineRegs.ofState s).readReg64 (.gpr idx) + imm) := rfl
            have hLocNeSp : loc ≠ .sp := by
              simp only [arm64GprLoc?] at hLoc; split at hLoc
              · cases hLoc; intro h; cases h
              · cases hLoc
            refine ⟨?_, ?_, arm64ApplyRegs_tpidr _ s, ?_, ?_⟩
            · intro l v hlk
              by_cases hl : l = loc
              · subst l
                rw [LocMap.lookup_set_self] at hlk; cases hlk
                rw [hW64, arm64ApplyRegs_readLoc, readMachineRegs_writeReg_gpr _ .W64 (.gpr idx) _ loc hLoc loc]
                simp only [↓reduceIte, hEnvWb]
              · rw [LocMap.lookup_set_ne _ _ hl] at hlk
                rw [hW64, arm64ApplyRegs_readLoc, readMachineRegs_writeReg_gpr _ .W64 (.gpr idx) _ loc hLoc l]
                simp only [hl, ↓reduceIte, Arm64Loc.readMachineRegs_ofState]
                exact hMatch l v hlk
            · have hSpLoc := arm64ApplyRegs_readLoc
                ((AtomSep.MachineRegs.ofState s).writeReg .W64 (.gpr idx)
                  ((AtomSep.MachineRegs.ofState s).readReg64 (.gpr idx) + imm)) s .sp
              rw [readMachineRegs_writeReg_gpr _ .W64 (.gpr idx) _ loc hLoc .sp] at hSpLoc
              simp only [hLocNeSp.symm, ↓reduceIte, Arm64Loc.readMachineRegs_ofState] at hSpLoc
              rw [hW64]; simpa [Arm64Loc.readLoc, hSp] using hSpLoc
            · rw [hW64]
              exact preservedMap_interp_writeReg_eq useTpidr _ _ s .W64 (.gpr idx) _ (fun l hl => by
                rw [hLoc] at hl; cases hl; exact hNotIn) (by intro h; cases h)
            · rw [hW64]
              exact retAddrRes_writeReg_eq useTpidr cc _ _ s .W64 (.gpr idx) _ (fun l hl => by
                rw [hLoc] at hl; cases hl; exact hRetD) (by intro h; cases h)
  cases addr with
  | Offset _ _ | UnscaledOffset _ _ | RegOffset _ _ _ _ =>
      cases wbVar? with
      | some _ => cases hUpd
      | none =>
          simp only [checkAddrWbUpdate, Option.some.injEq, Prod.mk.injEq] at hUpd
          rcases hUpd with ⟨rfl, rfl⟩
          dsimp only [AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure]
          refine ⟨fun l v hlk => by rw [readLoc_eq_of_arm64ApplyRegs_ofState]; exact hMatch l v hlk,
            by rw [arm64ApplyRegs_sp]; exact hSp, arm64ApplyRegs_tpidr _ s,
            preservedMap_interp_congr_readLoc useTpidr _ _ _ _ (readLoc_eq_of_arm64ApplyRegs_ofState s),
            retAddrRes_congr_readLoc useTpidr cc _ _ _ _ (readLoc_eq_of_arm64ApplyRegs_ofState s)⟩
  | PreIndex base imm | PostIndex base imm =>
      cases wbVar? with
      | none => cases hUpd
      | some wbV =>
          simp only [checkAddrWbUpdate] at hUpd
          dsimp only [WbEnvMatch, AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure] at hWbMatch ⊢
          exact hPrePost base imm wbV hUpd hWbMatch

private theorem checkGprWriteUpdate_sound
    (useTpidr : Bool) (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc) (st : Arm64StepState)
    (w : RegWidth) (rt : Reg) (lmCur lm' : LocMap Arm64Loc) (valVar : VarId)
    (env' : List Val) (s1 : _root_.Arm64.State) (rawVal : BitVec 64)
    (hUpd : checkGprWriteUpdate cc st rt lmCur valVar = some lm')
    (hMatch : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lmCur env' s1)
    (hVal : envGet env' valVar =
      .int .w64 (match w with | .W64 => rawVal | .W32 => (rawVal.truncate 32).zeroExtend 64)) :
    let s' := arm64ApplyRegs ((AtomSep.MachineRegs.ofState s1).writeReg w rt rawVal) s1
    @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm' env' s' ∧
    s'.sp = s1.sp ∧
    s'.tpidrEl0 = s1.tpidrEl0 ∧
    PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s' =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s1 ∧
    retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s' =
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s1 := by
  letI : DecidableEq Arm64Loc := arm64LocDecEq
  cases rt with
  | sp => cases hUpd
  | xzr =>
      simp only [checkGprWriteUpdate, Option.some.injEq] at hUpd; subst hUpd
      have hNoop := readMachineRegs_writeReg_xzr (AtomSep.MachineRegs.ofState s1) w .xzr rawVal rfl (by decide)
      dsimp only; rw [hNoop]
      refine ⟨fun l v hlk => by rw [readLoc_eq_of_arm64ApplyRegs_ofState]; exact hMatch l v hlk,
        arm64ApplyRegs_sp _ s1, arm64ApplyRegs_tpidr _ s1,
        preservedMap_interp_congr_readLoc useTpidr _ _ _ _ (readLoc_eq_of_arm64ApplyRegs_ofState s1),
        retAddrRes_congr_readLoc useTpidr cc _ _ _ _ (readLoc_eq_of_arm64ApplyRegs_ofState s1)⟩
  | gpr idx =>
      simp only [checkGprWriteUpdate] at hUpd
      rcases hLoc : arm64GprLoc? (.gpr idx) with _ | loc
      · rw [hLoc] at hUpd; simp only [Option.some.injEq] at hUpd; subst hUpd
        have hNoop := readMachineRegs_writeReg_xzr (AtomSep.MachineRegs.ofState s1) w (.gpr idx) rawVal hLoc (by intro h; cases h)
        dsimp only; rw [hNoop]
        refine ⟨fun l v hlk => by rw [readLoc_eq_of_arm64ApplyRegs_ofState]; exact hMatch l v hlk,
          arm64ApplyRegs_sp _ s1, arm64ApplyRegs_tpidr _ s1,
          preservedMap_interp_congr_readLoc useTpidr _ _ _ _ (readLoc_eq_of_arm64ApplyRegs_ofState s1),
          retAddrRes_congr_readLoc useTpidr cc _ _ _ _ (readLoc_eq_of_arm64ApplyRegs_ofState s1)⟩
      · rw [hLoc] at hUpd; dsimp only at hUpd
        cases hClob : canClobberLoc cc st loc
        · rw [hClob] at hUpd; simp at hUpd
        · rw [hClob] at hUpd; simp only [↓reduceIte, Option.some.injEq] at hUpd; subst hUpd
          rcases canClobberLoc_split hClob with ⟨hNotIn, hRetD⟩
          have hLocNeSp : loc ≠ .sp := by
            simp only [arm64GprLoc?] at hLoc; split at hLoc
            · cases hLoc; intro h; cases h
            · cases hLoc
          refine ⟨?_, ?_, arm64ApplyRegs_tpidr _ s1, ?_, ?_⟩
          · intro l v hlk
            by_cases hl : l = loc
            · subst l
              rw [LocMap.lookup_set_self] at hlk; cases hlk
              rw [arm64ApplyRegs_readLoc, readMachineRegs_writeReg_gpr _ w (.gpr idx) rawVal loc hLoc loc]
              simp only [↓reduceIte, hVal]
            · rw [LocMap.lookup_set_ne _ _ hl] at hlk
              rw [arm64ApplyRegs_readLoc, readMachineRegs_writeReg_gpr _ w (.gpr idx) rawVal loc hLoc l]
              simp only [hl, ↓reduceIte, Arm64Loc.readMachineRegs_ofState]
              exact hMatch l v hlk
          · have hSpLoc := arm64ApplyRegs_readLoc
              ((AtomSep.MachineRegs.ofState s1).writeReg w (.gpr idx) rawVal) s1 .sp
            rw [readMachineRegs_writeReg_gpr _ w (.gpr idx) rawVal loc hLoc .sp] at hSpLoc
            simp only [hLocNeSp.symm, ↓reduceIte, Arm64Loc.readMachineRegs_ofState] at hSpLoc
            simpa [Arm64Loc.readLoc] using hSpLoc
          · exact preservedMap_interp_writeReg_eq useTpidr _ _ s1 w (.gpr idx) rawVal (fun l hl => by
              rw [hLoc] at hl; cases hl; exact hNotIn) (by intro h; cases h)
          · exact retAddrRes_writeReg_eq useTpidr cc _ _ s1 w (.gpr idx) rawVal (fun l hl => by
              rw [hLoc] at hl; cases hl; exact hRetD) (by intro h; cases h)

public section

/-- Decidable checker for scalar loads (`.ldr w sz signed rt addr`: `LDR`/`LDRB`/`LDRH`/`LDRSW`/`LDRSB`/`LDRSH`). -/
@[expose] public def checkLdrInsn (cc : CallConv Arm64Loc) (w : RegWidth) (sz : MemWidth)
    (signed : Bool) (rt : Reg) (addr : AddrMode) (st : Arm64StepState) (ops : List Op) :
    Option Arm64StepState :=
  match checkAddrOps st addr (arm64MemWidthToMemW sz) ops with
  | none => none
  | some res =>
      let extOps := loadExtOps w sz signed
      let expected := [.load (arm64MemWidthToMemW sz) res.eaVar] ++ extOps
      if arm64OpsEq res.restOps expected then
        let totalShift := res.pushed + 1 + extOps.length
        match checkAddrWbUpdate cc st addr (LocMap.shift st.locMap totalShift)
            (res.wbVar?.map (· + (1 + extOps.length))) with
        | none => none
        | some (lm1, spOff1) =>
            match checkGprWriteUpdate cc st rt lm1 0 with
            | none => none
            | some lm2 => some { st with locMap := lm2, spOffset := spOff1 }
      else none

/-- Helper computing truncation prefix and operand indices for `checkStrInsn`. -/
@[expose] public def strTruncInfo (sz : MemWidth) (eaVar vVar : VarId) (kv : Nat) :
    List Op × Nat × VarId × VarId :=
  match sz with
  | .X64 => ([], 0, vVar, eaVar + kv)
  | _ => ([.pure (.trunc .w64 (arm64MemWidthToW sz)) [vVar]], 1, 0, eaVar + kv + 1)

/-- Decidable checker for scalar stores (`.str sz rt addr`: `STR`/`STRB`/`STRH`). -/
@[expose] public def checkStrInsn (cc : CallConv Arm64Loc) (sz : MemWidth)
    (rt : Reg) (addr : AddrMode) (st : Arm64StepState) (ops : List Op) :
    Option Arm64StepState :=
  match checkAddrOps st addr (arm64MemWidthToMemW sz) ops with
  | none => none
  | some res =>
      match lookupRegOps (LocMap.shift st.locMap res.pushed) rt with
      | none => none
      | some (vOps, kv, vVar) =>
          let ti := strTruncInfo sz res.eaVar vVar kv
          let expected := vOps ++ ti.1 ++ [.store (arm64MemWidthToMemW sz) ti.2.2.2 ti.2.2.1]
          if arm64OpsEq res.restOps expected then
            let totalShift := res.pushed + kv + ti.2.1
            match checkAddrWbUpdate cc st addr (LocMap.shift st.locMap totalShift)
                (res.wbVar?.map (· + (kv + ti.2.1))) with
            | none => none
            | some (lm1, spOff1) => some { st with locMap := lm1, spOffset := spOff1 }
          else none

/-- Decidable checker for 32-bit pair loads (`LDP Wt1, Wt2, addr` and `LDPSW Xt1, Xt2, addr`),
    lowering to a single 64-bit `Op.load .w64` plus low/high 32-bit unpack. -/
@[expose] public def checkLdp32Insn (cc : CallConv Arm64Loc) (w : RegWidth) (signed : Bool)
    (rt1 rt2 : Reg) (addr : AddrMode) (st : Arm64StepState) (ops : List Op) :
    Option Arm64StepState :=
  if !((w == .W32 && !signed) || (w == .W64 && signed)) then none
  else
    match checkAddrOps st addr .w64 ops with
    | none => none
    | some res =>
        let extOp : CorePureOp := if signed then .sext .w32 .w64 else .zext .w32 .w64
        let expected : List Op :=
          [ .load .w64 res.eaVar,
            .pure (.trunc .w64 .w32) [0],
            .pure extOp [0],
            .pure (.const .w64 32#64) [],
            .pure (.bin .lshr .w64) [3, 0],
            .pure (.trunc .w64 .w32) [0],
            .pure extOp [0] ]
        if arm64OpsEq res.restOps expected then
          match checkAddrWbUpdate cc st addr (LocMap.shift st.locMap (res.pushed + 7))
              (res.wbVar?.map (· + 7)) with
          | none => none
          | some (lm1, spOff1) =>
              match checkGprWriteUpdate cc st rt1 lm1 4 with
              | none => none
              | some lm2 =>
                  match checkGprWriteUpdate cc st rt2 lm2 0 with
                  | none => none
                  | some lm3 => some { st with locMap := lm3, spOffset := spOff1 }
        else none

/-- Decidable checker for 32-bit pair stores (`STP Wt1, Wt2, addr`), packing the two 32-bit words
    into a single 64-bit `Op.store .w64`. -/
@[expose] public def checkStp32Insn (cc : CallConv Arm64Loc) (rt1 rt2 : Reg) (addr : AddrMode)
    (st : Arm64StepState) (ops : List Op) : Option Arm64StepState :=
  match checkAddrOps st addr .w64 ops with
  | none => none
  | some res =>
      match lookupRegOps (LocMap.shift st.locMap res.pushed) rt1 with
      | none => none
      | some (v1Ops, k1, v1Var) =>
          match lookupRegOps (LocMap.shift st.locMap (res.pushed + k1)) rt2 with
          | none => none
          | some (v2Ops, k2, v2Var) =>
              let v1' := v1Var + k2
              let ea' := res.eaVar + k1 + k2
              let packTail : List Op :=
                [ .pure (.const .w64 0xffffffff#64) [],
                  .pure (.bin .and .w64) [v1' + 1, 0],
                  .pure (.const .w64 32#64) [],
                  .pure (.bin .shl .w64) [v2Var + 3, 0],
                  .pure (.bin .or .w64) [2, 0],
                  .store .w64 (ea' + 5) 0 ]
              if arm64OpsEq res.restOps (v1Ops ++ v2Ops ++ packTail) then
                let totalShift := res.pushed + k1 + k2 + 5
                match checkAddrWbUpdate cc st addr (LocMap.shift st.locMap totalShift)
                    (res.wbVar?.map (· + (k1 + k2 + 5))) with
                | none => none
                | some (lm1, spOff1) => some { st with locMap := lm1, spOffset := spOff1 }
              else none

/-- Decidable checker for multi-SP prologue/epilogue adjustments (`SUB SP, SP, #imm` /
    `ADD SP, SP, #imm`) with zero IR ops (`ops = []`). -/
@[expose] public def checkSpAdjustInsn (op : AddSubOp) (imm12 : BitVec 12) (shift12 : Bool)
    (st : Arm64StepState) (ops : List Op) : Option Arm64StepState :=
  if !ops.isEmpty then none
  else if @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp then none
  else
    let imm64 : BitVec 64 :=
      if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
    match op with
    | .SUB =>
        some { st with
          locMap := @LocMap.kill Arm64Loc arm64LocDecEq st.locMap .sp
          spOffset := st.spOffset - (imm64.toNat : Int) }
    | .ADD =>
        some { st with
          locMap := @LocMap.kill Arm64Loc arm64LocDecEq st.locMap .sp
          spOffset := st.spOffset + (imm64.toNat : Int) }
    | .ADDS | .SUBS => none

/-- Number of SSA values pushed by `natAlignAssertOps _ sz`. -/
@[expose] public def natAlignAssertPushed (sz : MemWidth) : Nat :=
  match sz with | .B8 => 0 | _ => 4

/-- Decidable checker for Load-Exclusive (`LDXR` / `LDAXR`) → `Op.loadAtm`. -/
@[expose] public def checkLdxrInsn (cc : CallConv Arm64Loc) (sz : MemWidth) (acq : Bool)
    (rn rt : Reg) (st : Arm64StepState) (ops : List Op) : Option Arm64StepState :=
  match lookupRegOps st.locMap rn with
  | none => none
  | some (bOps, kb, bVar) =>
      let (spOps, ks, bVar1) := baseSpOps rn bVar
      let alOps := natAlignAssertOps bVar1 sz
      let ka := natAlignAssertPushed sz
      let bVar2 := bVar1 + ka
      let ord : AtomOrd := if acq then .acquire else .relaxed
      let extOps := loadExtOps (ldxrRegWidth sz) sz false
      let expected := bOps ++ spOps ++ alOps ++ [.loadAtm (arm64MemWidthToMemW sz) ord bVar2] ++ extOps
      if arm64OpsEq ops expected then
        let totalShift := kb + ks + ka + 1 + extOps.length
        match checkGprWriteUpdate cc st rt (LocMap.shift st.locMap totalShift) 0 with
        | none => none
        | some lm1 => some { st with locMap := lm1 }
      else none

/-- Decidable checker for Load-Acquire (`LDAR` / `LDARB` / `LDARH`) → `Op.loadAtm _ .acquire`. -/
@[expose] public def checkLdarInsn (cc : CallConv Arm64Loc) (sz : MemWidth)
    (rn rt : Reg) (st : Arm64StepState) (ops : List Op) : Option Arm64StepState :=
  match lookupRegOps st.locMap rn with
  | none => none
  | some (bOps, kb, bVar) =>
      let (spOps, ks, bVar1) := baseSpOps rn bVar
      let alOps := natAlignAssertOps bVar1 sz
      let ka := natAlignAssertPushed sz
      let bVar2 := bVar1 + ka
      let extOps := loadExtOps (ldxrRegWidth sz) sz false
      let expected := bOps ++ spOps ++ alOps ++ [.loadAtm (arm64MemWidthToMemW sz) .acquire bVar2] ++ extOps
      if arm64OpsEq ops expected then
        let totalShift := kb + ks + ka + 1 + extOps.length
        match checkGprWriteUpdate cc st rt (LocMap.shift st.locMap totalShift) 0 with
        | none => none
        | some lm1 => some { st with locMap := lm1 }
      else none

/-- Decidable checker for Store-Release (`STLR` / `STLRB` / `STLRH`) → `Op.storeAtm _ .release`. -/
@[expose] public def checkStlrInsn (sz : MemWidth)
    (rn rt : Reg) (st : Arm64StepState) (ops : List Op) : Option Arm64StepState :=
  match lookupRegOps st.locMap rn with
  | none => none
  | some (bOps, kb, bVar) =>
      let spInfo := baseSpOps rn bVar
      let alOps := natAlignAssertOps spInfo.2.2 sz
      let ka := natAlignAssertPushed sz
      let bVar2 := spInfo.2.2 + ka
      match lookupRegOps (LocMap.shift st.locMap (kb + spInfo.2.1 + ka)) rt with
      | none => none
      | some (vOps, kv, vVar) =>
          let ti := strTruncInfo sz bVar2 vVar kv
          let expected :=
            bOps ++ spInfo.1 ++ alOps ++ vOps ++ ti.1 ++
              [.storeAtm (arm64MemWidthToMemW sz) .release ti.2.2.2 ti.2.2.1]
          if arm64OpsEq ops expected then
            let totalShift := kb + spInfo.2.1 + ka + kv + ti.2.1
            some { st with locMap := LocMap.shift st.locMap totalShift }
          else none

/-- Decidable L1 instruction checker for store-exclusive (`STXR*` / `STLXR*`) across all 4
    `MemWidth`s (`.B8`, `.H16`, `.W32`, `.X64`): lowers to base lookup, SP + natural alignment
    assertions, value lookup + optional truncation, `Op.storeExcl`, and boolean-to-status-code
    conversion (`0#64` on success, `1#64` on failure) written into `rs` at 32-bit width (`W32`). -/
@[expose] public def checkArm64StxrInsn
    (_lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : _root_.Arm64.Instr) (st : Arm64StepState) (ops : List Op) : Option Arm64StepState :=
  match insn with
  | .stxr sz rel rs rn rt =>
      match lookupRegOps st.locMap rn with
      | none => none
      | some (bOps, kb, bVar) =>
          let spInfo := baseSpOps rn bVar
          let alOps := natAlignAssertOps spInfo.2.2 sz
          let ka := natAlignAssertPushed sz
          let bVar2 := spInfo.2.2 + ka
          match lookupRegOps (LocMap.shift st.locMap (kb + spInfo.2.1 + ka)) rt with
          | none => none
          | some (vOps, kv, vVar) =>
              let ti := strTruncInfo sz bVar2 vVar kv
              let ord : AtomOrd := if rel then .release else .relaxed
              let expected :=
                bOps ++ spInfo.1 ++ alOps ++ vOps ++ ti.1 ++
                  [ .storeExcl (arm64MemWidthToMemW sz) ord ti.2.2.2 ti.2.2.1,
                    .pure (.const .w64 0#64) [],
                    .pure (.const .w64 1#64) [],
                    .pure (.select (.int .w64)) [2, 1, 0] ]
              if arm64OpsEq ops expected then
                let totalShift := kb + spInfo.2.1 + ka + kv + ti.2.1 + 4
                match checkGprWriteUpdate cc st rs (LocMap.shift st.locMap totalShift) 0 with
                | some lm1 => some { st with locMap := lm1 }
                | none => none
              else none
  | _ => none

/-- Decidable checker for Compare-and-Swap (`CAS*` / `CASB*` / `CASH*`) → `Op.casAtm`
    (gated on `lm == .erased`, since `CAS*` is outside `FEAT_DIT`). -/
@[expose] public def checkCasInsn (lm : LeakModel) (cc : CallConv Arm64Loc) (sz : MemWidth)
    (acq rel : Bool) (rs rn rt : Reg) (st : Arm64StepState) (ops : List Op) :
    Option Arm64StepState :=
  match lm with
  | .traced => none
  | .erased =>
    match lookupRegOps st.locMap rn with
    | none => none
    | some (bOps, kb, bVar) =>
        let spInfo := baseSpOps rn bVar
        let alOps := natAlignAssertOps spInfo.2.2 sz
        let ka := natAlignAssertPushed sz
        let bVar2 := spInfo.2.2 + ka
        match lookupRegOps (LocMap.shift st.locMap (kb + spInfo.2.1 + ka)) rs with
        | none => none
        | some (eOps, ke, eVar0) =>
            let eTi := strTruncInfo sz bVar2 eVar0 ke
            match lookupRegOps (LocMap.shift st.locMap (kb + spInfo.2.1 + ka + ke + eTi.2.1)) rt with
            | none => none
            | some (dOps, kd, dVar0) =>
                let dTi := strTruncInfo sz eTi.2.2.2 dVar0 kd
                let eVar2 := eTi.2.2.1 + kd + dTi.2.1
                let ordSucc := acqRelToAtomOrd acq rel
                let ordFail : AtomOrd := if acq then .acquire else .relaxed
                let extOps := loadExtOps (ldxrRegWidth sz) sz false
                let expected :=
                  bOps ++ spInfo.1 ++ alOps ++ eOps ++ eTi.1 ++ dOps ++ dTi.1 ++
                    [.casAtm (arm64MemWidthToMemW sz) ordSucc ordFail dTi.2.2.2 eVar2 dTi.2.2.1] ++
                    extOps
                if arm64OpsEq ops expected then
                  let totalShift := kb + spInfo.2.1 + ka + ke + eTi.2.1 + kd + dTi.2.1 + 1 + extOps.length
                  match checkGprWriteUpdate cc st rs (LocMap.shift st.locMap totalShift) 0 with
                  | none => none
                  | some lm1 => some { st with locMap := lm1 }
                else none

/-- Decidable checker for LSE atomic read-modify-write / swap (`SWP*`, `LDADD*`, `LDCLR*`,
    `LDEOR*`, `LDSET*`, `LDSMAX*`, `LDSMIN*`, `LDUMAX*`, `LDUMIN*`) → `Op.rmwAtm`
    (gated on `lm == .erased`). -/
@[expose] public def checkAtomicRmwInsn (lm : LeakModel) (cc : CallConv Arm64Loc) (op : AtomicOp)
    (sz : MemWidth) (acq rel : Bool) (rs rn rt : Reg) (st : Arm64StepState) (ops : List Op) :
    Option Arm64StepState :=
  match lm with
  | .traced => none
  | .erased =>
    match lookupRegOps st.locMap rn with
    | none => none
    | some (bOps, kb, bVar) =>
        let spInfo := baseSpOps rn bVar
        let alOps := natAlignAssertOps spInfo.2.2 sz
        let ka := natAlignAssertPushed sz
        let bVar2 := spInfo.2.2 + ka
        match lookupRegOps (LocMap.shift st.locMap (kb + spInfo.2.1 + ka)) rs with
        | none => none
        | some (vOps, kv, vVar) =>
            let ti := strTruncInfo sz bVar2 vVar kv
            let clrOps : List Op :=
              if op == .CLR then [.pure (.un .not (arm64MemWidthToW sz)) [ti.2.2.1]] else []
            let kc : Nat := if op == .CLR then 1 else 0
            let vVar2 : VarId := if op == .CLR then 0 else ti.2.2.1
            let eaVar2 : VarId := ti.2.2.2 + kc
            let ord := acqRelToAtomOrd acq rel
            let extOps := loadExtOps (ldxrRegWidth sz) sz false
            let expected :=
              bOps ++ spInfo.1 ++ alOps ++ vOps ++ ti.1 ++ clrOps ++
                [.rmwAtm (atomicOpToRmwOp op) (arm64MemWidthToMemW sz) ord eaVar2 vVar2] ++
                extOps
            if arm64OpsEq ops expected then
              let totalShift := kb + spInfo.2.1 + ka + kv + ti.2.1 + kc + 1 + extOps.length
              match checkGprWriteUpdate cc st rt (LocMap.shift st.locMap totalShift) 0 with
              | none => none
              | some lm1 => some { st with locMap := lm1 }
            else none

/-- Decidable checker for PC-relative `ADR` / `ADRP` → `CorePureOp.const` or guarded `CorePureOp.symAddr`. -/
@[expose] public def checkAdrInsn (cc : CallConv Arm64Loc) (pc : BitVec 64) (page : Bool)
    (rd : Reg) (offset : BitVec 64) (st : Arm64StepState) (ops : List Op) :
    Option Arm64StepState :=
  let target : BitVec 64 := (if page then pc &&& 0xfffffffffffff000#64 else pc) + offset
  match ops with
  | [.pure (.const .w64 c) []] =>
      if c == target then
        match checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 1) 0 with
        | none => none
        | some lm1 => some { st with locMap := lm1 }
      else none
  | [.pure (.symAddr _ _) [], .pure (.const .w64 c) [], .pure (.cmp .eq .w64) [1, 0], .assert 0] =>
      if c == target then
        match checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 3) 2 with
        | none => none
        | some lm1 => some { st with locMap := lm1 }
      else none
  | _ => none

/-- Decidable checker for AArch64 memory, stack-frame, atomic, and PC-relative instructions
    (`LDR*`, `STR*`, 32-bit `LDP`/`LDPSW`/`STP`, multi-SP `SUB`/`ADD SP`, `LDXR*`/`LDAXR*`,
    `LDAR*`/`STLR*`, `STXR*`/`STLXR*`, `CAS*`, `SWP*`/`LD<op>*`, and `ADR`/`ADRP`). -/
@[expose] public def checkArm64MemInsn (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr) (st : Arm64StepState) (ops : List Op) :
    Option Arm64StepState :=
  match insn with
  | .ldr w sz signed rt addr => checkLdrInsn cc w sz signed rt addr st ops
  | .str sz rt addr => checkStrInsn cc sz rt addr st ops
  | .ldp w signed rt1 rt2 addr => checkLdp32Insn cc w signed rt1 rt2 addr st ops
  | .stp .W32 rt1 rt2 addr => checkStp32Insn cc rt1 rt2 addr st ops
  | .addSubImm .W64 op .sp .sp imm12 shift12 => checkSpAdjustInsn op imm12 shift12 st ops
  | .ldxr sz acq rn rt => checkLdxrInsn cc sz acq rn rt st ops
  | .ldarStlr sz true rn rt => checkLdarInsn cc sz rn rt st ops
  | .ldarStlr sz false rn rt => checkStlrInsn sz rn rt st ops
  | .stxr sz rel rs rn rt => checkArm64StxrInsn lm cc (.stxr sz rel rs rn rt) st ops
  | .cas sz acq rel rs rn rt => checkCasInsn lm cc sz acq rel rs rn rt st ops
  | .atomicRmw op sz acq rel rs rn rt => checkAtomicRmwInsn lm cc op sz acq rel rs rn rt st ops
  | .adr page rd offset => checkAdrInsn cc pc page rd offset st ops
  | _ => none

end

private theorem arm64_insnSimOk_intro_opt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc nextPc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (ops : List Op)
    (hBody : ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (fs : FrameState Arm64Loc) (env : List Val)
      (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
      (k : List Val → AtomSep.SepProp),
      @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s →
      s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp →
      s.tpidrEl0 = cfg.tlsBase →
      (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
        arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
        PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗
          k env')) :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc nextPc insn st st' ops := by
  intro envCtx cfg fs onExit env tr s k
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono (arm64_l1Ctx_elim_opt useTpidr lm ctx)
      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
        (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
          (AtomSep.sepConj_mono
            (arm64_l1StepRel_elim_opt useTpidr lm cfg cc { fs with spOffset := st.spOffset }
              st.locMap st.savedMap st.retState env tr s)
            (AtomSep.Entails.refl _))))) ?_
  have hReorg :
      ((AtomSep.pers ctx ∗ (arm64L0MachineOpt useTpidr).ditCtx lm) ∗
        arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
        (⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
            s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp ∧
            s.tpidrEl0 = cfg.tlsBase⌝ ∗
          (arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
            PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
            retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s)) ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
      (⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
          s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp ∧
          s.tpidrEl0 = cfg.tlsBase⌝ ∗
        (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
          arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
          PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
          retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
          wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k)) := by
    have hEq :
        ((AtomSep.pers ctx ∗ (arm64L0MachineOpt useTpidr).ditCtx lm) ∗
          arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
          (⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
              s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp ∧
              s.tpidrEl0 = cfg.tlsBase⌝ ∗
            (arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
              PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
              retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s)) ∗
          wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) =
        ((⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
            s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp ∧
            s.tpidrEl0 = cfg.tlsBase⌝ ∗
          (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
            arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
            PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
            retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
            wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k)) ∗ AtomSep.pers ctx) := by sep_perm
    rw [hEq]; exact AtomSep.sepConj_elim_left _ _
  refine AtomSep.Entails.trans hReorg ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨hMatch, hSp, hTls⟩ => ?_
  exact hBody envCtx cfg onExit fs env tr s k hMatch hSp hTls

private theorem arm64_insnSimOk_intro
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc nextPc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (ops : List Op)
    (hBody : ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (fs : FrameState Arm64Loc) (env : List Val)
      (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
      (k : List Val → AtomSep.SepProp),
      @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s →
      s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp →
      s.tpidrEl0 = cfg.tlsBase →
      (arm64ModeCtx lm ∗ arm64L0Machine.ditCtx lm ∗ arm64DecodedAt pc insn ∗
        arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr ∗
        PreservedMap.interp arm64L0Machine { fs with spOffset := st.spOffset } st.savedMap s ∗
        retAddrRes arm64L0Machine cc { fs with spOffset := st.spOffset } st.retState s ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
      arm64L0Machine.wpAtEffAt onExit pc nextPc
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗
          k env')) :
    Arm64InsnSimOk lm ctx cc pc nextPc insn st st' ops :=
  arm64_insnSimOk_intro_opt true lm ctx cc pc nextPc insn st st' ops hBody

private theorem arm64_step_post_intro_opt
    (useTpidr : Bool) (lm : LeakModel) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (fs : FrameState Arm64Loc) (st' : Arm64StepState)
    (s' : _root_.Arm64.State) (env' : List Val) (tr' : List (AsmCore.Effect RegWidth))
    (k : List Val → AtomSep.SepProp)
    (hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st'.locMap env' s')
    (hSp' : s'.sp = ({ fs with spOffset := st'.spOffset } : FrameState Arm64Loc).currentSp)
    (hTls' : s'.tpidrEl0 = cfg.tlsBase) :
    (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st'.spOffset } st'.savedMap s' ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st'.spOffset } st'.retState s' ∗
      k env') ⊢
    (∃ₛ s'' : _root_.Arm64.State, ∃ₛ env'' : List Val, ∃ₛ tr'' : List (AsmCore.Effect RegWidth),
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
        st'.locMap st'.savedMap st'.retState env'' tr'' s'' ∗
      k env'') := by
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ s')
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ env')
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ tr')
  refine AtomSep.Entails.trans ?_
    (AtomSep.sepConj_mono
      (arm64_l1StepRel_intro_opt useTpidr lm cfg cc { fs with spOffset := st'.spOffset }
        st'.locMap st'.savedMap st'.retState env' tr' s')
      (AtomSep.Entails.refl _))
  have hEq :
      (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
        PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st'.spOffset } st'.savedMap s' ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st'.spOffset } st'.retState s' ∗
        k env') =
      ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
        PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st'.spOffset } st'.savedMap s' ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st'.spOffset } st'.retState s') ∗
        k env') := by sep_perm
  rw [hEq]
  exact AtomSep.sepConj_mono
    (AtomSep.pure_sepConj_intro_left ⟨hMatch', hSp', hTls'⟩ (AtomSep.Entails.refl _))
    (AtomSep.Entails.refl _)

private theorem arm64_wpAtEffAt_load_branch
    {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea : BitVec 64} {n : Nat} {P Q : AtomSep.SepProp}
    {k : List (BitVec 8) → AtomSep.SepProp}
    (hPts : ∀ (dq : AtomSep.Dfrac) (bs : List (BitVec 8)),
      bs.length = n →
      (P ∗ AtomSep.ptsTo ea dq bs ∗ (AtomSep.ptsTo ea dq bs -∗ k bs)) ⊢
        (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q) :
    (P ∗
      ((∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8),
          ⌜bs.length = n⌝ ∗ AtomSep.ptsTo ea dq bs ∗ (AtomSep.ptsTo ea dq bs -∗ k bs)) ∨ₛ
       (AtomSep.ptsToUninit ea n ∗
          ∀ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ -∗ AtomSep.ptsTo ea .full bs -∗ k bs))) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q := by
  refine AtomSep.Entails.trans (entails_of_eq (Q :=
    ((∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8),
        ⌜bs.length = n⌝ ∗ AtomSep.ptsTo ea dq bs ∗ (AtomSep.ptsTo ea dq bs -∗ k bs)) ∨ₛ
     (AtomSep.ptsToUninit ea n ∗
        ∀ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ -∗ AtomSep.ptsTo ea .full bs -∗ k bs)) ∗ P)
    (by sep_perm)) ?_
  rw [AtomSep.sepOr_sepConj_left]
  refine AtomSep.sepOr_elim ?_ ?_
  · simp only [AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun dq => AtomSep.sepExists_elim fun bs => ?_
    refine AtomSep.Entails.trans (entails_of_eq (Q :=
      ⌜bs.length = n⌝ ∗ (P ∗ AtomSep.ptsTo ea dq bs ∗ (AtomSep.ptsTo ea dq bs -∗ k bs)))
      (by sep_perm)) ?_
    exact AtomSep.pure_sepConj_elim_left (hPts dq bs)
  · refine AtomSep.Entails.trans (entails_of_eq (Q :=
      AtomSep.ptsToUninit ea n ∗
      (P ∗ ∀ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ -∗ AtomSep.ptsTo ea .full bs -∗ k bs))
      (by sep_perm)) ?_
    change _ ⊢ AtomSep.Effects.WpAtEff onExit pc (fun pc' => ⌜pc' = nextPc⌝ ∗ Q)
    refine AtomSep.Effects.WpAtEff.materialize_uninit ea n fun bs hLen => ?_
    have hInst := AtomSep.sepForall_elim
      (fun bs' : List (BitVec 8) => ⌜bs'.length = n⌝ -∗ AtomSep.ptsTo ea .full bs' -∗ k bs') bs
    have hPureElim :
        (∀ₛ bs' : List (BitVec 8), ⌜bs'.length = n⌝ -∗ AtomSep.ptsTo ea .full bs' -∗ k bs') ⊢
          (AtomSep.ptsTo ea .full bs -∗ k bs) :=
      AtomSep.Entails.trans (AtomSep.pure_sepConj_intro_left hLen hInst)
        (AtomSep.Entails.trans
          (entails_of_eq (Q := (⌜bs.length = n⌝ -∗ AtomSep.ptsTo ea .full bs -∗ k bs) ∗ ⌜bs.length = n⌝)
            (by sep_perm))
          (AtomSep.sepImp_elim (AtomSep.Entails.refl _)))
    refine AtomSep.Entails.trans (entails_of_eq (Q :=
      P ∗ AtomSep.ptsTo ea .full bs ∗
      (∀ₛ bs' : List (BitVec 8), ⌜bs'.length = n⌝ -∗ AtomSep.ptsTo ea .full bs' -∗ k bs'))
      (by sep_perm)) ?_
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
        (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hPureElim)) ?_
    exact hPts .full bs hLen

private theorem checkLdrInsn_sound
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (w : RegWidth) (sz : MemWidth) (signed : Bool) (rt : Reg) (addr : AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkLdrInsn cc w sz signed rt addr st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.ldr w sz signed rt addr) st st' ops := by
  dsimp only [checkLdrInsn] at hChk
  rcases hAddr : checkAddrOps st addr (arm64MemWidthToMemW sz) ops with _ | res
  · rw [hAddr] at hChk; cases hChk
  · rw [hAddr] at hChk; dsimp only at hChk
    cases hEq : arm64OpsEq res.restOps ([.load (arm64MemWidthToMemW sz) res.eaVar] ++ loadExtOps w sz signed)
    · rw [hEq] at hChk; simp at hChk
    · rw [hEq] at hChk; simp only [↓reduceIte] at hChk
      have hRest : res.restOps = [.load (arm64MemWidthToMemW sz) res.eaVar] ++ loadExtOps w sz signed :=
        by simpa using hEq
      rcases hWb : checkAddrWbUpdate cc st addr
          (LocMap.shift st.locMap (res.pushed + 1 + (loadExtOps w sz signed).length))
          (res.wbVar?.map (· + (1 + (loadExtOps w sz signed).length))) with _ | ⟨lm1, spOff1⟩
      · rw [hWb] at hChk; cases hChk
      · rw [hWb] at hChk; dsimp only at hChk
        rcases hGpr : checkGprWriteUpdate cc st rt lm1 0 with _ | lm2
        · rw [hGpr] at hChk; cases hChk
        · rw [hGpr] at hChk; simp only [Option.some.injEq] at hChk; subst hChk
          refine arm64_insnSimOk_intro_opt useTpidr lm ctx cc pc (pc + 4#64) (.ldr w sz signed rt addr) st _ ops
            fun envCtx cfg onExit fs env tr s k hMatch hSp hTls => ?_
          let mc : AtomSep.SepProp := match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits sz.bytes
          have hAddrWp := wpOps_checkAddrOps lm envCtx cfg fs.ab onExit st addr (arm64MemWidthToMemW sz)
            ops res env s hMatch hAddr k
          rcases hEvalAddr : AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr with ⟨ea0, wb0⟩
          dsimp only at hAddrWp; rw [hEvalAddr] at hAddrWp; dsimp only at hAddrWp
          refine AtomSep.Entails.trans
            (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                        (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hAddrWp))))))) ?_
          simp only [AtomSep.sepExists_sepConj_right]
          refine AtomSep.sepExists_elim fun pAddr => ?_
          refine elim_pure_at_8 fun ⟨hLenAddr, hEaEnv, hSpChk, hWbEnv⟩ => ?_
          have hLoadUnfold :
              wpOps arm64V4Arch lm envCtx cfg fs.ab onExit res.restOps (pAddr ++ env) k ⊢
                (mc ∗
                  ((∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8),
                      ⌜bs.length = sz.bytes⌝ ∗ AtomSep.ptsTo ea0 dq bs ∗
                      (AtomSep.ptsTo ea0 dq bs -∗
                        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit (loadExtOps w sz signed)
                          (Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pAddr ++ env)) k)) ∨ₛ
                   (AtomSep.ptsToUninit ea0 sz.bytes ∗
                      ∀ₛ bs : List (BitVec 8), ⌜bs.length = sz.bytes⌝ -∗
                        AtomSep.ptsTo ea0 .full bs -∗
                        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit (loadExtOps w sz signed)
                          (Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pAddr ++ env)) k))) := by
            rw [hRest, arm64_wpOps_append]
            simp only [wpOps, wpOp, hEaEnv, Val.as64, arm64MemWidthToMemW_bytes]
            have hCr := arm64EmitLeak_memRead_to_credits lm ea0 (arm64MemWidthToMemW sz)
            rw [arm64MemWidthToMemW_bytes] at hCr
            exact AtomSep.sepConj_mono hCr (AtomSep.Entails.refl _)
          refine AtomSep.Entails.trans
            (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                        (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hLoadUnfold))))))) ?_
          refine AtomSep.Entails.trans (entails_of_eq (Q :=
            (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.ldr w sz signed rt addr) ∗
              arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
              PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
              retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗ mc) ∗
            ((∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8),
                ⌜bs.length = sz.bytes⌝ ∗ AtomSep.ptsTo ea0 dq bs ∗
                (AtomSep.ptsTo ea0 dq bs -∗
                  wpOps arm64V4Arch lm envCtx cfg fs.ab onExit (loadExtOps w sz signed)
                    (Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pAddr ++ env)) k)) ∨ₛ
             (AtomSep.ptsToUninit ea0 sz.bytes ∗
                ∀ₛ bs : List (BitVec 8), ⌜bs.length = sz.bytes⌝ -∗
                  AtomSep.ptsTo ea0 .full bs -∗
                  wpOps arm64V4Arch lm envCtx cfg fs.ab onExit (loadExtOps w sz signed)
                    (Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pAddr ++ env)) k)))
            (by sep_perm)) ?_
          refine arm64_wpAtEffAt_load_branch fun dq bs hLenBs => ?_
          have hPullBs :
              ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.ldr w sz signed rt addr) ∗
                arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗ mc) ∗
                AtomSep.ptsTo ea0 dq bs ∗
                (AtomSep.ptsTo ea0 dq bs -∗
                  wpOps arm64V4Arch lm envCtx cfg fs.ab onExit (loadExtOps w sz signed)
                    (Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pAddr ++ env)) k)) ⊢
              ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.ldr w sz signed rt addr) ∗
                mc ∗ arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗ AtomSep.ptsTo ea0 dq bs) ∗
                (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                  (AtomSep.ptsTo ea0 dq bs -∗
                    wpOps arm64V4Arch lm envCtx cfg fs.ab onExit (loadExtOps w sz signed)
                      (Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pAddr ++ env)) k))) :=
            entails_of_eq (by sep_perm)
          refine AtomSep.Entails.trans hPullBs ?_
          let rb := AtomSep.MachineRegs.ofState s
          let rb1 := AtomSep.applyAddrWritebackPure rb wb0
          let rawVal := AtomSep.decodeMemSizedPure sz signed bs 0
          let rb' := rb1.writeReg w rt rawVal
          have hStep := arm64_step_mem_read_wp_opt useTpidr lm (onExit := onExit) (pc := pc) (nextPc := pc + 4#64)
            (ea := ea0) (insn := .ldr w sz signed rt addr) (s := s) (rb' := rb') (dq := dq)
            (width := sz.bytes) (bs := bs) (tr := tr) (effs := [.memRead ea0 sz.bytes])
            (by simpa [AtomSep.checkMemSPAligned] using hSpChk)
            (by dsimp only [AtomSep.evalMemReadAddr?]; rw [hEvalAddr])
            hLenBs
            (by dsimp only [AtomSep.evalMemReadFinish?]; rw [hEvalAddr])
            (by dsimp only [AtomSep.Effects.evalMemReadEff?]; rw [hEvalAddr])
            rfl rfl
          refine AtomSep.Entails.trans ((arm64L0MachineOpt useTpidr).wpAtEffAt_frame _ hStep) ?_
          refine (arm64L0MachineOpt useTpidr).wpAtEffAt_conseq (AtomSep.Entails.refl _) (AtomSep.Entails.refl _) ?_
          -- Restore ptsTo into continuation wand, then run loadExtOps
          have hApplyWand :
              ((arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
                (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memRead ea0 sz.bytes]) ∗
                AtomSep.ptsTo ea0 dq bs) ∗
                (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                  (AtomSep.ptsTo ea0 dq bs -∗
                    wpOps arm64V4Arch lm envCtx cfg fs.ab onExit (loadExtOps w sz signed)
                      (Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pAddr ++ env)) k))) ⊢
              (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
                (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memRead ea0 sz.bytes]) ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                wpOps arm64V4Arch lm envCtx cfg fs.ab onExit (loadExtOps w sz signed)
                  (Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pAddr ++ env)) k) := by
            have hEqW :
                ((arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
                  (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memRead ea0 sz.bytes]) ∗
                  AtomSep.ptsTo ea0 dq bs) ∗
                  (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                    (AtomSep.ptsTo ea0 dq bs -∗
                      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit (loadExtOps w sz signed)
                        (Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pAddr ++ env)) k))) =
                (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
                  (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memRead ea0 sz.bytes]) ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                  ((AtomSep.ptsTo ea0 dq bs -∗
                    wpOps arm64V4Arch lm envCtx cfg fs.ab onExit (loadExtOps w sz signed)
                      (Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pAddr ++ env)) k) ∗
                    AtomSep.ptsTo ea0 dq bs)) := by sep_perm
            rw [hEqW]
            exact AtomSep.sepConj_mono (AtomSep.Entails.refl _)
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _) (AtomSep.sepImp_elim (AtomSep.Entails.refl _)))))
          refine AtomSep.Entails.trans hApplyWand ?_
          have hExt := wpOps_loadExtOps lm envCtx cfg fs.ab onExit w sz signed bs (pAddr ++ env) k
          refine AtomSep.Entails.trans
            (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hExt)))) ?_
          simp only [AtomSep.sepExists_sepConj_right]
          refine AtomSep.sepExists_elim fun pExt => ?_
          refine elim_pure_at_5 fun ⟨hLenExt, hRes0⟩ => ?_
          let env' := pExt ++ Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pAddr ++ env)
          have hEnvSplit : env' = (pExt ++ [Val.decodeLE (arm64MemWidthToMemW sz) bs] ++ pAddr) ++ env := by
            simp [env', List.append_assoc]
          have hShiftLen : (pExt ++ [Val.decodeLE (arm64MemWidthToMemW sz) bs] ++ pAddr).length =
              res.pushed + 1 + (loadExtOps w sz signed).length := by
            simp only [List.length_append, List.length_singleton, hLenExt, hLenAddr]; omega
          have hMatchShift : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
              (LocMap.shift st.locMap (res.pushed + 1 + (loadExtOps w sz signed).length)) env' s := by
            letI : DecidableEq Arm64Loc := arm64LocDecEq
            rw [hEnvSplit, ← hShiftLen]
            exact LocMap.envMatches_shift hMatch
          have hWbEnv' : WbEnvMatch (res.wbVar?.map (· + (1 + (loadExtOps w sz signed).length)))
              (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 env' := by
            rw [hEvalAddr]; dsimp only [WbEnvMatch]
            cases hW0 : res.wbVar? with
            | none =>
                cases hWb0 : wb0 with
                | none => trivial
                | some p => rw [hW0, hWb0] at hWbEnv; exact hWbEnv
            | some wv =>
                cases hWb0 : wb0 with
                | none => rw [hW0, hWb0] at hWbEnv; exact hWbEnv
                | some p =>
                    rw [hW0, hWb0] at hWbEnv; dsimp only [Option.map] at hWbEnv ⊢
                    have hPreLen : (pExt ++ [Val.decodeLE (arm64MemWidthToMemW sz) bs]).length =
                        1 + (loadExtOps w sz signed).length := by simp [hLenExt]; omega
                    have hSplit2 : env' = (pExt ++ [Val.decodeLE (arm64MemWidthToMemW sz) bs]) ++ (pAddr ++ env) := by
                      simp [env', List.append_assoc]
                    rw [hSplit2, ← hPreLen, envGet_append_shift]
                    exact hWbEnv
          have hWbRes := checkAddrWbUpdate_sound useTpidr cc fs st addr
            (LocMap.shift st.locMap (res.pushed + 1 + (loadExtOps w sz signed).length))
            lm1 spOff1 (res.wbVar?.map (· + (1 + (loadExtOps w sz signed).length))) env' s
            hWb hMatchShift hSp hWbEnv'
          dsimp only at hWbRes
          rw [hEvalAddr] at hWbRes
          dsimp only at hWbRes
          let s1 := arm64ApplyRegs rb1 s
          have hS1Of : AtomSep.MachineRegs.ofState s1 = rb1 := arm64ApplyRegs_ofState rb1 s
          have hGprRes := checkGprWriteUpdate_sound useTpidr cc { fs with spOffset := spOff1 } st w rt lm1 lm2 0
            env' s1 rawVal hGpr hWbRes.1 hRes0
          dsimp only at hGprRes
          have hS'Eq : arm64ApplyRegs rb' s = arm64ApplyRegs ((AtomSep.MachineRegs.ofState s1).writeReg w rt rawVal) s1 := by
            rw [hS1Of]; exact (arm64ApplyRegs_comp rb1 rb' s).symm
          have hPmEq : PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s =
              PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := spOff1 } st.savedMap (arm64ApplyRegs rb' s) := by
            rw [hS'Eq]; exact (hGprRes.2.2.2.1.trans hWbRes.2.2.2.1).symm
          have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s =
              retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := spOff1 } st.retState (arm64ApplyRegs rb' s) := by
            rw [hS'Eq]; exact (hGprRes.2.2.2.2.trans hWbRes.2.2.2.2).symm
          have hPmMono :
              (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
                (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memRead ea0 sz.bytes]) ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                k env') ⊢
              (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
                (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memRead ea0 sz.bytes]) ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := spOff1 } st.savedMap (arm64ApplyRegs rb' s) ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := spOff1 } st.retState (arm64ApplyRegs rb' s) ∗
                k env') :=
            AtomSep.sepConj_mono (AtomSep.Entails.refl _)
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (hPmEq ▸ AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (hRetEq ▸ AtomSep.Entails.refl _) (AtomSep.Entails.refl _))))
          refine AtomSep.Entails.trans hPmMono ?_
          exact arm64_step_post_intro_opt useTpidr lm cfg cc fs { st with locMap := lm2, spOffset := spOff1 }
            (arm64ApplyRegs rb' s) env' (tr ++ [.pc pc, .memRead ea0 sz.bytes]) k
            (hS'Eq ▸ hGprRes.1) (by rw [hS'Eq, hGprRes.2.1, hWbRes.2.1])
            (by rw [hS'Eq, hGprRes.2.2.1, hWbRes.2.2.1, hTls])

private theorem checkStrInsn_sound
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (sz : MemWidth) (rt : Reg) (addr : AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkStrInsn cc sz rt addr st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.str sz rt addr) st st' ops := by
  dsimp only [checkStrInsn] at hChk
  rcases hAddr : checkAddrOps st addr (arm64MemWidthToMemW sz) ops with _ | res
  · rw [hAddr] at hChk; cases hChk
  · rw [hAddr] at hChk; dsimp only at hChk
    rcases hRt : lookupRegOps (LocMap.shift st.locMap res.pushed) rt with _ | ⟨vOps, kv, vVar⟩
    · rw [hRt] at hChk; cases hChk
    · rw [hRt] at hChk; dsimp only at hChk
      let truncInfo := strTruncInfo sz res.eaVar vVar kv
      cases hEq : arm64OpsEq res.restOps (vOps ++ truncInfo.1 ++ [.store (arm64MemWidthToMemW sz) truncInfo.2.2.2 truncInfo.2.2.1])
      · rw [hEq] at hChk; simp at hChk
      · rw [hEq] at hChk; simp only [↓reduceIte] at hChk
        have hRest : res.restOps = vOps ++ truncInfo.1 ++ [.store (arm64MemWidthToMemW sz) truncInfo.2.2.2 truncInfo.2.2.1] :=
          by simpa using hEq
        rcases hWb : checkAddrWbUpdate cc st addr
            (LocMap.shift st.locMap (res.pushed + kv + truncInfo.2.1))
            (res.wbVar?.map (· + (kv + truncInfo.2.1))) with _ | ⟨lm1, spOff1⟩
        · rw [hWb] at hChk; cases hChk
        · rw [hWb] at hChk; simp only [Option.some.injEq] at hChk; subst hChk
          refine arm64_insnSimOk_intro_opt useTpidr lm ctx cc pc (pc + 4#64) (.str sz rt addr) st _ ops
            fun envCtx cfg onExit fs env tr s k hMatch hSp hTls => ?_
          let mc : AtomSep.SepProp := match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits sz.bytes
          have hAddrWp := wpOps_checkAddrOps lm envCtx cfg fs.ab onExit st addr (arm64MemWidthToMemW sz)
            ops res env s hMatch hAddr k
          rcases hEvalAddr : AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr with ⟨ea0, wb0⟩
          dsimp only at hAddrWp; rw [hEvalAddr] at hAddrWp; dsimp only at hAddrWp
          refine AtomSep.Entails.trans
            (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                        (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hAddrWp))))))) ?_
          simp only [AtomSep.sepExists_sepConj_right]
          refine AtomSep.sepExists_elim fun pAddr => ?_
          refine elim_pure_at_8 fun ⟨hLenAddr, hEaEnv, hSpChk, hWbEnv⟩ => ?_
          have hMatchAddr : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
              (LocMap.shift st.locMap res.pushed) (pAddr ++ env) s := by
            letI : DecidableEq Arm64Loc := arm64LocDecEq
            rw [← hLenAddr]; exact LocMap.envMatches_shift hMatch
          let rtVal := (AtomSep.MachineRegs.ofState s).readReg64 rt
          have hStorePrep :
              wpOps arm64V4Arch lm envCtx cfg fs.ab onExit res.restOps (pAddr ++ env) k ⊢
                ∃ₛ pTail : List Val,
                  ⌜pTail.length = kv + truncInfo.2.1⌝ ∗
                  mc ∗
                  |==> (wpWritable arm64V4Arch.logic ea0 sz.bytes ∗
                    (AtomSep.ptsTo ea0 .full (AtomSep.encodeMemSizedPure sz rtVal) -∗
                      k (pTail ++ pAddr ++ env))) := by
            rw [hRest, arm64_wpOps_append, arm64_wpOps_append]
            refine AtomSep.Entails.trans (wpOps_lookupRegOps lm envCtx cfg fs.ab onExit _ rt vOps kv vVar
              (pAddr ++ env) s hMatchAddr hRt _) ?_
            refine AtomSep.sepExists_elim fun pV => AtomSep.pure_sepConj_elim_left fun ⟨hLenV, hVEnv⟩ => ?_
            have hEaV : envGet (pV ++ (pAddr ++ env)) (res.eaVar + kv) = .int .w64 ea0 := by
              rw [← hLenV, envGet_append_shift]; exact hEaEnv
            cases sz with
            | X64 =>
                dsimp only [truncInfo, strTruncInfo, wpOps, wpOp]
                rw [hEaV, hVEnv]
                simp only [Val.as64, arm64MemWidthToMemW, MemW.bytes, Val.encodeLE,
                  AtomSep.encodeMemSizedPure, MemWidth.bytes]
                refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ pV)
                refine AtomSep.pure_sepConj_intro_left (by simp [hLenV]) ?_
                rw [List.append_assoc]
                exact AtomSep.sepConj_mono (arm64EmitLeak_memWrite_to_credits lm ea0 .w64)
                  (AtomSep.Entails.refl _)
            | B8 =>
                simp only [truncInfo, strTruncInfo, arm64MemWidthToW, arm64MemWidthToMemW, wpOps, wpOp,
                  evalCorePureOp, envGetList, List.map_cons, List.map_nil, argAt, Val.asInt,
                  List.getD_cons_zero]
                rw [hVEnv]
                simp only [↓reduceDIte, envGet_succ]
                rw [hEaV]
                simp only [Val.as64, MemW.bytes, MemWidth.bytes, Val.encodeLE,
                  AtomSep.encodeMemSizedPure]
                refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ (.int .w8 (rtVal.truncate 8) :: pV))
                refine AtomSep.pure_sepConj_intro_left (by simp [hLenV]) ?_
                simp only [List.cons_append, List.append_assoc]
                exact AtomSep.sepConj_mono (arm64EmitLeak_memWrite_to_credits lm ea0 .w8)
                  (AtomSep.Entails.refl _)
            | H16 =>
                simp only [truncInfo, strTruncInfo, arm64MemWidthToW, arm64MemWidthToMemW, wpOps, wpOp,
                  evalCorePureOp, envGetList, List.map_cons, List.map_nil, argAt, Val.asInt,
                  List.getD_cons_zero]
                rw [hVEnv]
                simp only [↓reduceDIte, envGet_succ]
                rw [hEaV]
                simp only [Val.as64, MemW.bytes, MemWidth.bytes, Val.encodeLE,
                  AtomSep.encodeMemSizedPure]
                refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ (.int .w16 (rtVal.truncate 16) :: pV))
                refine AtomSep.pure_sepConj_intro_left (by simp [hLenV]) ?_
                simp only [List.cons_append, List.append_assoc]
                exact AtomSep.sepConj_mono (arm64EmitLeak_memWrite_to_credits lm ea0 .w16)
                  (AtomSep.Entails.refl _)
            | W32 =>
                simp only [truncInfo, strTruncInfo, arm64MemWidthToW, arm64MemWidthToMemW, wpOps, wpOp,
                  evalCorePureOp, envGetList, List.map_cons, List.map_nil, argAt, Val.asInt,
                  List.getD_cons_zero]
                rw [hVEnv]
                simp only [↓reduceDIte, envGet_succ]
                rw [hEaV]
                simp only [Val.as64, MemW.bytes, MemWidth.bytes, Val.encodeLE,
                  AtomSep.encodeMemSizedPure]
                refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ (.int .w32 (rtVal.truncate 32) :: pV))
                refine AtomSep.pure_sepConj_intro_left (by simp [hLenV]) ?_
                simp only [List.cons_append, List.append_assoc]
                exact AtomSep.sepConj_mono (arm64EmitLeak_memWrite_to_credits lm ea0 .w32)
                  (AtomSep.Entails.refl _)
          refine AtomSep.Entails.trans
            (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                        (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hStorePrep))))))) ?_
          simp only [AtomSep.sepExists_sepConj_right]
          refine AtomSep.sepExists_elim fun pTail => ?_
          let newBs := AtomSep.encodeMemSizedPure sz rtVal
          have hPull :
              (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.str sz rt addr) ∗
                arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                ⌜pTail.length = kv + truncInfo.2.1⌝ ∗ mc ∗
                |==> (wpWritable arm64V4Arch.logic ea0 sz.bytes ∗
                  (AtomSep.ptsTo ea0 .full newBs -∗ k (pTail ++ pAddr ++ env)))) ⊢
              (⌜pTail.length = kv + truncInfo.2.1⌝ ∗
                |==> ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.str sz rt addr) ∗
                  mc ∗ arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                  wpWritable arm64V4Arch.logic ea0 sz.bytes) ∗
                  (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                    (AtomSep.ptsTo ea0 .full newBs -∗ k (pTail ++ pAddr ++ env))))) := by
            have hEqP :
                (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.str sz rt addr) ∗
                  arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                  ⌜pTail.length = kv + truncInfo.2.1⌝ ∗ mc ∗
                  |==> (wpWritable arm64V4Arch.logic ea0 sz.bytes ∗
                    (AtomSep.ptsTo ea0 .full newBs -∗ k (pTail ++ pAddr ++ env)))) =
                (⌜pTail.length = kv + truncInfo.2.1⌝ ∗
                  ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.str sz rt addr) ∗
                    mc ∗ arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                    PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s) ∗
                  |==> (wpWritable arm64V4Arch.logic ea0 sz.bytes ∗
                    (AtomSep.ptsTo ea0 .full newBs -∗ k (pTail ++ pAddr ++ env))))) := by sep_perm
            rw [hEqP]
            refine AtomSep.sepConj_mono (AtomSep.Entails.refl _)
              (AtomSep.Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_))
            sep_perm
          refine AtomSep.Entails.trans hPull ?_
          refine AtomSep.pure_sepConj_elim_left fun hLenTail => ?_
          refine AtomSep.Entails.trans (AtomSep.bupd_mono ?_) (arm64L0MachineOpt useTpidr).wpAtEff_bupd
          let rb1 := AtomSep.applyAddrWritebackPure (AtomSep.MachineRegs.ofState s) wb0
          have hLenNew : newBs.length = sz.bytes := by
            cases sz <;> simp [newBs, AtomSep.encodeMemSizedPure, AsmCore.leBytes16,
              AsmCore.leBytes32, AsmCore.leBytes64, MemWidth.bytes]
          have hStep := arm64_step_mem_write_wp_opt useTpidr lm (onExit := onExit) (pc := pc) (nextPc := pc + 4#64)
            (ea := ea0) (insn := .str sz rt addr) (s := s) (rb' := rb1) (newBs := newBs) (tr := tr)
            (effs := [.memWrite ea0 sz.bytes])
            (by simpa [AtomSep.checkMemSPAligned] using hSpChk)
            (by dsimp only [AtomSep.evalMemWrite?]; rw [hEvalAddr])
            (by dsimp only [AtomSep.Effects.evalMemWriteEff?]; rw [hEvalAddr])
            rfl
          rw [hLenNew] at hStep
          refine AtomSep.Entails.trans ((arm64L0MachineOpt useTpidr).wpAtEffAt_frame _ hStep) ?_
          refine (arm64L0MachineOpt useTpidr).wpAtEffAt_conseq (AtomSep.Entails.refl _) (AtomSep.Entails.refl _) ?_
          let env' := pTail ++ pAddr ++ env
          have hShiftLen : (pTail ++ pAddr).length = res.pushed + kv + truncInfo.2.1 := by
            simp only [List.length_append, hLenTail, hLenAddr]; omega
          have hMatchShift : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
              (LocMap.shift st.locMap (res.pushed + kv + truncInfo.2.1)) env' s := by
            letI : DecidableEq Arm64Loc := arm64LocDecEq
            rw [show env' = (pTail ++ pAddr) ++ env by rfl, ← hShiftLen]
            exact LocMap.envMatches_shift hMatch
          have hWbEnv' : WbEnvMatch (res.wbVar?.map (· + (kv + truncInfo.2.1)))
              (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 env' := by
            rw [hEvalAddr]; dsimp only [WbEnvMatch]
            cases hW0 : res.wbVar? with
            | none =>
                cases hWb0 : wb0 with
                | none => trivial
                | some p => rw [hW0, hWb0] at hWbEnv; exact hWbEnv
            | some wv =>
                cases hWb0 : wb0 with
                | none => rw [hW0, hWb0] at hWbEnv; exact hWbEnv
                | some p =>
                    rw [hW0, hWb0] at hWbEnv; dsimp only [Option.map] at hWbEnv ⊢
                    rw [show env' = pTail ++ (pAddr ++ env) by simp [env', List.append_assoc], ← hLenTail, envGet_append_shift]
                    exact hWbEnv
          have hWbRes := checkAddrWbUpdate_sound useTpidr cc fs st addr
            (LocMap.shift st.locMap (res.pushed + kv + truncInfo.2.1))
            lm1 spOff1 (res.wbVar?.map (· + (kv + truncInfo.2.1))) env' s
            hWb hMatchShift hSp hWbEnv'
          dsimp only at hWbRes
          rw [hEvalAddr] at hWbRes
          dsimp only at hWbRes
          have hFinish :
              ((arm64StateOwnOpt useTpidr (arm64ApplyRegs rb1 s) ∗
                (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memWrite ea0 sz.bytes]) ∗
                AtomSep.ptsTo ea0 .full newBs) ∗
                (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                  (AtomSep.ptsTo ea0 .full newBs -∗ k env'))) ⊢
              (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb1 s) ∗
                (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memWrite ea0 sz.bytes]) ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := spOff1 } st.savedMap (arm64ApplyRegs rb1 s) ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := spOff1 } st.retState (arm64ApplyRegs rb1 s) ∗
                k env') := by
            have hEqW :
                ((arm64StateOwnOpt useTpidr (arm64ApplyRegs rb1 s) ∗
                  (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memWrite ea0 sz.bytes]) ∗
                  AtomSep.ptsTo ea0 .full newBs) ∗
                  (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                    (AtomSep.ptsTo ea0 .full newBs -∗ k env'))) =
                (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb1 s) ∗
                  (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memWrite ea0 sz.bytes]) ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                  ((AtomSep.ptsTo ea0 .full newBs -∗ k env') ∗ AtomSep.ptsTo ea0 .full newBs)) := by sep_perm
            rw [hEqW]
            exact AtomSep.sepConj_mono (AtomSep.Entails.refl _)
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (hWbRes.2.2.2.1.symm ▸ AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (hWbRes.2.2.2.2.symm ▸ AtomSep.Entails.refl _)
                    (AtomSep.sepImp_elim (AtomSep.Entails.refl _)))))
          refine AtomSep.Entails.trans hFinish ?_
          exact arm64_step_post_intro_opt useTpidr lm cfg cc fs { st with locMap := lm1, spOffset := spOff1 }
            (arm64ApplyRegs rb1 s) env' (tr ++ [.pc pc, .memWrite ea0 sz.bytes]) k
            hWbRes.1 hWbRes.2.1 (by rw [hWbRes.2.2.1, hTls])

private theorem wpOps_cons_pure
    {lm : LeakModel} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {op : CorePureOp} {args : List VarId} {rest : List Op} {env : List Val}
    (v : Val)
    (hNoDiv : (match op with | .bin bop _ => bop.isDiv | _ => false) = false)
    (hv : evalCorePureOp envCtx.symAddr ab cfg.tlsBase op (envGetList env args) = v)
    {k : List Val → AtomSep.SepProp} :
    wpOps arm64V4Arch lm envCtx cfg ab onExit (.pure op args :: rest) env k =
      wpOps arm64V4Arch lm envCtx cfg ab onExit rest (v :: env) k := by
  dsimp only [wpOps, wpOp]
  cases op with
  | bin bop w =>
      dsimp only at hNoDiv
      simp only [hNoDiv, Bool.false_eq_true, ↓reduceIte]
      change wpOps arm64V4Arch lm envCtx cfg ab onExit rest
        (evalCorePureOp envCtx.symAddr ab cfg.tlsBase (.bin bop w) (envGetList env args) :: env) k = _
      rw [hv]
  | _ =>
      change wpOps arm64V4Arch lm envCtx cfg ab onExit rest
        (evalCorePureOp envCtx.symAddr ab cfg.tlsBase _ (envGetList env args) :: env) k = _
      rw [hv]

private def ldp32TailOps (signed : Bool) : List Op :=
  let extOp : CorePureOp := if signed then .sext .w32 .w64 else .zext .w32 .w64
  [ .pure (.trunc .w64 .w32) [0], .pure extOp [0],
    .pure (.const .w64 32#64) [], .pure (.bin .lshr .w64) [3, 0],
    .pure (.trunc .w64 .w32) [0], .pure extOp [0] ]

private theorem wpOps_ldp32_tail
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (w : RegWidth) (signed : Bool)
    (hPairW : (w = .W32 ∧ signed = false) ∨ (w = .W64 ∧ signed = true))
    (bs : List (BitVec 8)) (hLenBs : bs.length = 8) (env : List Val)
    (k : List Val → AtomSep.SepProp) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit (ldp32TailOps signed) (Val.decodeLE .w64 bs :: env) k ⊢
      ∃ₛ p6 : List Val,
        ⌜p6.length = 6 ∧
          envGet (p6 ++ Val.decodeLE .w64 bs :: env) 4 =
            .int .w64 (match w with
              | .W64 => AtomSep.decodeMemSizedPure .W32 signed bs 0
              | .W32 => ((AtomSep.decodeMemSizedPure .W32 signed bs 0).truncate 32).zeroExtend 64) ∧
          envGet (p6 ++ Val.decodeLE .w64 bs :: env) 0 =
            .int .w64 (match w with
              | .W64 => AtomSep.decodeMemSizedPure .W32 signed bs 4
              | .W32 => ((AtomSep.decodeMemSizedPure .W32 signed bs 4).truncate 32).zeroExtend 64)⌝ ∗
        k (p6 ++ Val.decodeLE .w64 bs :: env) := by
  let w64 := AsmCore.word64OfBytesLE bs 0
  let lo32 := AsmCore.word32OfBytesLE bs 0
  let hi32 := AsmCore.word32OfBytesLE bs 4
  let hi64 := w64 >>> (32#64 : BitVec 64).toNat
  have hLo : w64.truncate 32 = lo32 := word64_truncate32_eq_word32_lo hLenBs
  have hHi : hi64.truncate 32 = hi32 := word64_shr32_truncate32_eq_word32_hi hLenBs
  have hShrMod : ((32#64 : BitVec 64).toNat % 64) = (32#64 : BitVec 64).toNat := rfl
  have hDec : Val.decodeLE .w64 bs = .int .w64 w64 := rfl
  rcases hPairW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [ldp32TailOps, Bool.false_eq_true, ↓reduceIte]
    rw [hDec]
    rw [wpOps_cons_pure (.int .w32 lo32) rfl (by
      simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil,
        argAt, List.getD_cons_zero, Val.asInt, ↓reduceDIte, W.bits, hLo])]
    rw [wpOps_cons_pure (.int .w64 (lo32.zeroExtend 64)) rfl (by
      simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil,
        argAt, List.getD_cons_zero, Val.asInt, ↓reduceDIte, W.bits])]
    rw [wpOps_cons_pure (.int .w64 32#64) rfl rfl]
    rw [wpOps_cons_pure (.int .w64 hi64) rfl (by
      simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil, envGet_zero, envGet_succ,
        argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        Val.asInt, ↓reduceDIte, evalBinOp, W.bits, hShrMod, hi64])]
    rw [wpOps_cons_pure (.int .w32 hi32) rfl (by
      simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil,
        argAt, List.getD_cons_zero, Val.asInt, ↓reduceDIte, W.bits, hHi])]
    rw [wpOps_cons_pure (.int .w64 (hi32.zeroExtend 64)) rfl (by
      simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil,
        argAt, List.getD_cons_zero, Val.asInt, ↓reduceDIte, W.bits])]
    dsimp only [wpOps]
    let p6 : List Val :=
      [.int .w64 (hi32.zeroExtend 64), .int .w32 hi32, .int .w64 hi64,
       .int .w64 32#64, .int .w64 (lo32.zeroExtend 64), .int .w32 lo32]
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ p6)
    refine AtomSep.pure_sepConj_intro_left ⟨rfl, ?_, ?_⟩ (AtomSep.Entails.refl _)
    · change Val.int .w64 (lo32.zeroExtend 64) = Val.int .w64 (((lo32.zeroExtend 64).truncate 32).zeroExtend 64)
      rw [zeroExtend_truncate_32 (by omega) lo32]
    · change Val.int .w64 (hi32.zeroExtend 64) = Val.int .w64 (((hi32.zeroExtend 64).truncate 32).zeroExtend 64)
      rw [zeroExtend_truncate_32 (by omega) hi32]
  · simp only [ldp32TailOps, ↓reduceIte]
    rw [hDec]
    rw [wpOps_cons_pure (.int .w32 lo32) rfl (by
      simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil,
        argAt, List.getD_cons_zero, Val.asInt, ↓reduceDIte, W.bits, hLo])]
    rw [wpOps_cons_pure (.int .w64 (lo32.signExtend 64)) rfl (by
      simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil,
        argAt, List.getD_cons_zero, Val.asInt, ↓reduceDIte, W.bits])]
    rw [wpOps_cons_pure (.int .w64 32#64) rfl rfl]
    rw [wpOps_cons_pure (.int .w64 hi64) rfl (by
      simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil, envGet_zero, envGet_succ,
        argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        Val.asInt, ↓reduceDIte, evalBinOp, W.bits, hShrMod, hi64])]
    rw [wpOps_cons_pure (.int .w32 hi32) rfl (by
      simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil,
        argAt, List.getD_cons_zero, Val.asInt, ↓reduceDIte, W.bits, hHi])]
    rw [wpOps_cons_pure (.int .w64 (hi32.signExtend 64)) rfl (by
      simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil,
        argAt, List.getD_cons_zero, Val.asInt, ↓reduceDIte, W.bits])]
    dsimp only [wpOps]
    let p6 : List Val :=
      [.int .w64 (hi32.signExtend 64), .int .w32 hi32, .int .w64 hi64,
       .int .w64 32#64, .int .w64 (lo32.signExtend 64), .int .w32 lo32]
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ p6)
    exact AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ (AtomSep.Entails.refl _)

private theorem checkLdp32Insn_sound
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (w : RegWidth) (signed : Bool) (rt1 rt2 : Reg) (addr : AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkLdp32Insn cc w signed rt1 rt2 addr st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.ldp w signed rt1 rt2 addr) st st' ops := by
  dsimp only [checkLdp32Insn] at hChk
  cases hMode : ((w == .W32 && !signed) || (w == .W64 && signed))
  · rw [hMode] at hChk; simp at hChk
  · rw [hMode] at hChk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
    have hPairW : (w = .W32 ∧ signed = false) ∨ (w = .W64 ∧ signed = true) := by
      cases w <;> cases signed <;> first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩ | cases hMode
    rcases hAddr : checkAddrOps st addr .w64 ops with _ | res
    · rw [hAddr] at hChk; cases hChk
    · rw [hAddr] at hChk; dsimp only at hChk
      let extOp : CorePureOp := if signed then .sext .w32 .w64 else .zext .w32 .w64
      let expected : List Op :=
        [ .load .w64 res.eaVar,
          .pure (.trunc .w64 .w32) [0],
          .pure extOp [0],
          .pure (.const .w64 32#64) [],
          .pure (.bin .lshr .w64) [3, 0],
          .pure (.trunc .w64 .w32) [0],
          .pure extOp [0] ]
      cases hEq : arm64OpsEq res.restOps expected
      · rw [hEq] at hChk; simp at hChk
      · rw [hEq] at hChk; simp only [↓reduceIte] at hChk
        have hRest : res.restOps = expected := by simpa using hEq
        rcases hWb : checkAddrWbUpdate cc st addr (LocMap.shift st.locMap (res.pushed + 7))
            (res.wbVar?.map (· + 7)) with _ | ⟨lm1, spOff1⟩
        · rw [hWb] at hChk; cases hChk
        · rw [hWb] at hChk; dsimp only at hChk
          rcases hG1 : checkGprWriteUpdate cc st rt1 lm1 4 with _ | lm2
          · rw [hG1] at hChk; cases hChk
          · rw [hG1] at hChk; dsimp only at hChk
            rcases hG2 : checkGprWriteUpdate cc st rt2 lm2 0 with _ | lm3
            · rw [hG2] at hChk; cases hChk
            · rw [hG2] at hChk; simp only [Option.some.injEq] at hChk; subst hChk
              refine arm64_insnSimOk_intro_opt useTpidr lm ctx cc pc (pc + 4#64) (.ldp w signed rt1 rt2 addr) st _ ops
                fun envCtx cfg onExit fs env tr s k hMatch hSp hTls => ?_
              let mc : AtomSep.SepProp := match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8
              have hAddrWp := wpOps_checkAddrOps lm envCtx cfg fs.ab onExit st addr .w64 ops res env s hMatch hAddr k
              rcases hEvalAddr : AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr with ⟨ea0, wb0⟩
              dsimp only at hAddrWp; rw [hEvalAddr] at hAddrWp; dsimp only at hAddrWp
              refine AtomSep.Entails.trans
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                        (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                          (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                            (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hAddrWp))))))) ?_
              simp only [AtomSep.sepExists_sepConj_right]
              refine AtomSep.sepExists_elim fun pAddr => ?_
              refine elim_pure_at_8 fun ⟨hLenAddr, hEaEnv, hSpChk, hWbEnv⟩ => ?_
              let tailPure : List Op :=
                [ .pure (.trunc .w64 .w32) [0], .pure extOp [0],
                  .pure (.const .w64 32#64) [], .pure (.bin .lshr .w64) [3, 0],
                  .pure (.trunc .w64 .w32) [0], .pure extOp [0] ]
              have hLoadUnfold :
                  wpOps arm64V4Arch lm envCtx cfg fs.ab onExit res.restOps (pAddr ++ env) k ⊢
                    (mc ∗
                      ((∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8),
                          ⌜bs.length = 8⌝ ∗ AtomSep.ptsTo ea0 dq bs ∗
                          (AtomSep.ptsTo ea0 dq bs -∗
                            wpOps arm64V4Arch lm envCtx cfg fs.ab onExit tailPure
                              (Val.decodeLE .w64 bs :: (pAddr ++ env)) k)) ∨ₛ
                       (AtomSep.ptsToUninit ea0 8 ∗
                          ∀ₛ bs : List (BitVec 8), ⌜bs.length = 8⌝ -∗
                            AtomSep.ptsTo ea0 .full bs -∗
                            wpOps arm64V4Arch lm envCtx cfg fs.ab onExit tailPure
                              (Val.decodeLE .w64 bs :: (pAddr ++ env)) k))) := by
                rw [hRest]
                change wpOps arm64V4Arch lm envCtx cfg fs.ab onExit (.load .w64 res.eaVar :: tailPure) (pAddr ++ env) k ⊢ _
                dsimp only [wpOps, wpOp]
                rw [hEaEnv]
                simp only [Val.as64, MemW.bytes]
                exact AtomSep.sepConj_mono (arm64EmitLeak_memRead_to_credits lm ea0 .w64)
                  (AtomSep.Entails.refl _)
              refine AtomSep.Entails.trans
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                        (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                          (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                            (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hLoadUnfold))))))) ?_
              refine AtomSep.Entails.trans (entails_of_eq (Q :=
                (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.ldp w signed rt1 rt2 addr) ∗
                  arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗ mc) ∗
                ((∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8),
                    ⌜bs.length = 8⌝ ∗ AtomSep.ptsTo ea0 dq bs ∗
                    (AtomSep.ptsTo ea0 dq bs -∗
                      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit tailPure
                        (Val.decodeLE .w64 bs :: (pAddr ++ env)) k)) ∨ₛ
                 (AtomSep.ptsToUninit ea0 8 ∗
                    ∀ₛ bs : List (BitVec 8), ⌜bs.length = 8⌝ -∗
                      AtomSep.ptsTo ea0 .full bs -∗
                      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit tailPure
                        (Val.decodeLE .w64 bs :: (pAddr ++ env)) k)))
                (by sep_perm)) ?_
              refine arm64_wpAtEffAt_load_branch fun dq bs hLenBs => ?_
              have hPullBs :
                  ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.ldp w signed rt1 rt2 addr) ∗
                    arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                    PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗ mc) ∗
                    AtomSep.ptsTo ea0 dq bs ∗
                    (AtomSep.ptsTo ea0 dq bs -∗
                      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit tailPure
                        (Val.decodeLE .w64 bs :: (pAddr ++ env)) k)) ⊢
                  ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.ldp w signed rt1 rt2 addr) ∗
                    mc ∗ arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗ AtomSep.ptsTo ea0 dq bs) ∗
                    (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                      (AtomSep.ptsTo ea0 dq bs -∗
                        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit tailPure
                          (Val.decodeLE .w64 bs :: (pAddr ++ env)) k))) :=
                entails_of_eq (by sep_perm)
              refine AtomSep.Entails.trans hPullBs ?_
              let rb := AtomSep.MachineRegs.ofState s
              let rb1 := AtomSep.applyAddrWritebackPure rb wb0
              let v1Raw := AtomSep.decodeMemSizedPure .W32 signed bs 0
              let v2Raw := AtomSep.decodeMemSizedPure .W32 signed bs 4
              let rb' := (rb1.writeReg w rt1 v1Raw).writeReg w rt2 v2Raw
              have hStep := arm64_step_mem_read_wp_opt useTpidr lm (onExit := onExit) (pc := pc) (nextPc := pc + 4#64)
                (ea := ea0) (insn := .ldp w signed rt1 rt2 addr) (s := s) (rb' := rb') (dq := dq)
                (width := 8) (bs := bs) (tr := tr) (effs := [.memRead ea0 4, .memRead (ea0 + 4#64) 4])
                (by simpa [AtomSep.checkMemSPAligned] using hSpChk)
                (by dsimp only [AtomSep.evalMemReadAddr?]; rw [hEvalAddr]
                    rcases hPairW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
                hLenBs
                (by dsimp only [AtomSep.evalMemReadFinish?]; rw [hEvalAddr]
                    rcases hPairW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
                (by dsimp only [AtomSep.Effects.evalMemReadEff?]; rw [hEvalAddr]
                    rcases hPairW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
                rfl rfl
              refine AtomSep.Entails.trans ((arm64L0MachineOpt useTpidr).wpAtEffAt_frame _ hStep) ?_
              refine (arm64L0MachineOpt useTpidr).wpAtEffAt_conseq (AtomSep.Entails.refl _) (AtomSep.Entails.refl _) ?_
              have hApplyWand :
                  ((arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
                    (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memRead ea0 4, .memRead (ea0 + 4#64) 4]) ∗
                    AtomSep.ptsTo ea0 dq bs) ∗
                    (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                      (AtomSep.ptsTo ea0 dq bs -∗
                        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit tailPure
                          (Val.decodeLE .w64 bs :: (pAddr ++ env)) k))) ⊢
                  (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
                    (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memRead ea0 4, .memRead (ea0 + 4#64) 4]) ∗
                    PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                    wpOps arm64V4Arch lm envCtx cfg fs.ab onExit (ldp32TailOps signed)
                      (Val.decodeLE .w64 bs :: (pAddr ++ env)) k) := by
                have hEqW :
                    ((arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
                      (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memRead ea0 4, .memRead (ea0 + 4#64) 4]) ∗
                      AtomSep.ptsTo ea0 dq bs) ∗
                      (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                        retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                        (AtomSep.ptsTo ea0 dq bs -∗
                          wpOps arm64V4Arch lm envCtx cfg fs.ab onExit tailPure
                            (Val.decodeLE .w64 bs :: (pAddr ++ env)) k))) =
                    (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
                      (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memRead ea0 4, .memRead (ea0 + 4#64) 4]) ∗
                      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                      ((AtomSep.ptsTo ea0 dq bs -∗
                        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit (ldp32TailOps signed)
                          (Val.decodeLE .w64 bs :: (pAddr ++ env)) k) ∗ AtomSep.ptsTo ea0 dq bs)) := by sep_perm
                rw [hEqW]
                exact AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _) (AtomSep.sepImp_elim (AtomSep.Entails.refl _)))))
              refine AtomSep.Entails.trans hApplyWand ?_
              have hTailEval := wpOps_ldp32_tail lm envCtx cfg fs.ab onExit w signed hPairW bs hLenBs (pAddr ++ env) k
              refine AtomSep.Entails.trans
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hTailEval)))) ?_
              simp only [AtomSep.sepExists_sepConj_right]
              refine AtomSep.sepExists_elim fun p6 => ?_
              refine elim_pure_at_5 fun ⟨hLen6, hV1Env, hV2Env⟩ => ?_
              let env' := p6 ++ Val.decodeLE .w64 bs :: (pAddr ++ env)
              have hShiftLen : (p6 ++ [Val.decodeLE .w64 bs] ++ pAddr).length = res.pushed + 7 := by
                simp only [List.length_append, List.length_singleton, hLen6, hLenAddr]; omega
              have hMatchShift : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                  (LocMap.shift st.locMap (res.pushed + 7)) env' s := by
                letI : DecidableEq Arm64Loc := arm64LocDecEq
                rw [show env' = (p6 ++ [Val.decodeLE .w64 bs] ++ pAddr) ++ env by simp [env', List.append_assoc], ← hShiftLen]
                exact LocMap.envMatches_shift hMatch
              have hWbEnv' : WbEnvMatch (res.wbVar?.map (· + 7))
                  (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 env' := by
                rw [hEvalAddr]; dsimp only [WbEnvMatch]
                cases hW0 : res.wbVar? with
                | none =>
                    cases hWb0 : wb0 with
                    | none => trivial
                    | some p => rw [hW0, hWb0] at hWbEnv; exact hWbEnv
                | some wv =>
                    cases hWb0 : wb0 with
                    | none => rw [hW0, hWb0] at hWbEnv; exact hWbEnv
                    | some p =>
                        rw [hW0, hWb0] at hWbEnv; dsimp only [Option.map] at hWbEnv ⊢
                        have hPre7 : (p6 ++ [Val.decodeLE .w64 bs]).length = 7 := by simp [hLen6]
                        rw [show env' = (p6 ++ [Val.decodeLE .w64 bs]) ++ (pAddr ++ env) by simp [env', List.append_assoc],
                          ← hPre7, envGet_append_shift]
                        exact hWbEnv
              have hWbRes := checkAddrWbUpdate_sound useTpidr cc fs st addr (LocMap.shift st.locMap (res.pushed + 7))
                lm1 spOff1 (res.wbVar?.map (· + 7)) env' s hWb hMatchShift hSp hWbEnv'
              dsimp only at hWbRes; rw [hEvalAddr] at hWbRes; dsimp only at hWbRes
              let s1 := arm64ApplyRegs rb1 s
              have hS1Of : AtomSep.MachineRegs.ofState s1 = rb1 := arm64ApplyRegs_ofState rb1 s
              have hG1Res := checkGprWriteUpdate_sound useTpidr cc { fs with spOffset := spOff1 } st w rt1 lm1 lm2 4
                env' s1 v1Raw hG1 hWbRes.1 (by cases w <;> exact hV1Env)
              dsimp only at hG1Res
              let s2 := arm64ApplyRegs ((AtomSep.MachineRegs.ofState s1).writeReg w rt1 v1Raw) s1
              have hS2Of : AtomSep.MachineRegs.ofState s2 = rb1.writeReg w rt1 v1Raw := by
                rw [arm64ApplyRegs_ofState, hS1Of]
              have hG2Res := checkGprWriteUpdate_sound useTpidr cc { fs with spOffset := spOff1 } st w rt2 lm2 lm3 0
                env' s2 v2Raw hG2 hG1Res.1 (by cases w <;> exact hV2Env)
              dsimp only at hG2Res
              have hS'Eq : arm64ApplyRegs rb' s = arm64ApplyRegs ((AtomSep.MachineRegs.ofState s2).writeReg w rt2 v2Raw) s2 := by
                rw [hS2Of]
                dsimp only [s2, s1]
                rw [arm64ApplyRegs_comp, arm64ApplyRegs_comp]
              have hPmEq : PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s =
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := spOff1 } st.savedMap (arm64ApplyRegs rb' s) := by
                rw [hS'Eq]; exact (hG2Res.2.2.2.1.trans (hG1Res.2.2.2.1.trans hWbRes.2.2.2.1)).symm
              have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s =
                  retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := spOff1 } st.retState (arm64ApplyRegs rb' s) := by
                rw [hS'Eq]; exact (hG2Res.2.2.2.2.trans (hG1Res.2.2.2.2.trans hWbRes.2.2.2.2)).symm
              refine AtomSep.Entails.trans
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (entails_of_eq hPmEq)
                      (AtomSep.sepConj_mono (entails_of_eq hRetEq) (AtomSep.Entails.refl _))))) ?_
              exact arm64_step_post_intro_opt useTpidr lm cfg cc fs { st with locMap := lm3, spOffset := spOff1 }
                (arm64ApplyRegs rb' s) env' (tr ++ [.pc pc, .memRead ea0 4, .memRead (ea0 + 4#64) 4]) k
                (hS'Eq.symm ▸ hG2Res.1)
                (by rw [hS'Eq]; exact hG2Res.2.1.trans (hG1Res.2.1.trans hWbRes.2.1))
                (by rw [hS'Eq]; exact hG2Res.2.2.1.trans (hG1Res.2.2.1.trans (hWbRes.2.2.1.trans hTls)))

private theorem checkStp32Insn_sound
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (rt1 rt2 : Reg) (addr : AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkStp32Insn cc rt1 rt2 addr st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.stp .W32 rt1 rt2 addr) st st' ops := by
  dsimp only [checkStp32Insn] at hChk
  rcases hAddr : checkAddrOps st addr .w64 ops with _ | res
  · rw [hAddr] at hChk; cases hChk
  · rw [hAddr] at hChk; dsimp only at hChk
    rcases hR1 : lookupRegOps (LocMap.shift st.locMap res.pushed) rt1 with _ | ⟨v1Ops, k1, v1Var⟩
    · rw [hR1] at hChk; cases hChk
    · rw [hR1] at hChk; dsimp only at hChk
      rcases hR2 : lookupRegOps (LocMap.shift st.locMap (res.pushed + k1)) rt2 with _ | ⟨v2Ops, k2, v2Var⟩
      · rw [hR2] at hChk; cases hChk
      · rw [hR2] at hChk; dsimp only at hChk
        let packTail : List Op :=
          [ .pure (.const .w64 0xffffffff#64) [],
            .pure (.bin .and .w64) [v1Var + k2 + 1, 0],
            .pure (.const .w64 32#64) [],
            .pure (.bin .shl .w64) [v2Var + 3, 0],
            .pure (.bin .or .w64) [2, 0],
            .store .w64 (res.eaVar + k1 + k2 + 5) 0 ]
        cases hEq : arm64OpsEq res.restOps (v1Ops ++ v2Ops ++ packTail)
        · rw [hEq] at hChk; simp at hChk
        · rw [hEq] at hChk; simp only [↓reduceIte] at hChk
          have hRest : res.restOps = v1Ops ++ v2Ops ++ packTail := by simpa using hEq
          rcases hWb : checkAddrWbUpdate cc st addr (LocMap.shift st.locMap (res.pushed + k1 + k2 + 5))
              (res.wbVar?.map (· + (k1 + k2 + 5))) with _ | ⟨lm1, spOff1⟩
          · rw [hWb] at hChk; cases hChk
          · rw [hWb] at hChk; simp only [Option.some.injEq] at hChk; subst hChk
            refine arm64_insnSimOk_intro_opt useTpidr lm ctx cc pc (pc + 4#64) (.stp .W32 rt1 rt2 addr) st _ ops
              fun envCtx cfg onExit fs env tr s k hMatch hSp hTls => ?_
            let mc : AtomSep.SepProp := match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8
            have hAddrWp := wpOps_checkAddrOps lm envCtx cfg fs.ab onExit st addr .w64 ops res env s hMatch hAddr k
            rcases hEvalAddr : AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr with ⟨ea0, wb0⟩
            dsimp only at hAddrWp; rw [hEvalAddr] at hAddrWp; dsimp only at hAddrWp
            refine AtomSep.Entails.trans
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                        (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                          (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hAddrWp))))))) ?_
            simp only [AtomSep.sepExists_sepConj_right]
            refine AtomSep.sepExists_elim fun pAddr => ?_
            refine elim_pure_at_8 fun ⟨hLenAddr, hEaEnv, hSpChk, hWbEnv⟩ => ?_
            have hMatch1 : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                (LocMap.shift st.locMap res.pushed) (pAddr ++ env) s := by
              letI : DecidableEq Arm64Loc := arm64LocDecEq
              rw [← hLenAddr]; exact LocMap.envMatches_shift hMatch
            let v1 := (AtomSep.MachineRegs.ofState s).readReg64 rt1
            let v2 := (AtomSep.MachineRegs.ofState s).readReg64 rt2
            let newBs := AsmCore.leBytes32 (v1.truncate 32) ++ AsmCore.leBytes32 (v2.truncate 32)
            have hStorePrep :
                wpOps arm64V4Arch lm envCtx cfg fs.ab onExit res.restOps (pAddr ++ env) k ⊢
                  ∃ₛ pTail : List Val,
                    ⌜pTail.length = k1 + k2 + 5⌝ ∗
                    mc ∗
                    |==> (wpWritable arm64V4Arch.logic ea0 8 ∗
                      (AtomSep.ptsTo ea0 .full newBs -∗ k (pTail ++ pAddr ++ env))) := by
              rw [hRest, arm64_wpOps_append, arm64_wpOps_append]
              refine AtomSep.Entails.trans (wpOps_lookupRegOps lm envCtx cfg fs.ab onExit _ rt1 v1Ops k1 v1Var
                (pAddr ++ env) s hMatch1 hR1 _) ?_
              refine AtomSep.sepExists_elim fun p1 => AtomSep.pure_sepConj_elim_left fun ⟨hLen1, hV1⟩ => ?_
              have hMatch2 : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                  (LocMap.shift st.locMap (res.pushed + k1)) (p1 ++ (pAddr ++ env)) s := by
                letI : DecidableEq Arm64Loc := arm64LocDecEq
                rw [← List.append_assoc, show res.pushed + k1 = (p1 ++ pAddr).length by simp [hLen1, hLenAddr]; omega]
                exact LocMap.envMatches_shift hMatch
              refine AtomSep.Entails.trans (wpOps_lookupRegOps lm envCtx cfg fs.ab onExit _ rt2 v2Ops k2 v2Var
                (p1 ++ (pAddr ++ env)) s hMatch2 hR2 _) ?_
              refine AtomSep.sepExists_elim fun p2 => AtomSep.pure_sepConj_elim_left fun ⟨hLen2, hV2⟩ => ?_
              let e2 := p2 ++ (p1 ++ (pAddr ++ env))
              have hV1' : envGet e2 (v1Var + k2) = .int .w64 v1 := by
                dsimp only [e2]; rw [← hLen2, envGet_append_shift]; exact hV1
              have hEa' : envGet e2 (res.eaVar + k1 + k2) = .int .w64 ea0 := by
                dsimp only [e2]; rw [← hLen2, envGet_append_shift, ← hLen1, envGet_append_shift]; exact hEaEnv
              have hShMod : ((32#64 : BitVec 64).toNat % 64) = 32 := rfl
              simp only [packTail, wpOps, wpOp, evalCorePureOp, envGetList, List.map_cons, List.map_nil,
                envGet_zero, envGet_succ, argAt, Val.asInt, evalBinOp, BinOp.isDiv, W.bits,
                Bool.false_eq_true, ↓reduceIte, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.getD_some, ↓reduceDIte]
              change (arm64V4Arch.emitLeak lm (.memWrite (envGet e2 (res.eaVar + k1 + k2)).as64 .w64) ∗
                |==> (wpWritable arm64V4Arch.logic (envGet e2 (res.eaVar + k1 + k2)).as64 8 ∗
                  (AtomSep.ptsTo (envGet e2 (res.eaVar + k1 + k2)).as64 .full
                      (AsmCore.leBytes64 (((envGet e2 (v1Var + k2)).asInt .w64 &&& 0xffffffff#64) |||
                        ((envGet e2 v2Var).asInt .w64 <<< ((32#64 : BitVec 64).toNat % 64)))) -∗
                    k (_ :: _ :: _ :: _ :: _ :: e2)))) ⊢ _
              have hV1Raw : (p2 ++ (p1 ++ (pAddr ++ env)))[v1Var + k2]?.getD (Val.int W.w64 0#64) = .int .w64 v1 := hV1'
              have hV2Raw : (p2 ++ (p1 ++ (pAddr ++ env)))[v2Var]?.getD (Val.int W.w64 0#64) = .int .w64 v2 := hV2
              rw [hEa', hV1', hV2, hV1Raw, hV2Raw, hShMod]
              simp only [Val.as64, Val.asInt, ↓reduceDIte, show ∀ x : BitVec 64, x <<< (32 : Nat) = x <<< 32#64 from fun _ => rfl,
                leBytes64_pack32]
              let p5 : List Val :=
                [ .int .w64 ((v1 &&& 0xffffffff#64) ||| (v2 <<< 32#64)),
                  .int .w64 (v2 <<< 32#64),
                  .int .w64 32#64,
                  .int .w64 (v1 &&& 0xffffffff#64),
                  .int .w64 0xffffffff#64 ]
              refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ (p5 ++ p2 ++ p1))
              refine AtomSep.pure_sepConj_intro_left (by simp [p5, hLen1, hLen2]; omega) ?_
              have hE2Eq : (p5 ++ p2 ++ p1) ++ pAddr ++ env =
                  .int .w64 ((v1 &&& 0xffffffff#64) ||| (v2 <<< 32#64)) ::
                  .int .w64 (v2 <<< 32#64) ::
                  .int .w64 32#64 ::
                  .int .w64 (v1 &&& 0xffffffff#64) ::
                  .int .w64 0xffffffff#64 :: e2 := by
                simp [p5, e2, List.append_assoc]
              rw [hE2Eq]
              exact AtomSep.sepConj_mono (arm64EmitLeak_memWrite_to_credits lm ea0 .w64)
                (AtomSep.Entails.refl _)
            refine AtomSep.Entails.trans
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                        (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                          (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hStorePrep))))))) ?_
            simp only [AtomSep.sepExists_sepConj_right]
            refine AtomSep.sepExists_elim fun pTail => ?_
            have hPull :
                (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.stp .W32 rt1 rt2 addr) ∗
                  arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                  ⌜pTail.length = k1 + k2 + 5⌝ ∗ mc ∗
                  |==> (wpWritable arm64V4Arch.logic ea0 8 ∗
                    (AtomSep.ptsTo ea0 .full newBs -∗ k (pTail ++ pAddr ++ env)))) ⊢
                (⌜pTail.length = k1 + k2 + 5⌝ ∗
                  |==> ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.stp .W32 rt1 rt2 addr) ∗
                    mc ∗ arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                    wpWritable arm64V4Arch.logic ea0 8) ∗
                    (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                      (AtomSep.ptsTo ea0 .full newBs -∗ k (pTail ++ pAddr ++ env))))) := by
              have hEqP :
                  (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.stp .W32 rt1 rt2 addr) ∗
                    arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                    PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                    ⌜pTail.length = k1 + k2 + 5⌝ ∗ mc ∗
                    |==> (wpWritable arm64V4Arch.logic ea0 8 ∗
                      (AtomSep.ptsTo ea0 .full newBs -∗ k (pTail ++ pAddr ++ env)))) =
                  (⌜pTail.length = k1 + k2 + 5⌝ ∗
                    ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.stp .W32 rt1 rt2 addr) ∗
                      mc ∗ arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s) ∗
                    |==> (wpWritable arm64V4Arch.logic ea0 8 ∗
                      (AtomSep.ptsTo ea0 .full newBs -∗ k (pTail ++ pAddr ++ env))))) := by sep_perm
              rw [hEqP]
              refine AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_))
              sep_perm
            refine AtomSep.Entails.trans hPull ?_
            refine AtomSep.pure_sepConj_elim_left fun hLenTail => ?_
            refine AtomSep.Entails.trans (AtomSep.bupd_mono ?_) (arm64L0MachineOpt useTpidr).wpAtEff_bupd
            let rb1 := AtomSep.applyAddrWritebackPure (AtomSep.MachineRegs.ofState s) wb0
            have hLenNew : newBs.length = 8 := by simp [newBs, AsmCore.leBytes32]
            have hStep := arm64_step_mem_write_wp_opt useTpidr lm (onExit := onExit) (pc := pc) (nextPc := pc + 4#64)
              (ea := ea0) (insn := .stp .W32 rt1 rt2 addr) (s := s) (rb' := rb1) (newBs := newBs) (tr := tr)
              (effs := [.memWrite ea0 4, .memWrite (ea0 + 4#64) 4])
              (by simpa [AtomSep.checkMemSPAligned] using hSpChk)
              (by dsimp only [AtomSep.evalMemWrite?]; rw [hEvalAddr]; rfl)
              (by dsimp only [AtomSep.Effects.evalMemWriteEff?]; rw [hEvalAddr]; rfl)
              rfl
            rw [hLenNew] at hStep
            refine AtomSep.Entails.trans ((arm64L0MachineOpt useTpidr).wpAtEffAt_frame _ hStep) ?_
            refine (arm64L0MachineOpt useTpidr).wpAtEffAt_conseq (AtomSep.Entails.refl _) (AtomSep.Entails.refl _) ?_
            let env' := pTail ++ pAddr ++ env
            have hShiftLen : (pTail ++ pAddr).length = res.pushed + k1 + k2 + 5 := by
              simp only [List.length_append, hLenTail, hLenAddr]; omega
            have hMatchShift : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                (LocMap.shift st.locMap (res.pushed + k1 + k2 + 5)) env' s := by
              letI : DecidableEq Arm64Loc := arm64LocDecEq
              rw [show env' = (pTail ++ pAddr) ++ env by rfl, ← hShiftLen]
              exact LocMap.envMatches_shift hMatch
            have hWbEnv' : WbEnvMatch (res.wbVar?.map (· + (k1 + k2 + 5)))
                (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 env' := by
              rw [hEvalAddr]; dsimp only [WbEnvMatch]
              cases hW0 : res.wbVar? with
              | none =>
                  cases hWb0 : wb0 with
                  | none => trivial
                  | some p => rw [hW0, hWb0] at hWbEnv; exact hWbEnv
              | some wv =>
                  cases hWb0 : wb0 with
                  | none => rw [hW0, hWb0] at hWbEnv; exact hWbEnv
                  | some p =>
                      rw [hW0, hWb0] at hWbEnv; dsimp only [Option.map] at hWbEnv ⊢
                      rw [show env' = pTail ++ (pAddr ++ env) by simp [env', List.append_assoc], ← hLenTail, envGet_append_shift]
                      exact hWbEnv
            have hWbRes := checkAddrWbUpdate_sound useTpidr cc fs st addr
              (LocMap.shift st.locMap (res.pushed + k1 + k2 + 5))
              lm1 spOff1 (res.wbVar?.map (· + (k1 + k2 + 5))) env' s
              hWb hMatchShift hSp hWbEnv'
            dsimp only at hWbRes; rw [hEvalAddr] at hWbRes; dsimp only at hWbRes
            have hFinish :
                ((arm64StateOwnOpt useTpidr (arm64ApplyRegs rb1 s) ∗
                  (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memWrite ea0 4, .memWrite (ea0 + 4#64) 4]) ∗
                  AtomSep.ptsTo ea0 .full newBs) ∗
                  (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                    (AtomSep.ptsTo ea0 .full newBs -∗ k env'))) ⊢
                (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb1 s) ∗
                  (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memWrite ea0 4, .memWrite (ea0 + 4#64) 4]) ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := spOff1 } st.savedMap (arm64ApplyRegs rb1 s) ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := spOff1 } st.retState (arm64ApplyRegs rb1 s) ∗
                  k env') := by
              have hEqW :
                  ((arm64StateOwnOpt useTpidr (arm64ApplyRegs rb1 s) ∗
                    (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memWrite ea0 4, .memWrite (ea0 + 4#64) 4]) ∗
                    AtomSep.ptsTo ea0 .full newBs) ∗
                    (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                      (AtomSep.ptsTo ea0 .full newBs -∗ k env'))) =
                  (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb1 s) ∗
                    (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memWrite ea0 4, .memWrite (ea0 + 4#64) 4]) ∗
                    PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                    ((AtomSep.ptsTo ea0 .full newBs -∗ k env') ∗ AtomSep.ptsTo ea0 .full newBs)) := by sep_perm
              rw [hEqW]
              exact AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (hWbRes.2.2.2.1.symm ▸ AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (hWbRes.2.2.2.2.symm ▸ AtomSep.Entails.refl _)
                      (AtomSep.sepImp_elim (AtomSep.Entails.refl _)))))
            refine AtomSep.Entails.trans hFinish ?_
            exact arm64_step_post_intro_opt useTpidr lm cfg cc fs { st with locMap := lm1, spOffset := spOff1 }
              (arm64ApplyRegs rb1 s) env' (tr ++ [.pc pc, .memWrite ea0 4, .memWrite (ea0 + 4#64) 4]) k
              hWbRes.1 hWbRes.2.1 (by rw [hWbRes.2.2.1, hTls])

private theorem checkSpAdjustInsn_sound
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (op : AddSubOp) (imm12 : BitVec 12) (shift12 : Bool)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkSpAdjustInsn op imm12 shift12 st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.addSubImm .W64 op .sp .sp imm12 shift12) st st' ops := by
  dsimp only [checkSpAdjustInsn] at hChk
  cases ops with
  | cons _ _ => simp at hChk
  | nil =>
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
      cases hHas : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp
      · rw [hHas] at hChk; simp only [Bool.false_eq_true, ↓reduceIte] at hChk
        let imm64 : BitVec 64 := if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
        cases op with
        | ADDS | SUBS => simp at hChk
        | SUB =>
            simp only [Option.some.injEq] at hChk; subst hChk
            refine arm64_insnSimOk_intro_opt useTpidr lm ctx cc pc (pc + 4#64) (.addSubImm .W64 .SUB .sp .sp imm12 shift12) st _ []
              fun envCtx cfg onExit fs env tr s k hMatch hSp hTls => ?_
            dsimp only [wpOps]
            let newSp : BitVec 64 := s.sp - imm64
            let rb' := (AtomSep.MachineRegs.ofState s).writeReg64 .sp newSp
            have hEval : AtomSep.evalPureInstr? pc (.addSubImm .W64 .SUB .sp .sp imm12 shift12)
                (AtomSep.MachineRegs.ofState s) = some (pc + 4#64, rb') := rfl
            have hStep := arm64_step_pure_wp_opt useTpidr lm (onExit := onExit) (pc := pc) (nextPc := pc + 4#64)
              (insn := .addSubImm .W64 .SUB .sp .sp imm12 shift12) (s := s) (rb' := rb') (tr := tr)
              hEval rfl (fun _ => by cases shift12 <;> rfl)
            have hPre :
                (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.addSubImm .W64 .SUB .sp .sp imm12 shift12) ∗
                  arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗ k env) =
                ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.addSubImm .W64 .SUB .sp .sp imm12 shift12) ∗
                  arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr) ∗
                  (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗ k env)) := by sep_perm
            refine AtomSep.Entails.trans (entails_of_eq hPre) ?_
            refine AtomSep.Entails.trans ((arm64L0MachineOpt useTpidr).wpAtEffAt_frame _ hStep) ?_
            refine (arm64L0MachineOpt useTpidr).wpAtEffAt_conseq (AtomSep.Entails.refl _) (AtomSep.Entails.refl _) ?_
            let s' := arm64ApplyRegs rb' s
            have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                (@LocMap.kill Arm64Loc arm64LocDecEq st.locMap .sp) env s' := by
              letI : DecidableEq Arm64Loc := arm64LocDecEq
              intro l v hlk
              by_cases hl : l = .sp
              · subst hl; simp [LocMap.lookup_kill_self] at hlk
              · rw [LocMap.lookup_kill_ne _ hl] at hlk
                rw [arm64ApplyRegs_readLoc, readMachineRegs_writeReg64_sp]
                simp only [hl, ↓reduceIte, Arm64Loc.readMachineRegs_ofState]
                exact hMatch l v hlk
            have hSp' : s'.sp = ({ fs with spOffset := st.spOffset - (imm64.toNat : Int) } : FrameState Arm64Loc).currentSp := by
              rw [arm64ApplyRegs_sp]
              dsimp only [rb', AtomSep.MachineRegs.writeReg64, newSp]
              have hNeg : intToBv64 (-(imm64.toNat : Int)) = -imm64 := by
                rw [intToBv64_neg_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
              have hAdj := FrameState.currentSp_adjustSp { fs with spOffset := st.spOffset } (-(imm64.toNat : Int))
              dsimp only [FrameState.adjustSp] at hAdj
              rw [← Int.sub_eq_add_neg] at hAdj
              rw [hAdj, ← hSp, hNeg, BitVec.sub_eq_add_neg]
            have hPmEq : PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s =
                PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset - (imm64.toNat : Int) } st.savedMap s' := by
              rw [preservedMap_interp_spOffset_irrel useTpidr fs (st.spOffset - (imm64.toNat : Int)) st.spOffset]
              exact (preservedMap_interp_writeSp_of_not_hasInReg useTpidr { fs with spOffset := st.spOffset } st.savedMap s newSp hHas).symm
            have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s =
                retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset - (imm64.toNat : Int) } st.retState s' := by
              change retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s =
                retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s'
              exact (retAddrRes_writeSp_eq useTpidr cc _ _ s newSp).symm
            have hReorg :
                ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc])) ∗
                  (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗ k env)) ⊢
                (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc]) ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset - (imm64.toNat : Int) } st.savedMap s' ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset - (imm64.toNat : Int) } st.retState s' ∗ k env) := by
              refine AtomSep.Entails.trans (entails_of_eq (by sep_perm)) ?_
              exact AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (entails_of_eq hPmEq)
                    (AtomSep.sepConj_mono (entails_of_eq hRetEq) (AtomSep.Entails.refl _))))
            refine AtomSep.Entails.trans hReorg ?_
            exact arm64_step_post_intro_opt useTpidr lm cfg cc fs
              { st with locMap := @LocMap.kill Arm64Loc arm64LocDecEq st.locMap .sp,
                        spOffset := st.spOffset - (imm64.toNat : Int) }
              s' env (tr ++ [.pc pc]) k
              hMatch' hSp' (by rw [arm64ApplyRegs_tpidr]; exact hTls)
        | ADD =>
            simp only [Option.some.injEq] at hChk; subst hChk
            refine arm64_insnSimOk_intro_opt useTpidr lm ctx cc pc (pc + 4#64) (.addSubImm .W64 .ADD .sp .sp imm12 shift12) st _ []
              fun envCtx cfg onExit fs env tr s k hMatch hSp hTls => ?_
            dsimp only [wpOps]
            let newSp : BitVec 64 := s.sp + imm64
            let rb' := (AtomSep.MachineRegs.ofState s).writeReg64 .sp newSp
            have hEval : AtomSep.evalPureInstr? pc (.addSubImm .W64 .ADD .sp .sp imm12 shift12)
                (AtomSep.MachineRegs.ofState s) = some (pc + 4#64, rb') := rfl
            have hStep := arm64_step_pure_wp_opt useTpidr lm (onExit := onExit) (pc := pc) (nextPc := pc + 4#64)
              (insn := .addSubImm .W64 .ADD .sp .sp imm12 shift12) (s := s) (rb' := rb') (tr := tr)
              hEval rfl (fun _ => by cases shift12 <;> rfl)
            have hPre :
                (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.addSubImm .W64 .ADD .sp .sp imm12 shift12) ∗
                  arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗ k env) =
                ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.addSubImm .W64 .ADD .sp .sp imm12 shift12) ∗
                  arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr) ∗
                  (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗ k env)) := by sep_perm
            refine AtomSep.Entails.trans (entails_of_eq hPre) ?_
            refine AtomSep.Entails.trans ((arm64L0MachineOpt useTpidr).wpAtEffAt_frame _ hStep) ?_
            refine (arm64L0MachineOpt useTpidr).wpAtEffAt_conseq (AtomSep.Entails.refl _) (AtomSep.Entails.refl _) ?_
            let s' := arm64ApplyRegs rb' s
            have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                (@LocMap.kill Arm64Loc arm64LocDecEq st.locMap .sp) env s' := by
              letI : DecidableEq Arm64Loc := arm64LocDecEq
              intro l v hlk
              by_cases hl : l = .sp
              · subst hl; simp [LocMap.lookup_kill_self] at hlk
              · rw [LocMap.lookup_kill_ne _ hl] at hlk
                rw [arm64ApplyRegs_readLoc, readMachineRegs_writeReg64_sp]
                simp only [hl, ↓reduceIte, Arm64Loc.readMachineRegs_ofState]
                exact hMatch l v hlk
            have hSp' : s'.sp = ({ fs with spOffset := st.spOffset + (imm64.toNat : Int) } : FrameState Arm64Loc).currentSp := by
              rw [arm64ApplyRegs_sp]
              dsimp only [rb', AtomSep.MachineRegs.writeReg64, newSp]
              have hAdj := FrameState.currentSp_adjustSp { fs with spOffset := st.spOffset } (imm64.toNat : Int)
              dsimp only [FrameState.adjustSp] at hAdj
              rw [hAdj, ← hSp, intToBv64_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
            have hPmEq : PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s =
                PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset + (imm64.toNat : Int) } st.savedMap s' := by
              rw [preservedMap_interp_spOffset_irrel useTpidr fs (st.spOffset + (imm64.toNat : Int)) st.spOffset]
              exact (preservedMap_interp_writeSp_of_not_hasInReg useTpidr { fs with spOffset := st.spOffset } st.savedMap s newSp hHas).symm
            have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s =
                retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset + (imm64.toNat : Int) } st.retState s' := by
              change retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s =
                retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s'
              exact (retAddrRes_writeSp_eq useTpidr cc _ _ s newSp).symm
            have hReorg :
                ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc])) ∗
                  (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗ k env)) ⊢
                (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc]) ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset + (imm64.toNat : Int) } st.savedMap s' ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset + (imm64.toNat : Int) } st.retState s' ∗ k env) := by
              refine AtomSep.Entails.trans (entails_of_eq (by sep_perm)) ?_
              exact AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (entails_of_eq hPmEq)
                    (AtomSep.sepConj_mono (entails_of_eq hRetEq) (AtomSep.Entails.refl _))))
            refine AtomSep.Entails.trans hReorg ?_
            exact arm64_step_post_intro_opt useTpidr lm cfg cc fs
              { st with locMap := @LocMap.kill Arm64Loc arm64LocDecEq st.locMap .sp,
                        spOffset := st.spOffset + (imm64.toNat : Int) }
              s' env (tr ++ [.pc pc]) k
              hMatch' hSp' (by rw [arm64ApplyRegs_tpidr]; exact hTls)
      · rw [hHas] at hChk; simp at hChk

private theorem checkLoadAtmInsn_sound
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr) (sz : MemWidth) (acq : Bool) (rn rt : Reg)
    (st st' : Arm64StepState) (ops : List Op)
    (hExecEq : ∀ u : _root_.Arm64.State, execInstPure insn u = execInstPure (.ldxr sz true rn rt) u)
    (hNotSvc : insn ≠ .system false 0#16)
    (hDitCov : isDitCovered insn = true)
    (hEffEq : ∀ (ea : BitVec 64) (u u' : _root_.Arm64.State),
      sz.isAligned ea = true → checkRegSPAligned u rn = true → u.readReg64 rn = ea →
      u.mem.canRead ea sz.bytes = true → instEffectsBase u u' insn = [.memRead ea sz.bytes])
    (hChk : checkLdxrInsn cc sz acq rn rt st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) insn st st' ops := by
  dsimp only [checkLdxrInsn] at hChk
  rcases hB : lookupRegOps st.locMap rn with _ | ⟨bOps, kb, bVar⟩
  · rw [hB] at hChk; cases hChk
  · rw [hB] at hChk; dsimp only at hChk
    let spInfo := baseSpOps rn bVar
    let alOps := natAlignAssertOps spInfo.2.2 sz
    let ka := natAlignAssertPushed sz
    let bVar2 := spInfo.2.2 + ka
    let ord : AtomOrd := if acq then .acquire else .relaxed
    let extOps := loadExtOps (ldxrRegWidth sz) sz false
    let expected := bOps ++ spInfo.1 ++ alOps ++ [.loadAtm (arm64MemWidthToMemW sz) ord bVar2] ++ extOps
    cases hEq : arm64OpsEq ops expected
    · rw [hEq] at hChk; simp at hChk
    · rw [hEq] at hChk; simp only [↓reduceIte] at hChk
      have hOps : ops = expected := by simpa using hEq
      let totalShift := kb + spInfo.2.1 + ka + 1 + extOps.length
      rcases hGpr : checkGprWriteUpdate cc st rt (LocMap.shift st.locMap totalShift) 0 with _ | lm1
      · rw [hGpr] at hChk; cases hChk
      · rw [hGpr] at hChk; simp only [Option.some.injEq] at hChk; subst hChk
        refine arm64_insnSimOk_intro_opt useTpidr lm ctx cc pc (pc + 4#64) insn st _ ops
          fun envCtx cfg onExit fs env tr s k hMatch hSp hTls => ?_
        let ea0 := (AtomSep.MachineRegs.ofState s).readReg64 rn
        let mc : AtomSep.SepProp := match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits sz.bytes
        have hPrep :
            wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k ⊢
              ∃ₛ pPre : List Val,
                ⌜pPre.length = kb + spInfo.2.1 + ka ∧
                  AtomSep.checkRegSPAlignedPure (AtomSep.MachineRegs.ofState s) rn = true ∧
                  sz.isAligned ea0 = true⌝ ∗ mc ∗
                ∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8),
                  ⌜bs.length = sz.bytes⌝ ∗ AtomSep.ptsTo ea0 dq bs ∗
                  (AtomSep.ptsTo ea0 dq bs -∗
                    wpOps arm64V4Arch lm envCtx cfg fs.ab onExit extOps
                      (Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pPre ++ env)) k) := by
          rw [hOps]
          dsimp only [expected]
          rw [arm64_wpOps_append, arm64_wpOps_append, arm64_wpOps_append, arm64_wpOps_append]
          refine AtomSep.Entails.trans (wpOps_lookupRegOps lm envCtx cfg fs.ab onExit st.locMap rn bOps kb bVar env s hMatch hB _) ?_
          refine AtomSep.sepExists_elim fun p1 => AtomSep.pure_sepConj_elim_left fun ⟨hL1, hV1⟩ => ?_
          refine AtomSep.Entails.trans (wpOps_baseSpOps lm envCtx cfg fs.ab onExit rn bVar (p1 ++ env) s hV1 _) ?_
          refine AtomSep.sepExists_elim fun p2 => AtomSep.pure_sepConj_elim_left fun ⟨hL2, hV2, hSpAl⟩ => ?_
          refine AtomSep.Entails.trans (wpOps_natAlignAssertOps lm envCtx cfg fs.ab onExit spInfo.2.2 sz
            (p2 ++ (p1 ++ env)) ea0 hV2 _) ?_
          refine AtomSep.sepExists_elim fun p3 => AtomSep.pure_sepConj_elim_left fun ⟨hL3, hAl⟩ => ?_
          have hL3' : p3.length = ka := by cases sz <;> exact hL3
          have hV3 : envGet (p3 ++ (p2 ++ (p1 ++ env))) bVar2 = .int .w64 ea0 := by
            dsimp only [bVar2]; rw [← hL3', envGet_append_shift]; exact hV2
          simp only [wpOps, wpOp, hV3, Val.as64, arm64MemWidthToMemW_bytes]
          have hAssoc : p3 ++ (p2 ++ (p1 ++ env)) = (p3 ++ p2 ++ p1) ++ env := by simp [List.append_assoc]
          rw [hAssoc]
          refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ (p3 ++ p2 ++ p1))
          refine AtomSep.pure_sepConj_intro_left ⟨by simp only [List.length_append, hL1, hL2, hL3', spInfo]; omega, hSpAl, hAl⟩ ?_
          have hCr := arm64EmitLeak_memRead_to_credits lm ea0 (arm64MemWidthToMemW sz)
          rw [arm64MemWidthToMemW_bytes] at hCr
          exact AtomSep.sepConj_mono hCr (AtomSep.Entails.refl _)
        refine AtomSep.Entails.trans
          (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
            (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hPrep))))))) ?_
        simp only [AtomSep.sepExists_sepConj_right]
        refine AtomSep.sepExists_elim fun pPre => AtomSep.sepExists_elim fun dq => AtomSep.sepExists_elim fun bs => ?_
        have hPull :
            (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
              arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
              PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
              retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
              ⌜pPre.length = kb + spInfo.2.1 + ka ∧
                AtomSep.checkRegSPAlignedPure (AtomSep.MachineRegs.ofState s) rn = true ∧
                sz.isAligned ea0 = true⌝ ∗ mc ∗
              ⌜bs.length = sz.bytes⌝ ∗ AtomSep.ptsTo ea0 dq bs ∗
              (AtomSep.ptsTo ea0 dq bs -∗
                wpOps arm64V4Arch lm envCtx cfg fs.ab onExit extOps
                  (Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pPre ++ env)) k)) ⊢
            (⌜pPre.length = kb + spInfo.2.1 + ka ∧
                AtomSep.checkRegSPAlignedPure (AtomSep.MachineRegs.ofState s) rn = true ∧
                sz.isAligned ea0 = true ∧ bs.length = sz.bytes⌝ ∗
              ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
                mc ∗ arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗ AtomSep.ptsTo ea0 dq bs) ∗
                (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                  (AtomSep.ptsTo ea0 dq bs -∗
                    wpOps arm64V4Arch lm envCtx cfg fs.ab onExit extOps
                      (Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pPre ++ env)) k)))) := by
          have hEq1 :
              (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
                arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                ⌜pPre.length = kb + spInfo.2.1 + ka ∧
                  AtomSep.checkRegSPAlignedPure (AtomSep.MachineRegs.ofState s) rn = true ∧
                  sz.isAligned ea0 = true⌝ ∗ mc ∗
                ⌜bs.length = sz.bytes⌝ ∗ AtomSep.ptsTo ea0 dq bs ∗
                (AtomSep.ptsTo ea0 dq bs -∗
                  wpOps arm64V4Arch lm envCtx cfg fs.ab onExit extOps
                    (Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pPre ++ env)) k)) =
              (⌜pPre.length = kb + spInfo.2.1 + ka ∧
                  AtomSep.checkRegSPAlignedPure (AtomSep.MachineRegs.ofState s) rn = true ∧
                  sz.isAligned ea0 = true⌝ ∗ ⌜bs.length = sz.bytes⌝ ∗
                ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
                  mc ∗ arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗ AtomSep.ptsTo ea0 dq bs) ∗
                  (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                    (AtomSep.ptsTo ea0 dq bs -∗
                      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit extOps
                        (Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pPre ++ env)) k)))) := by sep_perm
          refine AtomSep.Entails.trans (entails_of_eq hEq1) ?_
          refine AtomSep.pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ =>
            AtomSep.pure_sepConj_elim_left fun h4 =>
              AtomSep.pure_sepConj_intro_left ⟨h1, h2, h3, h4⟩ (AtomSep.Entails.refl _)
        refine AtomSep.Entails.trans hPull ?_
        refine AtomSep.pure_sepConj_elim_left fun ⟨hLenPre, hSpAl, hAl, hLenBs⟩ => ?_
        have hStep := arm64_step_loadAtm_wp useTpidr lm (onExit := onExit) (pc := pc) (ea := ea0)
          (insn := insn) (sz := sz) (rn := rn) (rt := rt) (s := s) (dq := dq) (bs := bs) (tr := tr)
          hExecEq hNotSvc hDitCov (fun u u' hSpU hEaU hCanSz => hEffEq ea0 u u' hAl hSpU hEaU hCanSz)
          hSpAl rfl hAl hLenBs
        refine AtomSep.Entails.trans ((arm64L0MachineOpt useTpidr).wpAtEffAt_frame _ hStep) ?_
        refine (arm64L0MachineOpt useTpidr).wpAtEffAt_conseq (AtomSep.Entails.refl _) (AtomSep.Entails.refl _) ?_
        let rawVal := AtomSep.decodeMemSizedPure sz false bs 0
        let rb' := (AtomSep.MachineRegs.ofState s).writeReg (ldxrRegWidth sz) rt rawVal
        let s' := arm64ApplyRegs rb' s
        have hApply :
            ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memRead ea0 sz.bytes]) ∗
              AtomSep.ptsTo ea0 dq bs) ∗
              (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                (AtomSep.ptsTo ea0 dq bs -∗
                  wpOps arm64V4Arch lm envCtx cfg fs.ab onExit extOps
                    (Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pPre ++ env)) k))) ⊢
            (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memRead ea0 sz.bytes]) ∗
              PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
              retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
              wpOps arm64V4Arch lm envCtx cfg fs.ab onExit extOps
                (Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pPre ++ env)) k) := by
          have hEqW :
              ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memRead ea0 sz.bytes]) ∗
                AtomSep.ptsTo ea0 dq bs) ∗
                (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                  (AtomSep.ptsTo ea0 dq bs -∗
                    wpOps arm64V4Arch lm envCtx cfg fs.ab onExit extOps
                      (Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pPre ++ env)) k))) =
              (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memRead ea0 sz.bytes]) ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                ((AtomSep.ptsTo ea0 dq bs -∗
                  wpOps arm64V4Arch lm envCtx cfg fs.ab onExit extOps
                    (Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pPre ++ env)) k) ∗
                  AtomSep.ptsTo ea0 dq bs)) := by sep_perm
          rw [hEqW]
          exact AtomSep.sepConj_mono (AtomSep.Entails.refl _)
            (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _) (AtomSep.sepImp_elim (AtomSep.Entails.refl _)))))
        refine AtomSep.Entails.trans hApply ?_
        have hExt := wpOps_loadExtOps lm envCtx cfg fs.ab onExit (ldxrRegWidth sz) sz false bs (pPre ++ env) k
        refine AtomSep.Entails.trans
          (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
            (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hExt)))) ?_
        simp only [AtomSep.sepExists_sepConj_right]
        refine AtomSep.sepExists_elim fun pExt => ?_
        refine AtomSep.Entails.trans (by
          have hEqE :
              (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memRead ea0 sz.bytes]) ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                (⌜pExt.length = extOps.length ∧
                    envGet (pExt ++ Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pPre ++ env)) 0 =
                      .int .w64 (match ldxrRegWidth sz with | .W64 => rawVal | .W32 => (rawVal.truncate 32).zeroExtend 64)⌝ ∗
                  k (pExt ++ Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pPre ++ env)))) =
              (⌜pExt.length = extOps.length ∧
                  envGet (pExt ++ Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pPre ++ env)) 0 =
                    .int .w64 (match ldxrRegWidth sz with | .W64 => rawVal | .W32 => (rawVal.truncate 32).zeroExtend 64)⌝ ∗
                (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memRead ea0 sz.bytes]) ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                  k (pExt ++ Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pPre ++ env)))) := by sep_perm
          rw [hEqE]; exact AtomSep.Entails.refl _) ?_
        refine AtomSep.pure_sepConj_elim_left fun ⟨hLenExt, hRes0⟩ => ?_
        let env' := pExt ++ Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pPre ++ env)
        have hShiftLen : (pExt ++ [Val.decodeLE (arm64MemWidthToMemW sz) bs] ++ pPre).length = totalShift := by
          simp only [List.length_append, List.length_singleton, hLenExt, hLenPre, totalShift]; omega
        have hMatchShift : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
            (LocMap.shift st.locMap totalShift) env' s := by
          letI : DecidableEq Arm64Loc := arm64LocDecEq
          rw [show env' = (pExt ++ [Val.decodeLE (arm64MemWidthToMemW sz) bs] ++ pPre) ++ env by
            simp [env', List.append_assoc], ← hShiftLen]
          exact LocMap.envMatches_shift hMatch
        have hGprRes := checkGprWriteUpdate_sound useTpidr cc { fs with spOffset := st.spOffset } st
          (ldxrRegWidth sz) rt (LocMap.shift st.locMap totalShift) lm1 0 env' s rawVal hGpr hMatchShift hRes0
        dsimp only at hGprRes
        refine AtomSep.Entails.trans
          (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
            (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
              (AtomSep.sepConj_mono (entails_of_eq hGprRes.2.2.2.1.symm)
                (AtomSep.sepConj_mono (entails_of_eq hGprRes.2.2.2.2.symm)
                  (AtomSep.Entails.refl _))))) ?_
        exact arm64_step_post_intro_opt useTpidr lm cfg cc fs { st with locMap := lm1 }
          s' env' (tr ++ [.pc pc, .memRead ea0 sz.bytes]) k
          hGprRes.1 (by rw [hGprRes.2.1, hSp]) (by rw [hGprRes.2.2.1, hTls])

private def truncValForMemWidth (sz : MemWidth) (v : BitVec 64) : Val :=
  match sz with
  | .X64 => .int .w64 v
  | .W32 => .int .w32 (v.truncate 32)
  | .H16 => .int .w16 (v.truncate 16)
  | .B8 => .int .w8 (v.truncate 8)

private theorem encodeLE_truncValForMemWidth (sz : MemWidth) (v : BitVec 64) :
    Val.encodeLE (arm64MemWidthToMemW sz) (truncValForMemWidth sz v) =
      AtomSep.encodeMemSizedPure sz v :=
  encodeLE_arm64MemWidth_eq sz v

private theorem wpOps_strTruncInfo
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (sz : MemWidth) (eaVar vVar : VarId) (kv : Nat) (env : List Val)
    (eaVal vVal : BitVec 64)
    (hEa : envGet env (eaVar + kv) = .int .w64 eaVal)
    (hV : envGet env vVar = .int .w64 vVal)
    (k : List Val → AtomSep.SepProp) :
    let ti := strTruncInfo sz eaVar vVar kv
    wpOps arm64V4Arch lm envCtx cfg ab onExit ti.1 env k ⊢
      ∃ₛ pT : List Val,
        ⌜pT.length = ti.2.1 ∧
          envGet (pT ++ env) ti.2.2.1 = truncValForMemWidth sz vVal ∧
          envGet (pT ++ env) ti.2.2.2 = .int .w64 eaVal⌝ ∗
        k (pT ++ env) := by
  cases sz with
  | X64 =>
      dsimp only [strTruncInfo, wpOps, truncValForMemWidth]
      exact sep_exists_pushed [] ⟨rfl, hV, hEa⟩
  | B8 =>
      simp only [strTruncInfo, arm64MemWidthToW, wpOps, wpOp, evalCorePureOp, envGetList,
        List.map_cons, List.map_nil, argAt, Val.asInt, List.getD_cons_zero, hV, ↓reduceDIte]
      exact sep_exists_pushed [.int .w8 (vVal.truncate 8)] ⟨rfl, rfl, by simpa [envGet_succ] using hEa⟩
  | H16 =>
      simp only [strTruncInfo, arm64MemWidthToW, wpOps, wpOp, evalCorePureOp, envGetList,
        List.map_cons, List.map_nil, argAt, Val.asInt, List.getD_cons_zero, hV, ↓reduceDIte]
      exact sep_exists_pushed [.int .w16 (vVal.truncate 16)] ⟨rfl, rfl, by simpa [envGet_succ] using hEa⟩
  | W32 =>
      simp only [strTruncInfo, arm64MemWidthToW, wpOps, wpOp, evalCorePureOp, envGetList,
        List.map_cons, List.map_nil, argAt, Val.asInt, List.getD_cons_zero, hV, ↓reduceDIte]
      exact sep_exists_pushed [.int .w32 (vVal.truncate 32)] ⟨rfl, rfl, by simpa [envGet_succ] using hEa⟩

private theorem bv_zeroExtend_64_inj {n : Nat} (hn : n ≤ 64) {a b : BitVec n}
    (h : a.zeroExtend 64 = b.zeroExtend 64) : a = b := by
  apply BitVec.eq_of_toNat_eq
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth] at h1
  have ha : a.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) hn)
  have hb : b.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) hn)
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  exact h1

private theorem cas_matched_eq (sz : MemWidth) (bs : List (BitVec 8)) (rsv : BitVec 64) :
    decide (Val.decodeLE (arm64MemWidthToMemW sz) bs = truncValForMemWidth sz rsv) =
      (AtomSep.decodeMemSizedPure sz false bs 0 == AtomSep.casExpectedPure sz rsv) := by
  cases sz with
  | X64 =>
      simp only [arm64MemWidthToMemW, Val.decodeLE, truncValForMemWidth,
        AtomSep.decodeMemSizedPure, AtomSep.casExpectedPure,
        Val.int.injEq, true_and, heq_eq_eq]
      exact Bool.eq_iff_iff.mpr (by simp)
  | W32 =>
      simp only [arm64MemWidthToMemW, Val.decodeLE, truncValForMemWidth,
        AtomSep.decodeMemSizedPure, AtomSep.casExpectedPure, Bool.false_eq_true, ↓reduceIte,
        Val.int.injEq, true_and, heq_eq_eq]
      refine Bool.eq_iff_iff.mpr ?_
      simp only [decide_eq_true_eq, beq_iff_eq]
      exact ⟨fun h => by rw [h], fun h => bv_zeroExtend_64_inj (by omega) h⟩
  | H16 =>
      simp only [arm64MemWidthToMemW, Val.decodeLE, truncValForMemWidth,
        AtomSep.decodeMemSizedPure, AtomSep.casExpectedPure, Bool.false_eq_true, ↓reduceIte,
        Val.int.injEq, true_and, heq_eq_eq]
      refine Bool.eq_iff_iff.mpr ?_
      simp only [decide_eq_true_eq, beq_iff_eq]
      exact ⟨fun h => by rw [h], fun h => bv_zeroExtend_64_inj (by omega) h⟩
  | B8 =>
      simp only [arm64MemWidthToMemW, Val.decodeLE, truncValForMemWidth,
        AtomSep.decodeMemSizedPure, AtomSep.casExpectedPure, Bool.false_eq_true, ↓reduceIte,
        Val.int.injEq, true_and, heq_eq_eq]
      refine Bool.eq_iff_iff.mpr ?_
      simp only [decide_eq_true_eq, beq_iff_eq]
      exact ⟨fun h => by rw [h], fun h => bv_zeroExtend_64_inj (by omega) h⟩

private theorem nat_testBit_add_pow2 (y k i : Nat) (hy : y < 2 ^ k) :
    (y + 2 ^ k).testBit i = (y.testBit i || decide (k = i)) := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
  by_cases hi : i < k
  · have hne : k ≠ i := by omega
    simp only [hne, decide_false, Bool.or_false]
    have hmod : (y + 2 ^ k) % 2 ^ k = y := by
      rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hy]
    have htb1 : (y + 2 ^ k).testBit i = ((y + 2 ^ k) % 2 ^ k).testBit i := by
      rw [Nat.testBit_mod_two_pow]; simp [hi]
    rw [htb1, hmod]
  · by_cases hik : i = k
    · subst hik
      have hdiv : (y + 2 ^ i) / 2 ^ i = 1 := by
        rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hy]
      simp only [decide_true, Bool.or_true, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      decide
    · have hgt : k < i := by omega
      have hne : k ≠ i := by omega
      have hlt1 : y < 2 ^ i := Nat.lt_trans hy (Nat.pow_lt_pow_right (by omega) hgt)
      have hlt2 : y + 2 ^ k < 2 ^ i := by
        have : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp only [hne, decide_false, Bool.or_false, Nat.testBit_lt_two_pow hlt1,
        Nat.testBit_lt_two_pow hlt2]

private theorem nat_xor_pow2_eq (x k : Nat) (hx : x < 2 ^ (k + 1)) :
    x ^^^ (2 ^ k) = if x < 2 ^ k then x + 2 ^ k else x - 2 ^ k := by
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hlt : x < 2 ^ k
  · simp only [hlt, ↓reduceIte, nat_testBit_add_pow2 x k i hlt]
    by_cases hik : k = i
    · subst hik
      have hx0 : x.testBit k = false := Nat.testBit_lt_two_pow hlt
      simp [hx0]
    · simp [hik]
  · simp only [hlt, ↓reduceIte]
    have hge : 2 ^ k ≤ x := by omega
    have hsub : x - 2 ^ k < 2 ^ k := by omega
    have hrec : (x - 2 ^ k) + 2 ^ k = x := Nat.sub_add_cancel hge
    have hsum : x.testBit i = ((x - 2 ^ k).testBit i || decide (k = i)) := by
      have h := nat_testBit_add_pow2 (x - 2 ^ k) k i hsub
      rwa [hrec] at h
    rw [hsum]
    by_cases hik : k = i
    · subst hik
      have hs0 : (x - 2 ^ k).testBit k = false := Nat.testBit_lt_two_pow hsub
      simp [hs0]
    · simp [hik]

private theorem bv_xor_signBit_ult_eq_slt {n : Nat} (hn0 : 0 < n) (hn64 : n ≤ 64)
    (a b : BitVec n) :
    BitVec.ult ((a.zeroExtend 64) ^^^ (1#64 <<< (n - 1)))
      ((b.zeroExtend 64) ^^^ (1#64 <<< (n - 1))) = a.slt b := by
  have hk : n - 1 + 1 = n := by omega
  have hsb : (1#64 <<< (n - 1)).toNat = 2 ^ (n - 1) := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    have h1 : 1 % 2 ^ 64 = 1 := by decide
    rw [h1, Nat.one_shiftLeft]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  have ha64 : (a.zeroExtend 64).toNat = a.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) hn64))
  have hb64 : (b.zeroExtend 64).toNat = b.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) hn64))
  have haXor : ((a.zeroExtend 64) ^^^ (1#64 <<< (n - 1))).toNat =
      if a.toNat < 2 ^ (n - 1) then a.toNat + 2 ^ (n - 1) else a.toNat - 2 ^ (n - 1) := by
    rw [BitVec.toNat_xor, ha64, hsb]
    exact nat_xor_pow2_eq a.toNat (n - 1) (hk.symm ▸ a.isLt)
  have hbXor : ((b.zeroExtend 64) ^^^ (1#64 <<< (n - 1))).toNat =
      if b.toNat < 2 ^ (n - 1) then b.toNat + 2 ^ (n - 1) else b.toNat - 2 ^ (n - 1) := by
    rw [BitVec.toNat_xor, hb64, hsb]
    exact nat_xor_pow2_eq b.toNat (n - 1) (hk.symm ▸ b.isLt)
  have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    have h : 2 ^ (n - 1 + 1) = 2 ^ (n - 1) + 2 ^ (n - 1) := by rw [Nat.pow_succ]; omega
    rwa [hk] at h
  rw [BitVec.ult, BitVec.slt_eq_decide, haXor, hbXor,
      BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  have h2a : (2 * a.toNat < 2 ^ n) ↔ (a.toNat < 2 ^ (n - 1)) := by omega
  have h2b : (2 * b.toNat < 2 ^ n) ↔ (b.toNat < 2 ^ (n - 1)) := by omega
  refine Bool.eq_iff_iff.mpr ?_
  simp only [decide_eq_true_eq, h2a, h2b]
  split <;> split <;> omega

private theorem bv_and_mask_zeroExtend {n : Nat} (hn : n < 64) (x : BitVec n) :
    (x.zeroExtend 64) &&& ((1#64 <<< n) - 1#64) = x.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  have hx64 : (x.zeroExtend 64).toNat = x.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
  have hmask : ((1#64 <<< n) - 1#64).toNat = 2 ^ n - 1 := by
    have h1 : (1#64 <<< n).toNat = 2 ^ n := by
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      have h1m : 1 % 2 ^ 64 = 1 := by decide
      rw [h1m, Nat.one_shiftLeft]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hn)
    have hge1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    have hlt64 : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hn
    rw [BitVec.toNat_sub, h1]
    simp only [BitVec.toNat_ofNat]
    have : 1 % 2 ^ 64 = 1 := by decide
    rw [this]; omega
  rw [BitVec.toNat_and, hx64, hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]

private theorem bv_and_mask_eq_trunc_zeroExtend {n : Nat} (hn : n < 64) (r : BitVec 64) :
    r &&& ((1#64 <<< n) - 1#64) = (r.truncate n).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  have hmask : ((1#64 <<< n) - 1#64).toNat = 2 ^ n - 1 := by
    have h1 : (1#64 <<< n).toNat = 2 ^ n := by
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      have h1m : 1 % 2 ^ 64 = 1 := by decide
      rw [h1m, Nat.one_shiftLeft]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hn)
    have hge1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    have hlt64 : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hn
    rw [BitVec.toNat_sub, h1]
    simp only [BitVec.toNat_ofNat]
    have : 1 % 2 ^ 64 = 1 := by decide
    rw [this]; omega
  rw [BitVec.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth]
  exact (Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos n))
    (Nat.pow_lt_pow_right (by omega) hn))).symm

private theorem bv_trunc_and_mask {n : Nat} (hn : n < 64) (x : BitVec 64) :
    (x &&& ((1#64 <<< n) - 1#64)).truncate n = x.truncate n := by
  rw [bv_and_mask_eq_trunc_zeroExtend hn]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hlt : x.toNat % 2 ^ n < 2 ^ 64 :=
    Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos n)) (Nat.pow_lt_pow_right (by omega) hn)
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_mod]

private theorem bv_ult_zeroExtend_64 {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    BitVec.ult (a.zeroExtend 64) (b.zeroExtend 64) = a.ult b := by
  simp only [BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have ha : a.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) hn)
  have hb : b.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) hn)
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv_trunc_zeroExtend_add {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    (a.zeroExtend 64 + b.zeroExtend 64).truncate n = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add]
  have ha : a.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) hn)
  have hb : b.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) hn)
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have hdvd : 2 ^ n ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hn
  exact Nat.mod_mod_of_dvd _ hdvd

private theorem bv_trunc_zeroExtend_and_not {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    (a.zeroExtend 64 &&& ~~~b.zeroExtend 64).truncate n = a &&& ~~~b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi, Nat.lt_of_lt_of_le hi hn]

private theorem bv_trunc_zeroExtend_xor {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    (a.zeroExtend 64 ^^^ b.zeroExtend 64).truncate n = a ^^^ b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi, Nat.lt_of_lt_of_le hi hn]

private theorem bv_trunc_zeroExtend_or {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    (a.zeroExtend 64 ||| b.zeroExtend 64).truncate n = a ||| b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi, Nat.lt_of_lt_of_le hi hn]

private theorem bv_trunc_zeroExtend_self {n : Nat} (hn : n ≤ 64) (a : BitVec n) :
    (a.zeroExtend 64).truncate n = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi, Nat.lt_of_lt_of_le hi hn]

private theorem bv_umin_comm {n : Nat} (a b : BitVec n) :
    (if b.ult a then b else a) = (if a.ult b then a else b) := by
  by_cases h1 : b.ult a
  · have h2 : a.ult b = false := by
      simp only [BitVec.ult, decide_eq_true_eq, decide_eq_false_iff_not] at h1 ⊢; omega
    simp [h1, h2]
  · by_cases h2 : a.ult b
    · simp [h1, h2]
    · have heq : a = b := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.ult, decide_eq_true_eq] at h1 h2; omega
      simp [heq]

private theorem bv_smin_comm {n : Nat} (a b : BitVec n) :
    (if b.slt a then b else a) = (if a.slt b then a else b) := by
  by_cases h1 : b.slt a
  · have h2 : a.slt b = false := by
      simp only [BitVec.slt_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not] at h1 ⊢; omega
    simp [h1, h2]
  · by_cases h2 : a.slt b
    · simp [h1, h2]
    · have heq : a = b := by
        apply BitVec.eq_of_toInt_eq
        simp only [BitVec.slt_eq_decide, decide_eq_true_eq] at h1 h2; omega
      simp [heq]

private theorem evalRmwBv_eq_trunc_evalAtomicOp_sub64 {n : Nat} (hn0 : 0 < n) (hn64 : n < 64)
    (op : AtomicOp) (sz : MemWidth) (hbits : sz.bytes * 8 = n) (a : BitVec n) (rsv : BitVec 64) :
    evalRmwBv (atomicOpToRmwOp op) a
      (if op == .CLR then ~~~(rsv.truncate n) else rsv.truncate n) =
      (evalAtomicOp op sz (a.zeroExtend 64) rsv).truncate n := by
  have hge : ¬(n ≥ 64) := by omega
  have hle64 : n ≤ 64 := by omega
  unfold evalAtomicOp
  dsimp only
  simp only [hbits, hge, ↓reduceIte, bv_and_mask_zeroExtend hn64,
    bv_and_mask_eq_trunc_zeroExtend hn64, bv_trunc_zeroExtend_self hle64]
  cases op with
  | ADD =>
      change a + rsv.truncate n = (a.zeroExtend 64 + (rsv.truncate n).zeroExtend 64).truncate n
      exact (bv_trunc_zeroExtend_add hle64 a (rsv.truncate n)).symm
  | CLR =>
      change a &&& ~~~(rsv.truncate n) = (a.zeroExtend 64 &&& ~~~(rsv.truncate n).zeroExtend 64).truncate n
      exact (bv_trunc_zeroExtend_and_not hle64 a (rsv.truncate n)).symm
  | EOR =>
      change a ^^^ rsv.truncate n = (a.zeroExtend 64 ^^^ (rsv.truncate n).zeroExtend 64).truncate n
      exact (bv_trunc_zeroExtend_xor hle64 a (rsv.truncate n)).symm
  | SET =>
      change a ||| rsv.truncate n = (a.zeroExtend 64 ||| (rsv.truncate n).zeroExtend 64).truncate n
      exact (bv_trunc_zeroExtend_or hle64 a (rsv.truncate n)).symm
  | SWP =>
      change rsv.truncate n = ((rsv.truncate n).zeroExtend 64).truncate n
      exact (bv_trunc_zeroExtend_self hle64 (rsv.truncate n)).symm
  | UMAX =>
      change (if a.ult (rsv.truncate n) then rsv.truncate n else a) =
        (if BitVec.ult (a.zeroExtend 64) ((rsv.truncate n).zeroExtend 64) then
          (rsv.truncate n).zeroExtend 64 else a.zeroExtend 64).truncate n
      rw [bv_ult_zeroExtend_64 hle64]
      split <;> exact (bv_trunc_zeroExtend_self hle64 _).symm
  | UMIN =>
      change (if a.ult (rsv.truncate n) then a else rsv.truncate n) =
        (if BitVec.ult ((rsv.truncate n).zeroExtend 64) (a.zeroExtend 64) then
          (rsv.truncate n).zeroExtend 64 else a.zeroExtend 64).truncate n
      rw [bv_ult_zeroExtend_64 hle64, ← bv_umin_comm]
      split <;> exact (bv_trunc_zeroExtend_self hle64 _).symm
  | SMAX =>
      change (if a.slt (rsv.truncate n) then rsv.truncate n else a) =
        (if BitVec.ult (a.zeroExtend 64 ^^^ (1#64 <<< (n - 1)))
              ((rsv.truncate n).zeroExtend 64 ^^^ (1#64 <<< (n - 1))) then
          (rsv.truncate n).zeroExtend 64 else a.zeroExtend 64).truncate n
      rw [bv_xor_signBit_ult_eq_slt hn0 hle64]
      split <;> exact (bv_trunc_zeroExtend_self hle64 _).symm
  | SMIN =>
      change (if a.slt (rsv.truncate n) then a else rsv.truncate n) =
        (if BitVec.ult ((rsv.truncate n).zeroExtend 64 ^^^ (1#64 <<< (n - 1)))
              (a.zeroExtend 64 ^^^ (1#64 <<< (n - 1))) then
          (rsv.truncate n).zeroExtend 64 else a.zeroExtend 64).truncate n
      rw [bv_xor_signBit_ult_eq_slt hn0 hle64, ← bv_smin_comm]
      split <;> exact (bv_trunc_zeroExtend_self hle64 _).symm

private theorem evalRmwBv_eq_evalAtomicOp_x64 (op : AtomicOp) (a rsv : BitVec 64) :
    evalRmwBv (atomicOpToRmwOp op) a (if op == .CLR then ~~~rsv else rsv) =
      evalAtomicOp op .X64 a rsv := by
  have hSlt : ∀ x y : BitVec 64,
      BitVec.ult (x ^^^ (1#64 <<< 63)) (y ^^^ (1#64 <<< 63)) = x.slt y := fun x y => by
    have h := bv_xor_signBit_ult_eq_slt (n := 64) (by omega) (by omega) x y
    simpa [BitVec.zeroExtend] using h
  unfold evalAtomicOp
  dsimp only
  simp only [MemWidth.bytes, ge_iff_le, Nat.le_refl, ↓reduceIte, BitVec.and_allOnes]
  cases op with
  | ADD => rfl
  | CLR => rfl
  | EOR => rfl
  | SET => rfl
  | SWP => rfl
  | UMAX => rfl
  | UMIN =>
      change (if a.ult rsv then a else rsv) = (if rsv.ult a then rsv else a)
      exact (bv_umin_comm a rsv).symm
  | SMAX =>
      change (if a.slt rsv then rsv else a) =
        (if BitVec.ult (a ^^^ (1#64 <<< 63)) (rsv ^^^ (1#64 <<< 63)) then rsv else a)
      rw [hSlt]
  | SMIN =>
      change (if a.slt rsv then a else rsv) =
        (if BitVec.ult (rsv ^^^ (1#64 <<< 63)) (a ^^^ (1#64 <<< 63)) then rsv else a)
      rw [hSlt]
      exact (bv_smin_comm a rsv).symm

private def rmwOperandVal (op : AtomicOp) (sz : MemWidth) (rsv : BitVec 64) : Val :=
  match sz with
  | .X64 => .int .w64 (if op == .CLR then ~~~rsv else rsv)
  | .W32 => .int .w32 (if op == .CLR then ~~~(rsv.truncate 32) else rsv.truncate 32)
  | .H16 => .int .w16 (if op == .CLR then ~~~(rsv.truncate 16) else rsv.truncate 16)
  | .B8 => .int .w8 (if op == .CLR then ~~~(rsv.truncate 8) else rsv.truncate 8)

private theorem encodeLE_evalRmwVal_eq_evalAtomicOp (op : AtomicOp) (sz : MemWidth)
    (bs : List (BitVec 8)) (rsv : BitVec 64) :
    Val.encodeLE (arm64MemWidthToMemW sz)
        (evalRmwVal (atomicOpToRmwOp op) (arm64MemWidthToMemW sz)
          (Val.decodeLE (arm64MemWidthToMemW sz) bs) (rmwOperandVal op sz rsv)) =
      AtomSep.encodeMemSizedPure sz
        (evalAtomicOp op sz (AtomSep.decodeMemSizedPure sz false bs 0) rsv) := by
  rw [← encodeLE_truncValForMemWidth]
  cases sz with
  | X64 =>
      simp only [arm64MemWidthToMemW, Val.decodeLE, rmwOperandVal, evalRmwVal, Val.as64,
        AtomSep.decodeMemSizedPure, truncValForMemWidth]
      rw [evalRmwBv_eq_evalAtomicOp_x64]
  | W32 =>
      simp only [arm64MemWidthToMemW, Val.decodeLE, rmwOperandVal, evalRmwVal, Val.asInt,
        ↓reduceDIte, AtomSep.decodeMemSizedPure, Bool.false_eq_true, ↓reduceIte,
        truncValForMemWidth]
      rw [evalRmwBv_eq_trunc_evalAtomicOp_sub64 (n := 32) (by omega) (by omega) op .W32 rfl]
  | H16 =>
      simp only [arm64MemWidthToMemW, Val.decodeLE, rmwOperandVal, evalRmwVal, Val.asInt,
        ↓reduceDIte, AtomSep.decodeMemSizedPure, Bool.false_eq_true, ↓reduceIte,
        truncValForMemWidth]
      rw [evalRmwBv_eq_trunc_evalAtomicOp_sub64 (n := 16) (by omega) (by omega) op .H16 rfl]
  | B8 =>
      simp only [arm64MemWidthToMemW, Val.decodeLE, rmwOperandVal, evalRmwVal, Val.asInt,
        ↓reduceDIte, AtomSep.decodeMemSizedPure, Bool.false_eq_true, ↓reduceIte,
        truncValForMemWidth]
      rw [evalRmwBv_eq_trunc_evalAtomicOp_sub64 (n := 8) (by omega) (by omega) op .B8 rfl]

private theorem checkStlrInsn_sound
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (sz : MemWidth) (rn rt : Reg)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkStlrInsn sz rn rt st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.ldarStlr sz false rn rt) st st' ops := by
  dsimp only [checkStlrInsn] at hChk
  rcases hB : lookupRegOps st.locMap rn with _ | ⟨bOps, kb, bVar⟩
  · rw [hB] at hChk; cases hChk
  · rw [hB] at hChk; dsimp only at hChk
    let spInfo := baseSpOps rn bVar
    let alOps := natAlignAssertOps spInfo.2.2 sz
    let ka := natAlignAssertPushed sz
    let bVar2 := spInfo.2.2 + ka
    rcases hV : lookupRegOps (LocMap.shift st.locMap (kb + spInfo.2.1 + ka)) rt with _ | ⟨vOps, kv, vVar⟩
    · rw [hV] at hChk; cases hChk
    · rw [hV] at hChk; dsimp only at hChk
      let ti := strTruncInfo sz bVar2 vVar kv
      let expected :=
        bOps ++ spInfo.1 ++ alOps ++ vOps ++ ti.1 ++
          [.storeAtm (arm64MemWidthToMemW sz) .release ti.2.2.2 ti.2.2.1]
      cases hEq : arm64OpsEq ops expected
      · rw [hEq] at hChk; simp at hChk
      · rw [hEq] at hChk; simp only [↓reduceIte, Option.some.injEq] at hChk; subst hChk
        have hOps : ops = expected := by simpa using hEq
        let totalShift := kb + spInfo.2.1 + ka + kv + ti.2.1
        refine arm64_insnSimOk_intro_opt useTpidr lm ctx cc pc (pc + 4#64) (.ldarStlr sz false rn rt) st _ ops
          fun envCtx cfg onExit fs env tr s k hMatch hSp hTls => ?_
        let ea0 := (AtomSep.MachineRegs.ofState s).readReg64 rn
        let rtVal := (AtomSep.MachineRegs.ofState s).readReg64 rt
        let newBs := AtomSep.encodeMemSizedPure sz rtVal
        let mc : AtomSep.SepProp := match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits sz.bytes
        have hPrep :
            wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k ⊢
              ∃ₛ pPre : List Val,
                ⌜pPre.length = totalShift ∧
                  AtomSep.checkRegSPAlignedPure (AtomSep.MachineRegs.ofState s) rn = true ∧
                  sz.isAligned ea0 = true⌝ ∗ mc ∗
                |==> (wpWritable arm64V4Arch.logic ea0 sz.bytes ∗
                  (AtomSep.ptsTo ea0 .full newBs -∗ k (pPre ++ env))) := by
          rw [hOps]
          dsimp only [expected]
          rw [arm64_wpOps_append, arm64_wpOps_append, arm64_wpOps_append, arm64_wpOps_append,
              arm64_wpOps_append]
          refine AtomSep.Entails.trans (wpOps_lookupRegOps lm envCtx cfg fs.ab onExit st.locMap rn bOps kb bVar env s hMatch hB _) ?_
          refine AtomSep.sepExists_elim fun p1 => AtomSep.pure_sepConj_elim_left fun ⟨hL1, hV1⟩ => ?_
          refine AtomSep.Entails.trans (wpOps_baseSpOps lm envCtx cfg fs.ab onExit rn bVar (p1 ++ env) s hV1 _) ?_
          refine AtomSep.sepExists_elim fun p2 => AtomSep.pure_sepConj_elim_left fun ⟨hL2, hV2, hSpAl⟩ => ?_
          refine AtomSep.Entails.trans (wpOps_natAlignAssertOps lm envCtx cfg fs.ab onExit spInfo.2.2 sz
            (p2 ++ (p1 ++ env)) ea0 hV2 _) ?_
          refine AtomSep.sepExists_elim fun p3 => AtomSep.pure_sepConj_elim_left fun ⟨hL3, hAl⟩ => ?_
          have hL3' : p3.length = ka := by cases sz <;> exact hL3
          have hMatch3 : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
              (LocMap.shift st.locMap (kb + spInfo.2.1 + ka)) (p3 ++ (p2 ++ (p1 ++ env))) s := by
            letI : DecidableEq Arm64Loc := arm64LocDecEq
            have hA : p3 ++ (p2 ++ (p1 ++ env)) = (p3 ++ p2 ++ p1) ++ env := by simp [List.append_assoc]
            have hL : (p3 ++ p2 ++ p1).length = kb + spInfo.2.1 + ka := by
              simp only [List.length_append, hL1, hL2, hL3', spInfo]; omega
            rw [hA, ← hL]; exact LocMap.envMatches_shift hMatch
          refine AtomSep.Entails.trans (wpOps_lookupRegOps lm envCtx cfg fs.ab onExit _ rt vOps kv vVar
            (p3 ++ (p2 ++ (p1 ++ env))) s hMatch3 hV _) ?_
          refine AtomSep.sepExists_elim fun p4 => AtomSep.pure_sepConj_elim_left fun ⟨hL4, hV4⟩ => ?_
          have hEa4 : envGet (p4 ++ (p3 ++ (p2 ++ (p1 ++ env)))) (bVar2 + kv) = .int .w64 ea0 := by
            dsimp only [bVar2]; rw [← hL4, envGet_append_shift, ← hL3', envGet_append_shift]; exact hV2
          refine AtomSep.Entails.trans
            (wpOps_strTruncInfo lm envCtx cfg fs.ab onExit sz bVar2 vVar kv _ ea0 rtVal hEa4 hV4 _) ?_
          refine AtomSep.sepExists_elim fun p5 => AtomSep.pure_sepConj_elim_left fun ⟨hL5, hVt5, hEa5⟩ => ?_
          dsimp only [wpOps, wpOp]
          rw [hEa5, hVt5]
          simp only [Val.as64, arm64MemWidthToMemW_bytes, encodeLE_truncValForMemWidth]
          have hAssoc : p5 ++ (p4 ++ (p3 ++ (p2 ++ (p1 ++ env)))) =
              (p5 ++ p4 ++ p3 ++ p2 ++ p1) ++ env := by simp [List.append_assoc]
          rw [hAssoc]
          refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ (p5 ++ p4 ++ p3 ++ p2 ++ p1))
          refine AtomSep.pure_sepConj_intro_left
            ⟨by simp only [List.length_append, hL1, hL2, hL3', hL4, hL5, totalShift, spInfo, ti]; omega,
              hSpAl, hAl⟩ ?_
          have hCr := arm64EmitLeak_memWrite_to_credits lm ea0 (arm64MemWidthToMemW sz)
          rw [arm64MemWidthToMemW_bytes] at hCr
          exact AtomSep.sepConj_mono hCr (AtomSep.Entails.refl _)
        refine AtomSep.Entails.trans
          (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
            (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hPrep))))))) ?_
        simp only [AtomSep.sepExists_sepConj_right]
        refine AtomSep.sepExists_elim fun pPre => ?_
        refine AtomSep.Entails.trans (entails_of_eq (Q :=
          ⌜pPre.length = totalShift ∧
            AtomSep.checkRegSPAlignedPure (AtomSep.MachineRegs.ofState s) rn = true ∧
            sz.isAligned ea0 = true⌝ ∗
          ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.ldarStlr sz false rn rt) ∗
            mc ∗ arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
            PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
            retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s) ∗
          |==> (wpWritable arm64V4Arch.logic ea0 sz.bytes ∗
            (AtomSep.ptsTo ea0 .full newBs -∗ k (pPre ++ env))))) (by sep_perm)) ?_
        refine AtomSep.pure_sepConj_elim_left fun ⟨hLenPre, hSpAl, hAl⟩ => ?_
        refine AtomSep.Entails.trans (AtomSep.bupd_frame_l _ _) ?_
        refine AtomSep.Entails.trans (AtomSep.bupd_mono ?_) (arm64L0MachineOpt useTpidr).wpAtEff_bupd
        have hLenNew : newBs.length = sz.bytes := by
          cases sz <;> simp [newBs, AtomSep.encodeMemSizedPure, AsmCore.leBytes16,
            AsmCore.leBytes32, AsmCore.leBytes64, MemWidth.bytes]
        have hStep := arm64_step_stlr_wp useTpidr lm (onExit := onExit) (pc := pc) (ea := ea0) (sz := sz)
          (rn := rn) (rt := rt) (s := s) (newBs := newBs) (tr := tr)
          hSpAl rfl hAl hLenNew (fun m => AtomSep.mem_writeSized_eq_writeBytes m ea0 sz _)
        refine AtomSep.Entails.trans (entails_of_eq (Q :=
          (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.ldarStlr sz false rn rt) ∗
            mc ∗ arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗ wpWritable arm64V4Arch.logic ea0 sz.bytes) ∗
          (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
            retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
            (AtomSep.ptsTo ea0 .full newBs -∗ k (pPre ++ env)))) (by sep_perm)) ?_
        refine AtomSep.Entails.trans ((arm64L0MachineOpt useTpidr).wpAtEffAt_frame _ hStep) ?_
        refine (arm64L0MachineOpt useTpidr).wpAtEffAt_conseq (AtomSep.Entails.refl _) (AtomSep.Entails.refl _) ?_
        change (_ ∗ _) ⊢ _
        refine AtomSep.Entails.trans (entails_of_eq (Q :=
          arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memWrite ea0 sz.bytes]) ∗
          PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
          retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
          ((AtomSep.ptsTo ea0 .full newBs -∗ k (pPre ++ env)) ∗ AtomSep.ptsTo ea0 .full newBs)) (by sep_perm)) ?_
        refine AtomSep.Entails.trans
          (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
            (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _) (AtomSep.sepImp_elim (AtomSep.Entails.refl _)))))) ?_
        have hMatchShift : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
            (LocMap.shift st.locMap totalShift) (pPre ++ env) s := by
          letI : DecidableEq Arm64Loc := arm64LocDecEq
          rw [← hLenPre]; exact LocMap.envMatches_shift hMatch
        exact arm64_step_post_intro_opt useTpidr lm cfg cc fs { st with locMap := LocMap.shift st.locMap totalShift }
          s (pPre ++ env) (tr ++ [.pc pc, .memWrite ea0 sz.bytes]) k hMatchShift hSp hTls

private def stxrMemCredits (lm : LeakModel) (sz : MemWidth) : AtomSep.SepProp :=
  match lm with
  | .erased => AtomSep.emp
  | .traced => AtomSep.memCredits sz.bytes

private theorem sepImp_elim3 {A B C D : AtomSep.SepProp} :
    ((A -∗ B -∗ C -∗ D) ∗ A ∗ B ∗ C) ⊢ D := by
  refine AtomSep.Entails.trans (entails_of_eq (Q := (((A -∗ B -∗ C -∗ D) ∗ A) ∗ B) ∗ C) (by sep_perm)) ?_
  exact AtomSep.Entails.trans
    (AtomSep.sepConj_mono (AtomSep.Entails.trans
      (AtomSep.sepConj_mono (AtomSep.sepImp_elim (AtomSep.Entails.refl _)) (AtomSep.Entails.refl _))
      (AtomSep.sepImp_elim (AtomSep.Entails.refl _))) (AtomSep.Entails.refl _))
    (AtomSep.sepImp_elim (AtomSep.Entails.refl _))

private theorem wpOps_stxr_body_eq
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (fuel : Nat) (ea0 : BitVec 64) (n : Nat) (newBs : List (BitVec 8))
    (envPre : List Val) (k : List Val → AtomSep.SepProp) :
    (AtomSep.IPM.IpmLogic.sepOr
      (AtomSep.IPM.IpmLogic.sepConj (AtomSep.IPM.IpmLogic.ptsToUninit ea0 n)
        (AtomSep.IPM.IpmLogic.sepForallT fun succeeded : Bool =>
          if succeeded = true then
            AtomSep.IPM.IpmLogic.sepImp (AtomSep.IPM.IpmLogic.ptsTo ea0 .full newBs)
              (wpOps arm64V4Arch lm envCtx cfg ab onExit
                [.pure (.const .w64 0#64) [], .pure (.const .w64 1#64) [], .pure (.select (.int .w64)) [2, 1, 0]]
                (.bool true :: envPre) k)
          else
            AtomSep.IPM.IpmLogic.sepImp (AtomSep.IPM.IpmLogic.pure (0 < fuel))
              (AtomSep.IPM.IpmLogic.sepImp (AtomSep.exclFuel (fuel - 1))
                (AtomSep.IPM.IpmLogic.sepImp (AtomSep.IPM.IpmLogic.ptsToUninit ea0 n)
                  (wpOps arm64V4Arch lm envCtx cfg ab onExit
                    [.pure (.const .w64 0#64) [], .pure (.const .w64 1#64) [], .pure (.select (.int .w64)) [2, 1, 0]]
                    (.bool false :: envPre) k)))))
      (AtomSep.sepExists fun oldBs : List (BitVec 8) =>
        AtomSep.IPM.IpmLogic.sepConj (AtomSep.IPM.IpmLogic.pure (oldBs.length = n))
          (AtomSep.IPM.IpmLogic.sepConj (AtomSep.IPM.IpmLogic.ptsTo ea0 .full oldBs)
            (AtomSep.IPM.IpmLogic.sepForallT fun succeeded : Bool =>
              if succeeded = true then
                AtomSep.IPM.IpmLogic.sepImp (AtomSep.IPM.IpmLogic.ptsTo ea0 .full newBs)
                  (wpOps arm64V4Arch lm envCtx cfg ab onExit
                    [.pure (.const .w64 0#64) [], .pure (.const .w64 1#64) [], .pure (.select (.int .w64)) [2, 1, 0]]
                    (.bool true :: envPre) k)
              else
                AtomSep.IPM.IpmLogic.sepImp (AtomSep.IPM.IpmLogic.pure (0 < fuel))
                  (AtomSep.IPM.IpmLogic.sepImp (AtomSep.exclFuel (fuel - 1))
                    (AtomSep.IPM.IpmLogic.sepImp (AtomSep.IPM.IpmLogic.ptsTo ea0 .full oldBs)
                      (wpOps arm64V4Arch lm envCtx cfg ab onExit
                        [.pure (.const .w64 0#64) [], .pure (.const .w64 1#64) [], .pure (.select (.int .w64)) [2, 1, 0]]
                        (.bool false :: envPre) k))))))) =
    ((AtomSep.ptsToUninit ea0 n ∗
        ∀ₛ succeeded : Bool,
          if succeeded then
            AtomSep.ptsTo ea0 .full newBs -∗
              k (.int .w64 0#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool true :: envPre)
          else
            ⌜0 < fuel⌝ -∗ AtomSep.exclFuel (fuel - 1) -∗ AtomSep.ptsToUninit ea0 n -∗
              k (.int .w64 1#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool false :: envPre)) ∨ₛ
      (∃ₛ oldBs : List (BitVec 8),
        ⌜oldBs.length = n⌝ ∗ AtomSep.ptsTo ea0 .full oldBs ∗
        ∀ₛ succeeded : Bool,
          if succeeded then
            AtomSep.ptsTo ea0 .full newBs -∗
              k (.int .w64 0#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool true :: envPre)
          else
            ⌜0 < fuel⌝ -∗ AtomSep.exclFuel (fuel - 1) -∗ AtomSep.ptsTo ea0 .full oldBs -∗
              k (.int .w64 1#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool false :: envPre))) := rfl

private theorem wpOps_stxr_prefix
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (st : Arm64StepState) (sz : MemWidth) (rn rt : Reg) (rel : Bool)
    (bOps vOps : List Op) (kb kv : Nat) (bVar vVar : VarId)
    (env : List Val) (s : _root_.Arm64.State)
    (hMatch : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s)
    (hB : lookupRegOps st.locMap rn = some (bOps, kb, bVar))
    (hV : lookupRegOps (LocMap.shift st.locMap (kb + (baseSpOps rn bVar).2.1 + natAlignAssertPushed sz)) rt =
      some (vOps, kv, vVar))
    (k : List Val → AtomSep.SepProp) :
    let spInfo := baseSpOps rn bVar
    let alOps := natAlignAssertOps spInfo.2.2 sz
    let ka := natAlignAssertPushed sz
    let ti := strTruncInfo sz (spInfo.2.2 + ka) vVar kv
    let ord : AtomOrd := if rel then .release else .relaxed
    let ea0 := (AtomSep.MachineRegs.ofState s).readReg64 rn
    let rtVal := (AtomSep.MachineRegs.ofState s).readReg64 rt
    let newBs := AtomSep.encodeMemSizedPure sz rtVal
    let statusTail : List Op :=
      [.pure (.const .w64 0#64) [], .pure (.const .w64 1#64) [], .pure (.select (.int .w64)) [2, 1, 0]]
    wpOps arm64V4Arch lm envCtx cfg ab onExit
      (bOps ++ spInfo.1 ++ alOps ++ vOps ++ ti.1 ++
        (.storeExcl (arm64MemWidthToMemW sz) ord ti.2.2.2 ti.2.2.1 :: statusTail)) env k ⊢
      ∃ₛ pPre : List Val,
        ⌜pPre.length = kb + spInfo.2.1 + ka + kv + ti.2.1 ∧
          AtomSep.checkRegSPAlignedPure (AtomSep.MachineRegs.ofState s) rn = true ∧
          sz.isAligned ea0 = true⌝ ∗
        ∃ₛ fuel : Nat,
          AtomSep.exclFuel fuel ∗ stxrMemCredits lm sz ∗
          ((AtomSep.ptsToUninit ea0 sz.bytes ∗
              ∀ₛ succeeded : Bool,
                if succeeded then
                  AtomSep.ptsTo ea0 .full newBs -∗
                    k (.int .w64 0#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool true :: (pPre ++ env))
                else
                  ⌜0 < fuel⌝ -∗ AtomSep.exclFuel (fuel - 1) -∗ AtomSep.ptsToUninit ea0 sz.bytes -∗
                    k (.int .w64 1#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool false :: (pPre ++ env))) ∨ₛ
            (∃ₛ oldBs : List (BitVec 8),
              ⌜oldBs.length = sz.bytes⌝ ∗ AtomSep.ptsTo ea0 .full oldBs ∗
              ∀ₛ succeeded : Bool,
                if succeeded then
                  AtomSep.ptsTo ea0 .full newBs -∗
                    k (.int .w64 0#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool true :: (pPre ++ env))
                else
                  ⌜0 < fuel⌝ -∗ AtomSep.exclFuel (fuel - 1) -∗ AtomSep.ptsTo ea0 .full oldBs -∗
                    k (.int .w64 1#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool false :: (pPre ++ env)))) := by
  let spInfo := baseSpOps rn bVar
  let ka := natAlignAssertPushed sz
  let ti := strTruncInfo sz (spInfo.2.2 + ka) vVar kv
  let ea0 := (AtomSep.MachineRegs.ofState s).readReg64 rn
  let rtVal := (AtomSep.MachineRegs.ofState s).readReg64 rt
  let newBs := AtomSep.encodeMemSizedPure sz rtVal
  dsimp only
  rw [arm64_wpOps_append, arm64_wpOps_append, arm64_wpOps_append, arm64_wpOps_append, arm64_wpOps_append]
  refine AtomSep.Entails.trans (wpOps_lookupRegOps lm envCtx cfg ab onExit st.locMap rn bOps kb bVar env s hMatch hB _) ?_
  refine AtomSep.sepExists_elim fun p1 => AtomSep.pure_sepConj_elim_left fun ⟨hL1, hV1⟩ => ?_
  refine AtomSep.Entails.trans (wpOps_baseSpOps lm envCtx cfg ab onExit rn bVar (p1 ++ env) s hV1 _) ?_
  refine AtomSep.sepExists_elim fun p2 => AtomSep.pure_sepConj_elim_left fun ⟨hL2, hV2, hSpAl⟩ => ?_
  refine AtomSep.Entails.trans (wpOps_natAlignAssertOps lm envCtx cfg ab onExit spInfo.2.2 sz
    (p2 ++ (p1 ++ env)) ea0 hV2 _) ?_
  refine AtomSep.sepExists_elim fun p3 => AtomSep.pure_sepConj_elim_left fun ⟨hL3, hAl⟩ => ?_
  have hL3' : p3.length = ka := by cases sz <;> exact hL3
  have hMatch3 : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (LocMap.shift st.locMap (kb + spInfo.2.1 + ka)) (p3 ++ (p2 ++ (p1 ++ env))) s := by
    letI : DecidableEq Arm64Loc := arm64LocDecEq
    have hAssoc : p3 ++ (p2 ++ (p1 ++ env)) = (p3 ++ p2 ++ p1) ++ env := by simp [List.append_assoc]
    have hLen3 : (p3 ++ p2 ++ p1).length = kb + spInfo.2.1 + ka := by
      simp only [List.length_append, hL1, hL2, hL3', spInfo]; omega
    rw [hAssoc, ← hLen3]
    exact LocMap.envMatches_shift hMatch
  refine AtomSep.Entails.trans (wpOps_lookupRegOps lm envCtx cfg ab onExit _ rt vOps kv vVar
    (p3 ++ (p2 ++ (p1 ++ env))) s hMatch3 hV _) ?_
  refine AtomSep.sepExists_elim fun p4 => AtomSep.pure_sepConj_elim_left fun ⟨hL4, hV4⟩ => ?_
  have hEa4 : envGet (p4 ++ (p3 ++ (p2 ++ (p1 ++ env)))) (spInfo.2.2 + ka + kv) = .int .w64 ea0 := by
    rw [← hL4, envGet_append_shift, ← hL3', envGet_append_shift]; exact hV2
  refine AtomSep.Entails.trans
    (wpOps_strTruncInfo lm envCtx cfg ab onExit sz (spInfo.2.2 + ka) vVar kv _ ea0 rtVal hEa4 hV4 _) ?_
  refine AtomSep.sepExists_elim fun p5 => AtomSep.pure_sepConj_elim_left fun ⟨hL5, hVt5, hEa5⟩ => ?_
  dsimp only [wpOps, wpOp]
  rw [hEa5, hVt5]
  simp only [Val.as64, arm64MemWidthToMemW_bytes, encodeLE_truncValForMemWidth, arm64V4Arch_exclFuel]
  refine AtomSep.sepExists_elim fun fuel => ?_
  have hAssoc5 : p5 ++ (p4 ++ (p3 ++ (p2 ++ (p1 ++ env)))) = (p5 ++ p4 ++ p3 ++ p2 ++ p1) ++ env := by
    simp [List.append_assoc]
  rw [hAssoc5]
  have hBodyEq := wpOps_stxr_body_eq lm envCtx cfg ab onExit fuel ea0 sz.bytes newBs
    ((p5 ++ p4 ++ p3 ++ p2 ++ p1) ++ env) k
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ (p5 ++ p4 ++ p3 ++ p2 ++ p1))
  refine AtomSep.pure_sepConj_intro_left
    ⟨by simp only [List.length_append, hL1, hL2, hL3', hL4, hL5, spInfo, ka]; omega, hSpAl, hAl⟩ ?_
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ fuel)
  have hCr := arm64EmitLeak_memWrite_to_credits lm ea0 (arm64MemWidthToMemW sz)
  rw [arm64MemWidthToMemW_bytes] at hCr
  exact AtomSep.sepConj_mono (AtomSep.Entails.refl _)
    (AtomSep.sepConj_mono hCr (entails_of_eq hBodyEq))

private theorem stxr_post_finish_opt
    (useTpidr : Bool) (lm : LeakModel) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (fs : FrameState Arm64Loc) (st : Arm64StepState) (rs : Reg) (lm1 : LocMap Arm64Loc)
    (pPre env : List Val) (s : _root_.Arm64.State)
    (tr' : List (AsmCore.Effect RegWidth)) (ok : Bool)
    (k : List Val → AtomSep.SepProp) (totalShift : Nat)
    (hLenPre : pPre.length + 4 = totalShift)
    (hMatch : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s)
    (hSp : s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp)
    (hTls : s.tpidrEl0 = cfg.tlsBase)
    (hGpr : checkGprWriteUpdate cc st rs (LocMap.shift st.locMap totalShift) 0 = some lm1) :
    let statusVal : BitVec 64 := if ok then 0#64 else 1#64
    let s' := arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs statusVal) s
    let env' := .int .w64 statusVal :: .int .w64 1#64 :: .int .w64 0#64 :: .bool ok :: (pPre ++ env)
    (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
      k env') ⊢
    (∃ₛ s'' : _root_.Arm64.State, ∃ₛ env'' : List Val,
      ∃ₛ tr'' : List (AsmCore.Effect RegWidth),
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
        lm1 st.savedMap st.retState env'' tr'' s'' ∗ k env'') := by
  let statusVal : BitVec 64 := if ok then 0#64 else 1#64
  let s' := arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs statusVal) s
  let env' : List Val := .int .w64 statusVal :: .int .w64 1#64 :: .int .w64 0#64 :: .bool ok :: (pPre ++ env)
  have hMatchShift : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (LocMap.shift st.locMap totalShift) env' s := by
    letI : DecidableEq Arm64Loc := arm64LocDecEq
    have hSplit : env' = ([Val.int .w64 statusVal, Val.int .w64 1#64, Val.int .w64 0#64, Val.bool ok] ++ pPre) ++ env := by
      simp [env']
    have hLenS : ([Val.int .w64 statusVal, Val.int .w64 1#64, Val.int .w64 0#64, Val.bool ok] ++ pPre).length = totalShift := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [hSplit, ← hLenS]
    exact LocMap.envMatches_shift hMatch
  have hStatus32 : (statusVal.truncate 32).zeroExtend 64 = statusVal := by
    cases ok <;> decide
  have hGprRes := checkGprWriteUpdate_sound useTpidr cc { fs with spOffset := st.spOffset } st .W32 rs
    (LocMap.shift st.locMap totalShift) lm1 0 env' s statusVal hGpr hMatchShift
    (by simp only [env', envGet_zero, hStatus32])
  dsimp only at hGprRes
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
        (AtomSep.sepConj_mono (entails_of_eq hGprRes.2.2.2.1.symm)
          (AtomSep.sepConj_mono (entails_of_eq hGprRes.2.2.2.2.symm) (AtomSep.Entails.refl _))))) ?_
  exact arm64_step_post_intro_opt useTpidr lm cfg cc fs { st with locMap := lm1 } s' env' tr' k
    hGprRes.1 (by rw [hGprRes.2.1, hSp]) (by rw [hGprRes.2.2.1, hTls])

private theorem stxr_post_finish
    (lm : LeakModel) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (fs : FrameState Arm64Loc) (st : Arm64StepState) (rs : Reg) (lm1 : LocMap Arm64Loc)
    (pPre env : List Val) (s : _root_.Arm64.State)
    (tr' : List (AsmCore.Effect RegWidth)) (ok : Bool)
    (k : List Val → AtomSep.SepProp) (totalShift : Nat)
    (hLenPre : pPre.length + 4 = totalShift)
    (hMatch : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s)
    (hSp : s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp)
    (hTls : s.tpidrEl0 = cfg.tlsBase)
    (hGpr : checkGprWriteUpdate cc st rs (LocMap.shift st.locMap totalShift) 0 = some lm1) :
    let statusVal : BitVec 64 := if ok then 0#64 else 1#64
    let s' := arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs statusVal) s
    let env' := .int .w64 statusVal :: .int .w64 1#64 :: .int .w64 0#64 :: .bool ok :: (pPre ++ env)
    (arm64StateOwn s' ∗ arm64L0Machine.leakRes lm tr' ∗
      PreservedMap.interp arm64L0Machine { fs with spOffset := st.spOffset } st.savedMap s ∗
      retAddrRes arm64L0Machine cc { fs with spOffset := st.spOffset } st.retState s ∗
      k env') ⊢
    (∃ₛ s'' : _root_.Arm64.State, ∃ₛ env'' : List Val,
      ∃ₛ tr'' : List (AsmCore.Effect RegWidth),
      L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st.spOffset }
        lm1 st.savedMap st.retState env'' tr'' s'' ∗ k env'') :=
  stxr_post_finish_opt true lm cfg cc fs st rs lm1 pPre env s tr' ok k totalShift hLenPre hMatch hSp hTls hGpr

private theorem arm64_step_stxr_uninit_eff_wp
    (useTpidr : Bool) (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc ea : BitVec 64} {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    {s : _root_.Arm64.State} {newBs : List (BitVec 8)}
    {tr : List (AsmCore.Effect RegWidth)} {fuel : Nat}
    (hea : (AtomSep.MachineRegs.ofState s).readReg64 rn = ea)
    (hsp : AtomSep.checkRegSPAlignedPure (AtomSep.MachineRegs.ofState s) rn = true)
    (hal : sz.isAligned ea = true)
    (hlen_new : newBs.length = sz.bytes)
    (hwrite : ∀ m : AsmCore.Memory,
      m.writeSized sz ea ((AtomSep.MachineRegs.ofState s).readReg64 rt) = m.writeBytes ea newBs) :
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
      arm64DecodedAt pc (.stxr sz rel rs rn rt) ∗ stxrMemCredits lm sz ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
      AtomSep.ptsToUninit ea sz.bytes ∗ AtomSep.exclFuel fuel) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ ok : Bool, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        let statusVal : BitVec 64 := if ok then 0#64 else 1#64
        arm64StateOwnOpt useTpidr (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs statusVal) s) ∗
        (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
        (if ok then AtomSep.ptsTo ea .full newBs
         else ⌜0 < fuel⌝ ∗ AtomSep.exclFuel (fuel - 1) ∗ AtomSep.ptsToUninit ea sz.bytes)) := by
  dsimp only [arm64DecodedAt, arm64StateOwnOpt]
  refine AtomSep.Entails.trans (entails_of_eq (Q :=
    (∃ₛ word : BitVec 32,
      ⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some (.stxr sz rel rs rn rt) ∧
        (_root_.Arm64.Instr.stxr sz rel rs rn rt = _root_.Arm64.Instr.system false 0#16 →
          word = AtomSep.svc0InstrWord)⌝ ∗
      AtomSep.codeAt pc (AsmCore.leBytes32 word)) ∗
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ stxrMemCredits lm sz ∗
      AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗
      arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
      AtomSep.ptsToUninit ea sz.bytes ∗ AtomSep.exclFuel fuel)) (by sep_perm)) ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun word => ?_
  refine AtomSep.Entails.trans (entails_of_eq (Q :=
    ⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some (.stxr sz rel rs rn rt) ∧
      (_root_.Arm64.Instr.stxr sz rel rs rn rt = _root_.Arm64.Instr.system false 0#16 →
        word = AtomSep.svc0InstrWord)⌝ ∗
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
      stxrMemCredits lm sz ∗ AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗
      arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
      AtomSep.ptsToUninit ea sz.bytes ∗ AtomSep.exclFuel fuel)) (by sep_perm)) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨hAlPc, hDec, _⟩ => ?_
  cases lm with
  | erased =>
      simp only [arm64ModeCtx, arm64L0MachineOpt_ditCtx_erased, stxrMemCredits,
        arm64L0MachineOpt_leakRes_erased]
      have hEff : AtomSep.EffStep (fun d => AsmCore.syscallTrace d = []) (fun _ => True) id
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memCreditsUnbounded)
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memCreditsUnbounded) :=
        AtomSep.EffStep.sysc_unchanged (fun _ h => h)
      have hStep := AtomSep.Effects.wpAtEff_of_reachesEff
        (AtomSep.ReachesEff.step_stxr_uninit_eff (onExit := onExit) (pc := pc) (ea := ea)
          (word := word) (sz := sz) (rel := rel) (rs := rs) (rn := rn) (rt := rt)
          (rb := AtomSep.MachineRegs.ofState s) (newBs := newBs) (k := fuel)
          hAlPc hDec hea (by cases rn <;> first | rfl | exact hsp) hal hlen_new hwrite
          hEff hEff
          (fun d _ => by cases d <;> simp [AsmCore.syscallTrace])
          (fun d _ => by cases d <;> simp [AsmCore.syscallTrace]))
      have hFrame := AtomSep.Entails.trans
        (AtomSep.sepConj_mono hStep (AtomSep.Entails.refl (arm64TpidrOwnOpt useTpidr s.tpidrEl0)))
        (AtomSep.Effects.wpAtEff_frame (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0))
      refine AtomSep.Entails.trans (entails_of_eq (Q :=
        ((AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memCreditsUnbounded) ∗
          (AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ AtomSep.ptsToUninit ea sz.bytes ∗
            AtomSep.exclFuel fuel)) ∗
          arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
        (AtomSep.syscallTraceIgnored ∗ AtomSep.emp ∗ AtomSep.emp ∗ AtomSep.emp)) (by sep_perm)) ?_
      refine AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _) ?_
      refine AtomSep.Entails.trans hFrame (AtomSep.Effects.wpAtEff_mono fun pc' => ?_)
      refine AtomSep.Entails.trans (entails_of_eq (Q :=
        ⌜pc' = pc + 4#64⌝ ∗
        ((((AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memCreditsUnbounded) ∗
            (AtomSep.regsOwn ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs 0#64) ∗
              AtomSep.ptsTo ea .full newBs ∗ AtomSep.exclFuel fuel)) ∨ₛ
          ((AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memCreditsUnbounded) ∗
            (⌜0 < fuel⌝ ∗ AtomSep.regsOwn ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs 1#64) ∗
              AtomSep.ptsToUninit ea sz.bytes ∗ AtomSep.exclFuel (fuel - 1)))) ∗
          arm64TpidrOwnOpt useTpidr s.tpidrEl0))
        (by sep_perm)) ?_
      refine AtomSep.sepConj_mono (AtomSep.Entails.refl _) ?_
      rw [AtomSep.sepOr_sepConj_left]
      refine AtomSep.sepOr_elim ?_ ?_
      · refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ true)
        refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ tr)
        simp only [↓reduceIte, arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
        refine AtomSep.Entails.trans (entails_of_eq (Q :=
          ((AtomSep.regsOwn ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs 0#64) ∗
            arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗ AtomSep.emp ∗ AtomSep.ptsTo ea .full newBs) ∗
          (AtomSep.exclFuel fuel ∗ AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗
            AtomSep.memCreditsUnbounded)) (by sep_perm))
          (AtomSep.sepConj_elim_left _ _)
      · refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ false)
        refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ tr)
        simp only [Bool.false_eq_true, ↓reduceIte, arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
        refine AtomSep.Entails.trans (entails_of_eq (Q :=
          ((AtomSep.regsOwn ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs 1#64) ∗
            arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗ AtomSep.emp ∗
            (⌜0 < fuel⌝ ∗ AtomSep.exclFuel (fuel - 1) ∗ AtomSep.ptsToUninit ea sz.bytes)) ∗
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗
            AtomSep.memCreditsUnbounded)) (by sep_perm))
          (AtomSep.sepConj_elim_left _ _)
  | traced =>
      simp only [arm64ModeCtx, arm64L0MachineOpt_ditCtx_traced, stxrMemCredits,
        arm64L0MachineOpt_leakRes_traced, arm64LeakInv]
      refine AtomSep.Entails.trans (entails_of_eq (Q :=
        ⌜AsmCore.ctTrace? tr = some tr⌝ ∗
        ((AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗ AtomSep.ditOwn .discarded true ∗
            AtomSep.memCredits sz.bytes) ∗
          (AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ AtomSep.ptsToUninit ea sz.bytes ∗
            AtomSep.exclFuel fuel)) ∗
          arm64TpidrOwnOpt useTpidr s.tpidrEl0)) (by sep_perm)) ?_
      refine AtomSep.pure_sepConj_elim_left fun hCtTr => ?_
      let ctDOk : List (AsmCore.Effect RegWidth) := [.pc pc, .memWrite ea sz.bytes]
      let ctDFail : List (AsmCore.Effect RegWidth) := [.pc pc, .memWrite ea 0]
      have hEffOk : AtomSep.EffStep (fun d => d = ctDOk) (fun d => d = true) id
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗ AtomSep.ditOwn .discarded true ∗
            AtomSep.memCredits sz.bytes)
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ ctDOk) ∗ AtomSep.ditOwn .discarded true ∗
            AtomSep.memSpent sz.bytes) :=
        AtomSep.EffStep.ct_spend
          (fun d hd => by subst hd; rfl)
          (fun d hd => by subst hd; rfl)
          (fun d hd => by subst hd; simp [ctDOk, AsmCore.memAccessBytes])
      have hEffFail : AtomSep.EffStep (fun d => d = ctDFail) (fun d => d = true) id
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗ AtomSep.ditOwn .discarded true ∗
            AtomSep.memCredits sz.bytes)
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ ctDFail) ∗
            AtomSep.ditOwn .discarded true) :=
        AtomSep.EffStep.conseq
          (AtomSep.Entails.trans (entails_of_eq (by sep_perm))
            (AtomSep.sepConj_elim_left _ (AtomSep.memCredits sz.bytes)))
          (AtomSep.Entails.refl _) (fun _ h => h) (fun _ h => h)
          (AtomSep.EffStep.ct_zero
            (fun d hd => by subst hd; rfl)
            (fun d hd => by subst hd; rfl)
            (fun d hd => by subst hd; simp [ctDFail, AsmCore.memAccessBytes]))
      have hStep := AtomSep.Effects.wpAtEff_of_reachesEff
        (AtomSep.ReachesEff.step_stxr_uninit_eff (onExit := onExit) (pc := pc) (ea := ea)
          (word := word) (sz := sz) (rel := rel) (rs := rs) (rn := rn) (rt := rt)
          (rb := AtomSep.MachineRegs.ofState s) (newBs := newBs) (k := fuel)
          hAlPc hDec hea (by cases rn <;> first | rfl | exact hsp) hal hlen_new hwrite
          hEffOk hEffFail
          (fun d hd => by subst hd; rfl) (fun d hd => by subst hd; rfl))
      have hFrame := AtomSep.Entails.trans
        (AtomSep.sepConj_mono hStep (AtomSep.Entails.refl (arm64TpidrOwnOpt useTpidr s.tpidrEl0)))
        (AtomSep.Effects.wpAtEff_frame (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0))
      have hCtPostOk : AsmCore.ctTrace? (tr ++ ctDOk) = some (tr ++ ctDOk) :=
        ctTrace?_append hCtTr rfl
      have hCtPostFail : AsmCore.ctTrace? (tr ++ ctDFail) = some (tr ++ ctDFail) :=
        ctTrace?_append hCtTr rfl
      refine AtomSep.Entails.trans hFrame (AtomSep.Effects.wpAtEff_mono fun pc' => ?_)
      refine AtomSep.Entails.trans (entails_of_eq (Q :=
        ⌜pc' = pc + 4#64⌝ ∗
        ((((AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ ctDOk) ∗
              AtomSep.ditOwn .discarded true ∗ AtomSep.memSpent sz.bytes) ∗
            (AtomSep.regsOwn ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs 0#64) ∗
              AtomSep.ptsTo ea .full newBs ∗ AtomSep.exclFuel fuel)) ∨ₛ
          ((AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ ctDFail) ∗
              AtomSep.ditOwn .discarded true) ∗
            (⌜0 < fuel⌝ ∗ AtomSep.regsOwn ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs 1#64) ∗
              AtomSep.ptsToUninit ea sz.bytes ∗ AtomSep.exclFuel (fuel - 1)))) ∗
          arm64TpidrOwnOpt useTpidr s.tpidrEl0))
        (by sep_perm)) ?_
      refine AtomSep.sepConj_mono (AtomSep.Entails.refl _) ?_
      rw [AtomSep.sepOr_sepConj_left]
      refine AtomSep.sepOr_elim ?_ ?_
      · refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ true)
        refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ (tr ++ ctDOk))
        simp only [↓reduceIte, arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
        refine AtomSep.Entails.trans (entails_of_eq (Q :=
          ((AtomSep.regsOwn ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs 0#64) ∗
            arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗ AtomSep.ctTraceOwn (tr ++ ctDOk) ∗
            AtomSep.ptsTo ea .full newBs) ∗
          (AtomSep.exclFuel fuel ∗ AtomSep.effectsIgnored ∗ AtomSep.ditOwn .discarded true ∗
            AtomSep.memSpent sz.bytes)) (by sep_perm)) ?_
        refine AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _) ?_
        refine AtomSep.Entails.trans (AtomSep.pure_sepConj_intro_left hCtPostOk (AtomSep.Entails.refl _)) ?_
        exact entails_of_eq (by sep_perm)
      · refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ false)
        refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ (tr ++ ctDFail))
        simp only [Bool.false_eq_true, ↓reduceIte, arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
        refine AtomSep.Entails.trans (entails_of_eq (Q :=
          ((AtomSep.regsOwn ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs 1#64) ∗
            arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗ AtomSep.ctTraceOwn (tr ++ ctDFail) ∗
            (⌜0 < fuel⌝ ∗ AtomSep.exclFuel (fuel - 1) ∗ AtomSep.ptsToUninit ea sz.bytes)) ∗
          (AtomSep.effectsIgnored ∗ AtomSep.ditOwn .discarded true)) (by sep_perm)) ?_
        refine AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _) ?_
        refine AtomSep.Entails.trans (AtomSep.pure_sepConj_intro_left hCtPostFail (AtomSep.Entails.refl _)) ?_
        exact entails_of_eq (by sep_perm)

private theorem arm64_step_stxr_ptsTo_eff_wp
    (useTpidr : Bool) (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc ea : BitVec 64} {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    {s : _root_.Arm64.State} {oldBs newBs : List (BitVec 8)}
    {tr : List (AsmCore.Effect RegWidth)} {fuel : Nat}
    (hea : (AtomSep.MachineRegs.ofState s).readReg64 rn = ea)
    (hsp : AtomSep.checkRegSPAlignedPure (AtomSep.MachineRegs.ofState s) rn = true)
    (hal : sz.isAligned ea = true)
    (hlen_old : oldBs.length = sz.bytes)
    (hlen_new : newBs.length = sz.bytes)
    (hwrite : ∀ m : AsmCore.Memory,
      m.writeSized sz ea ((AtomSep.MachineRegs.ofState s).readReg64 rt) = m.writeBytes ea newBs) :
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
      arm64DecodedAt pc (.stxr sz rel rs rn rt) ∗ stxrMemCredits lm sz ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
      AtomSep.ptsTo ea .full oldBs ∗ AtomSep.exclFuel fuel) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ ok : Bool, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        let statusVal : BitVec 64 := if ok then 0#64 else 1#64
        arm64StateOwnOpt useTpidr (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs statusVal) s) ∗
        (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
        (if ok then AtomSep.ptsTo ea .full newBs
         else ⌜0 < fuel⌝ ∗ AtomSep.exclFuel (fuel - 1) ∗ AtomSep.ptsTo ea .full oldBs)) := by
  dsimp only [arm64DecodedAt, arm64StateOwnOpt]
  refine AtomSep.Entails.trans (entails_of_eq (Q :=
    (∃ₛ word : BitVec 32,
      ⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some (.stxr sz rel rs rn rt) ∧
        (_root_.Arm64.Instr.stxr sz rel rs rn rt = _root_.Arm64.Instr.system false 0#16 →
          word = AtomSep.svc0InstrWord)⌝ ∗
      AtomSep.codeAt pc (AsmCore.leBytes32 word)) ∗
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ stxrMemCredits lm sz ∗
      AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗
      arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
      AtomSep.ptsTo ea .full oldBs ∗ AtomSep.exclFuel fuel)) (by sep_perm)) ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun word => ?_
  refine AtomSep.Entails.trans (entails_of_eq (Q :=
    ⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some (.stxr sz rel rs rn rt) ∧
      (_root_.Arm64.Instr.stxr sz rel rs rn rt = _root_.Arm64.Instr.system false 0#16 →
        word = AtomSep.svc0InstrWord)⌝ ∗
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
      stxrMemCredits lm sz ∗ AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗
      arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
      AtomSep.ptsTo ea .full oldBs ∗ AtomSep.exclFuel fuel)) (by sep_perm)) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨hAlPc, hDec, _⟩ => ?_
  cases lm with
  | erased =>
      simp only [arm64ModeCtx, arm64L0MachineOpt_ditCtx_erased, stxrMemCredits,
        arm64L0MachineOpt_leakRes_erased]
      have hEff : AtomSep.EffStep (fun d => AsmCore.syscallTrace d = []) (fun _ => True) id
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memCreditsUnbounded)
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memCreditsUnbounded) :=
        AtomSep.EffStep.sysc_unchanged (fun _ h => h)
      have hStep := AtomSep.Effects.wpAtEff_of_reachesEff
        (AtomSep.ReachesEff.step_stxr_ptsTo_eff (onExit := onExit) (pc := pc) (ea := ea)
          (word := word) (sz := sz) (rel := rel) (rs := rs) (rn := rn) (rt := rt)
          (rb := AtomSep.MachineRegs.ofState s) (oldBs := oldBs) (newBs := newBs) (k := fuel)
          hAlPc hDec hea (by cases rn <;> first | rfl | exact hsp) hal hlen_old hlen_new hwrite
          hEff hEff
          (fun d _ => by cases d <;> simp [AsmCore.syscallTrace])
          (fun d _ => by cases d <;> simp [AsmCore.syscallTrace]))
      have hFrame := AtomSep.Entails.trans
        (AtomSep.sepConj_mono hStep (AtomSep.Entails.refl (arm64TpidrOwnOpt useTpidr s.tpidrEl0)))
        (AtomSep.Effects.wpAtEff_frame (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0))
      refine AtomSep.Entails.trans (entails_of_eq (Q :=
        ((AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memCreditsUnbounded) ∗
          (AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ AtomSep.ptsTo ea .full oldBs ∗
            AtomSep.exclFuel fuel)) ∗
          arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
        (AtomSep.syscallTraceIgnored ∗ AtomSep.emp ∗ AtomSep.emp ∗ AtomSep.emp)) (by sep_perm)) ?_
      refine AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _) ?_
      refine AtomSep.Entails.trans hFrame (AtomSep.Effects.wpAtEff_mono fun pc' => ?_)
      refine AtomSep.Entails.trans (entails_of_eq (Q :=
        ⌜pc' = pc + 4#64⌝ ∗
        ((((AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memCreditsUnbounded) ∗
            (AtomSep.regsOwn ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs 0#64) ∗
              AtomSep.ptsTo ea .full newBs ∗ AtomSep.exclFuel fuel)) ∨ₛ
          ((AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memCreditsUnbounded) ∗
            (⌜0 < fuel⌝ ∗ AtomSep.regsOwn ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs 1#64) ∗
              AtomSep.ptsTo ea .full oldBs ∗ AtomSep.exclFuel (fuel - 1)))) ∗
          arm64TpidrOwnOpt useTpidr s.tpidrEl0))
        (by sep_perm)) ?_
      refine AtomSep.sepConj_mono (AtomSep.Entails.refl _) ?_
      rw [AtomSep.sepOr_sepConj_left]
      refine AtomSep.sepOr_elim ?_ ?_
      · refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ true)
        refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ tr)
        simp only [↓reduceIte, arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
        refine AtomSep.Entails.trans (entails_of_eq (Q :=
          ((AtomSep.regsOwn ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs 0#64) ∗
            arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗ AtomSep.emp ∗ AtomSep.ptsTo ea .full newBs) ∗
          (AtomSep.exclFuel fuel ∗ AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗
            AtomSep.memCreditsUnbounded)) (by sep_perm))
          (AtomSep.sepConj_elim_left _ _)
      · refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ false)
        refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ tr)
        simp only [Bool.false_eq_true, ↓reduceIte, arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
        refine AtomSep.Entails.trans (entails_of_eq (Q :=
          ((AtomSep.regsOwn ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs 1#64) ∗
            arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗ AtomSep.emp ∗
            (⌜0 < fuel⌝ ∗ AtomSep.exclFuel (fuel - 1) ∗ AtomSep.ptsTo ea .full oldBs)) ∗
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗
            AtomSep.memCreditsUnbounded)) (by sep_perm))
          (AtomSep.sepConj_elim_left _ _)
  | traced =>
      simp only [arm64ModeCtx, arm64L0MachineOpt_ditCtx_traced, stxrMemCredits,
        arm64L0MachineOpt_leakRes_traced, arm64LeakInv]
      refine AtomSep.Entails.trans (entails_of_eq (Q :=
        ⌜AsmCore.ctTrace? tr = some tr⌝ ∗
        ((AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗ AtomSep.ditOwn .discarded true ∗
            AtomSep.memCredits sz.bytes) ∗
          (AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ AtomSep.ptsTo ea .full oldBs ∗
            AtomSep.exclFuel fuel)) ∗
          arm64TpidrOwnOpt useTpidr s.tpidrEl0)) (by sep_perm)) ?_
      refine AtomSep.pure_sepConj_elim_left fun hCtTr => ?_
      let ctDOk : List (AsmCore.Effect RegWidth) := [.pc pc, .memWrite ea sz.bytes]
      let ctDFail : List (AsmCore.Effect RegWidth) := [.pc pc, .memWrite ea 0]
      have hEffOk : AtomSep.EffStep (fun d => d = ctDOk) (fun d => d = true) id
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗ AtomSep.ditOwn .discarded true ∗
            AtomSep.memCredits sz.bytes)
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ ctDOk) ∗ AtomSep.ditOwn .discarded true ∗
            AtomSep.memSpent sz.bytes) :=
        AtomSep.EffStep.ct_spend
          (fun d hd => by subst hd; rfl)
          (fun d hd => by subst hd; rfl)
          (fun d hd => by subst hd; simp [ctDOk, AsmCore.memAccessBytes])
      have hEffFail : AtomSep.EffStep (fun d => d = ctDFail) (fun d => d = true) id
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗ AtomSep.ditOwn .discarded true ∗
            AtomSep.memCredits sz.bytes)
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ ctDFail) ∗
            AtomSep.ditOwn .discarded true) :=
        AtomSep.EffStep.conseq
          (AtomSep.Entails.trans (entails_of_eq (by sep_perm))
            (AtomSep.sepConj_elim_left _ (AtomSep.memCredits sz.bytes)))
          (AtomSep.Entails.refl _) (fun _ h => h) (fun _ h => h)
          (AtomSep.EffStep.ct_zero
            (fun d hd => by subst hd; rfl)
            (fun d hd => by subst hd; rfl)
            (fun d hd => by subst hd; simp [ctDFail, AsmCore.memAccessBytes]))
      have hStep := AtomSep.Effects.wpAtEff_of_reachesEff
        (AtomSep.ReachesEff.step_stxr_ptsTo_eff (onExit := onExit) (pc := pc) (ea := ea)
          (word := word) (sz := sz) (rel := rel) (rs := rs) (rn := rn) (rt := rt)
          (rb := AtomSep.MachineRegs.ofState s) (oldBs := oldBs) (newBs := newBs) (k := fuel)
          hAlPc hDec hea (by cases rn <;> first | rfl | exact hsp) hal hlen_old hlen_new hwrite
          hEffOk hEffFail
          (fun d hd => by subst hd; rfl) (fun d hd => by subst hd; rfl))
      have hFrame := AtomSep.Entails.trans
        (AtomSep.sepConj_mono hStep (AtomSep.Entails.refl (arm64TpidrOwnOpt useTpidr s.tpidrEl0)))
        (AtomSep.Effects.wpAtEff_frame (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0))
      have hCtPostOk : AsmCore.ctTrace? (tr ++ ctDOk) = some (tr ++ ctDOk) :=
        ctTrace?_append hCtTr rfl
      have hCtPostFail : AsmCore.ctTrace? (tr ++ ctDFail) = some (tr ++ ctDFail) :=
        ctTrace?_append hCtTr rfl
      refine AtomSep.Entails.trans hFrame (AtomSep.Effects.wpAtEff_mono fun pc' => ?_)
      refine AtomSep.Entails.trans (entails_of_eq (Q :=
        ⌜pc' = pc + 4#64⌝ ∗
        ((((AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ ctDOk) ∗
              AtomSep.ditOwn .discarded true ∗ AtomSep.memSpent sz.bytes) ∗
            (AtomSep.regsOwn ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs 0#64) ∗
              AtomSep.ptsTo ea .full newBs ∗ AtomSep.exclFuel fuel)) ∨ₛ
          ((AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ ctDFail) ∗
              AtomSep.ditOwn .discarded true) ∗
            (⌜0 < fuel⌝ ∗ AtomSep.regsOwn ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs 1#64) ∗
              AtomSep.ptsTo ea .full oldBs ∗ AtomSep.exclFuel (fuel - 1)))) ∗
          arm64TpidrOwnOpt useTpidr s.tpidrEl0))
        (by sep_perm)) ?_
      refine AtomSep.sepConj_mono (AtomSep.Entails.refl _) ?_
      rw [AtomSep.sepOr_sepConj_left]
      refine AtomSep.sepOr_elim ?_ ?_
      · refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ true)
        refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ (tr ++ ctDOk))
        simp only [↓reduceIte, arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
        refine AtomSep.Entails.trans (entails_of_eq (Q :=
          ((AtomSep.regsOwn ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs 0#64) ∗
            arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗ AtomSep.ctTraceOwn (tr ++ ctDOk) ∗
            AtomSep.ptsTo ea .full newBs) ∗
          (AtomSep.exclFuel fuel ∗ AtomSep.effectsIgnored ∗ AtomSep.ditOwn .discarded true ∗
            AtomSep.memSpent sz.bytes)) (by sep_perm)) ?_
        refine AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _) ?_
        refine AtomSep.Entails.trans (AtomSep.pure_sepConj_intro_left hCtPostOk (AtomSep.Entails.refl _)) ?_
        exact entails_of_eq (by sep_perm)
      · refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ false)
        refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ (tr ++ ctDFail))
        simp only [Bool.false_eq_true, ↓reduceIte, arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
        refine AtomSep.Entails.trans (entails_of_eq (Q :=
          ((AtomSep.regsOwn ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs 1#64) ∗
            arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗ AtomSep.ctTraceOwn (tr ++ ctDFail) ∗
            (⌜0 < fuel⌝ ∗ AtomSep.exclFuel (fuel - 1) ∗ AtomSep.ptsTo ea .full oldBs)) ∗
          (AtomSep.effectsIgnored ∗ AtomSep.ditOwn .discarded true)) (by sep_perm)) ?_
        refine AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _) ?_
        refine AtomSep.Entails.trans (AtomSep.pure_sepConj_intro_left hCtPostFail (AtomSep.Entails.refl _)) ?_
        exact entails_of_eq (by sep_perm)

/-- Parameterized zero-assumption traced `Arm64InsnSimOkOpt` soundness of `checkArm64StxrInsn`
    over `arm64L0MachineOpt useTpidr` across BOTH `LeakModel.erased` and `LeakModel.traced`,
    proved from `AtomSep.ReachesEff.step_stxr_uninit_eff` and `AtomSep.ReachesEff.step_stxr_ptsTo_eff`
    for both 32-bit and 64-bit `STXR`/`STLXR` (`0 sorry`, `0 bv_decide`). -/
public theorem checkArm64StxrInsn_eff_soundOpt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr) (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64StxrInsn lm cc insn st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) insn st st' ops := by
  cases insn with
  | stxr sz rel rs rn rt =>
      dsimp only [checkArm64StxrInsn] at hChk
      rcases hB : lookupRegOps st.locMap rn with _ | ⟨bOps, kb, bVar⟩
      · rw [hB] at hChk; cases hChk
      · rw [hB] at hChk; dsimp only at hChk
        let spInfo := baseSpOps rn bVar
        let alOps := natAlignAssertOps spInfo.2.2 sz
        let ka := natAlignAssertPushed sz
        rcases hV : lookupRegOps (LocMap.shift st.locMap (kb + spInfo.2.1 + ka)) rt with _ | ⟨vOps, kv, vVar⟩
        · rw [hV] at hChk; cases hChk
        · rw [hV] at hChk; dsimp only at hChk
          let ti := strTruncInfo sz (spInfo.2.2 + ka) vVar kv
          let ord : AtomOrd := if rel then .release else .relaxed
          let expected :=
            bOps ++ spInfo.1 ++ alOps ++ vOps ++ ti.1 ++
              [ .storeExcl (arm64MemWidthToMemW sz) ord ti.2.2.2 ti.2.2.1,
                .pure (.const .w64 0#64) [],
                .pure (.const .w64 1#64) [],
                .pure (.select (.int .w64)) [2, 1, 0] ]
          cases hEq : arm64OpsEq ops expected
          · rw [hEq] at hChk; simp at hChk
          · rw [hEq] at hChk; simp only [↓reduceIte] at hChk
            have hOps : ops = expected := by simpa using hEq
            let totalShift := kb + spInfo.2.1 + ka + kv + ti.2.1 + 4
            rcases hGpr : checkGprWriteUpdate cc st rs (LocMap.shift st.locMap totalShift) 0 with _ | lm1
            · rw [hGpr] at hChk; cases hChk
            · rw [hGpr] at hChk; simp only [Option.some.injEq] at hChk; subst hChk
              refine arm64_insnSimOk_intro_opt useTpidr lm ctx cc pc (pc + 4#64) (.stxr sz rel rs rn rt) st _ ops
                fun envCtx cfg onExit fs env tr s k hMatch hSp hTls => ?_
              let ea0 := (AtomSep.MachineRegs.ofState s).readReg64 rn
              let newBs := AtomSep.encodeMemSizedPure sz ((AtomSep.MachineRegs.ofState s).readReg64 rt)
              have hPref := wpOps_stxr_prefix lm envCtx cfg fs.ab onExit st sz rn rt rel
                bOps vOps kb kv bVar vVar env s hMatch hB hV k
              rw [hOps]
              refine AtomSep.Entails.trans
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                        (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                          (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                            (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hPref))))))) ?_
              simp only [AtomSep.sepExists_sepConj_right]
              refine AtomSep.sepExists_elim fun pPre => ?_
              refine AtomSep.sepExists_elim fun fuel => ?_
              refine elim_pure_at_8 fun ⟨hLenPre, hSpAl, hAl⟩ => ?_
              have hLenNew : newBs.length = sz.bytes := AtomSep.length_encodeMemSizedPure sz _
              have hWrite : ∀ m : AsmCore.Memory,
                  m.writeSized sz ea0 ((AtomSep.MachineRegs.ofState s).readReg64 rt) =
                    m.writeBytes ea0 newBs :=
                fun m => AtomSep.mem_writeSized_eq_writeBytes m ea0 sz _
              refine AtomSep.Entails.trans (entails_of_eq (Q :=
                ((AtomSep.ptsToUninit ea0 sz.bytes ∗
                    ∀ₛ succeeded : Bool,
                      if succeeded then
                        AtomSep.ptsTo ea0 .full newBs -∗
                          k (.int .w64 0#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool true :: (pPre ++ env))
                      else
                        ⌜0 < fuel⌝ -∗ AtomSep.exclFuel (fuel - 1) -∗ AtomSep.ptsToUninit ea0 sz.bytes -∗
                          k (.int .w64 1#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool false :: (pPre ++ env))) ∨ₛ
                  (∃ₛ oldBs : List (BitVec 8),
                    ⌜oldBs.length = sz.bytes⌝ ∗ AtomSep.ptsTo ea0 .full oldBs ∗
                    ∀ₛ succeeded : Bool,
                      if succeeded then
                        AtomSep.ptsTo ea0 .full newBs -∗
                          k (.int .w64 0#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool true :: (pPre ++ env))
                      else
                        ⌜0 < fuel⌝ -∗ AtomSep.exclFuel (fuel - 1) -∗ AtomSep.ptsTo ea0 .full oldBs -∗
                          k (.int .w64 1#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool false :: (pPre ++ env)))) ∗
                (AtomSep.exclFuel fuel ∗ arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
                  arm64DecodedAt pc (.stxr sz rel rs rn rt) ∗ stxrMemCredits lm sz ∗ arm64StateOwnOpt useTpidr s ∗
                  (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s)) (by sep_perm)) ?_
              rw [AtomSep.sepOr_sepConj_left]
              refine AtomSep.sepOr_elim ?_ ?_
              · have hStep := arm64_step_stxr_uninit_eff_wp useTpidr lm (onExit := onExit) (pc := pc)
                  (ea := ea0) (sz := sz) (rel := rel) (rs := rs) (rn := rn) (rt := rt) (s := s)
                  (newBs := newBs) (tr := tr) (fuel := fuel) rfl hSpAl hAl hLenNew hWrite
                refine AtomSep.Entails.trans (entails_of_eq (Q :=
                  (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
                    arm64DecodedAt pc (.stxr sz rel rs rn rt) ∗ stxrMemCredits lm sz ∗
                    arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                    AtomSep.ptsToUninit ea0 sz.bytes ∗ AtomSep.exclFuel fuel) ∗
                  (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                    ∀ₛ succeeded : Bool,
                      if succeeded then
                        AtomSep.ptsTo ea0 .full newBs -∗
                          k (.int .w64 0#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool true :: (pPre ++ env))
                      else
                        ⌜0 < fuel⌝ -∗ AtomSep.exclFuel (fuel - 1) -∗ AtomSep.ptsToUninit ea0 sz.bytes -∗
                          k (.int .w64 1#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool false :: (pPre ++ env)))) (by sep_perm)) ?_
                refine AtomSep.Entails.trans ((arm64L0MachineOpt useTpidr).wpAtEffAt_frame _ hStep) ?_
                refine (arm64L0MachineOpt useTpidr).wpAtEffAt_conseq (AtomSep.Entails.refl _) (AtomSep.Entails.refl _) ?_
                refine AtomSep.Entails.trans (AtomSep.Entails.refl (P :=
                  (∃ₛ ok : Bool, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                    let statusVal : BitVec 64 := if ok then 0#64 else 1#64
                    arm64StateOwnOpt useTpidr (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs statusVal) s) ∗
                    (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                    (if ok then AtomSep.ptsTo ea0 .full newBs
                     else ⌜0 < fuel⌝ ∗ AtomSep.exclFuel (fuel - 1) ∗ AtomSep.ptsToUninit ea0 sz.bytes)) ∗
                  (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                    ∀ₛ succeeded : Bool,
                      if succeeded then
                        AtomSep.ptsTo ea0 .full newBs -∗
                          k (.int .w64 0#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool true :: (pPre ++ env))
                      else
                        ⌜0 < fuel⌝ -∗ AtomSep.exclFuel (fuel - 1) -∗ AtomSep.ptsToUninit ea0 sz.bytes -∗
                          k (.int .w64 1#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool false :: (pPre ++ env))))) ?_
                simp only [AtomSep.sepExists_sepConj_left]
                refine AtomSep.sepExists_elim fun ok => AtomSep.sepExists_elim fun tr' => ?_
                have hFinish := stxr_post_finish_opt useTpidr lm cfg cc fs st rs lm1 pPre env s tr' ok k totalShift
                  (by dsimp only [totalShift, spInfo, ka, ti]; omega) hMatch hSp hTls hGpr
                cases ok
                · have hInst := AtomSep.sepForall_elim
                    (fun succeeded : Bool =>
                      if succeeded then
                        AtomSep.ptsTo ea0 .full newBs -∗
                          k (.int .w64 0#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool true :: (pPre ++ env))
                      else
                        ⌜0 < fuel⌝ -∗ AtomSep.exclFuel (fuel - 1) -∗ AtomSep.ptsToUninit ea0 sz.bytes -∗
                          k (.int .w64 1#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool false :: (pPre ++ env))) false
                  refine AtomSep.Entails.trans (entails_of_eq (Q :=
                    arm64StateOwnOpt useTpidr (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs 1#64) s) ∗
                    (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                    PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                    ((∀ₛ succeeded : Bool,
                        if succeeded then
                          AtomSep.ptsTo ea0 .full newBs -∗
                            k (.int .w64 0#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool true :: (pPre ++ env))
                        else
                          ⌜0 < fuel⌝ -∗ AtomSep.exclFuel (fuel - 1) -∗ AtomSep.ptsToUninit ea0 sz.bytes -∗
                            k (.int .w64 1#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool false :: (pPre ++ env))) ∗
                      ⌜0 < fuel⌝ ∗ AtomSep.exclFuel (fuel - 1) ∗ AtomSep.ptsToUninit ea0 sz.bytes)) (by simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm)) ?_
                  exact AtomSep.Entails.trans
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                        (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                          (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                            (AtomSep.Entails.trans (AtomSep.sepConj_mono hInst (AtomSep.Entails.refl _))
                              sepImp_elim3))))) hFinish
                · have hInst := AtomSep.sepForall_elim
                    (fun succeeded : Bool =>
                      if succeeded then
                        AtomSep.ptsTo ea0 .full newBs -∗
                          k (.int .w64 0#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool true :: (pPre ++ env))
                      else
                        ⌜0 < fuel⌝ -∗ AtomSep.exclFuel (fuel - 1) -∗ AtomSep.ptsToUninit ea0 sz.bytes -∗
                          k (.int .w64 1#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool false :: (pPre ++ env))) true
                  refine AtomSep.Entails.trans (entails_of_eq (Q :=
                    arm64StateOwnOpt useTpidr (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs 0#64) s) ∗
                    (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                    PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                    ((∀ₛ succeeded : Bool,
                        if succeeded then
                          AtomSep.ptsTo ea0 .full newBs -∗
                            k (.int .w64 0#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool true :: (pPre ++ env))
                        else
                          ⌜0 < fuel⌝ -∗ AtomSep.exclFuel (fuel - 1) -∗ AtomSep.ptsToUninit ea0 sz.bytes -∗
                            k (.int .w64 1#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool false :: (pPre ++ env))) ∗
                      AtomSep.ptsTo ea0 .full newBs)) (by simp only [↓reduceIte]; sep_perm)) ?_
                  exact AtomSep.Entails.trans
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                        (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                          (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                            (AtomSep.Entails.trans (AtomSep.sepConj_mono hInst (AtomSep.Entails.refl _))
                              (AtomSep.sepImp_elim (AtomSep.Entails.refl _))))))) hFinish
              · simp only [AtomSep.sepExists_sepConj_left]
                refine AtomSep.sepExists_elim fun oldBs => ?_
                refine AtomSep.Entails.trans (entails_of_eq (Q :=
                  ⌜oldBs.length = sz.bytes⌝ ∗
                  ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
                    arm64DecodedAt pc (.stxr sz rel rs rn rt) ∗ stxrMemCredits lm sz ∗
                    arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                    AtomSep.ptsTo ea0 .full oldBs ∗ AtomSep.exclFuel fuel) ∗
                  (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                    ∀ₛ succeeded : Bool,
                      if succeeded then
                        AtomSep.ptsTo ea0 .full newBs -∗
                          k (.int .w64 0#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool true :: (pPre ++ env))
                      else
                        ⌜0 < fuel⌝ -∗ AtomSep.exclFuel (fuel - 1) -∗ AtomSep.ptsTo ea0 .full oldBs -∗
                          k (.int .w64 1#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool false :: (pPre ++ env))))) (by sep_perm)) ?_
                refine AtomSep.pure_sepConj_elim_left fun hLenOld => ?_
                have hStep := arm64_step_stxr_ptsTo_eff_wp useTpidr lm (onExit := onExit) (pc := pc)
                  (ea := ea0) (sz := sz) (rel := rel) (rs := rs) (rn := rn) (rt := rt) (s := s)
                  (oldBs := oldBs) (newBs := newBs) (tr := tr) (fuel := fuel) rfl hSpAl hAl hLenOld hLenNew hWrite
                refine AtomSep.Entails.trans ((arm64L0MachineOpt useTpidr).wpAtEffAt_frame _ hStep) ?_
                refine (arm64L0MachineOpt useTpidr).wpAtEffAt_conseq (AtomSep.Entails.refl _) (AtomSep.Entails.refl _) ?_
                refine AtomSep.Entails.trans (AtomSep.Entails.refl (P :=
                  (∃ₛ ok : Bool, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                    let statusVal : BitVec 64 := if ok then 0#64 else 1#64
                    arm64StateOwnOpt useTpidr (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs statusVal) s) ∗
                    (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                    (if ok then AtomSep.ptsTo ea0 .full newBs
                     else ⌜0 < fuel⌝ ∗ AtomSep.exclFuel (fuel - 1) ∗ AtomSep.ptsTo ea0 .full oldBs)) ∗
                  (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                    ∀ₛ succeeded : Bool,
                      if succeeded then
                        AtomSep.ptsTo ea0 .full newBs -∗
                          k (.int .w64 0#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool true :: (pPre ++ env))
                      else
                        ⌜0 < fuel⌝ -∗ AtomSep.exclFuel (fuel - 1) -∗ AtomSep.ptsTo ea0 .full oldBs -∗
                          k (.int .w64 1#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool false :: (pPre ++ env))))) ?_
                simp only [AtomSep.sepExists_sepConj_left]
                refine AtomSep.sepExists_elim fun ok => AtomSep.sepExists_elim fun tr' => ?_
                have hFinish := stxr_post_finish_opt useTpidr lm cfg cc fs st rs lm1 pPre env s tr' ok k totalShift
                  (by dsimp only [totalShift, spInfo, ka, ti]; omega) hMatch hSp hTls hGpr
                cases ok
                · have hInst := AtomSep.sepForall_elim
                    (fun succeeded : Bool =>
                      if succeeded then
                        AtomSep.ptsTo ea0 .full newBs -∗
                          k (.int .w64 0#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool true :: (pPre ++ env))
                      else
                        ⌜0 < fuel⌝ -∗ AtomSep.exclFuel (fuel - 1) -∗ AtomSep.ptsTo ea0 .full oldBs -∗
                          k (.int .w64 1#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool false :: (pPre ++ env))) false
                  refine AtomSep.Entails.trans (entails_of_eq (Q :=
                    arm64StateOwnOpt useTpidr (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs 1#64) s) ∗
                    (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                    PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                    ((∀ₛ succeeded : Bool,
                        if succeeded then
                          AtomSep.ptsTo ea0 .full newBs -∗
                            k (.int .w64 0#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool true :: (pPre ++ env))
                        else
                          ⌜0 < fuel⌝ -∗ AtomSep.exclFuel (fuel - 1) -∗ AtomSep.ptsTo ea0 .full oldBs -∗
                            k (.int .w64 1#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool false :: (pPre ++ env))) ∗
                      ⌜0 < fuel⌝ ∗ AtomSep.exclFuel (fuel - 1) ∗ AtomSep.ptsTo ea0 .full oldBs)) (by simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm)) ?_
                  exact AtomSep.Entails.trans
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                        (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                          (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                            (AtomSep.Entails.trans (AtomSep.sepConj_mono hInst (AtomSep.Entails.refl _))
                              sepImp_elim3))))) hFinish
                · have hInst := AtomSep.sepForall_elim
                    (fun succeeded : Bool =>
                      if succeeded then
                        AtomSep.ptsTo ea0 .full newBs -∗
                          k (.int .w64 0#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool true :: (pPre ++ env))
                      else
                        ⌜0 < fuel⌝ -∗ AtomSep.exclFuel (fuel - 1) -∗ AtomSep.ptsTo ea0 .full oldBs -∗
                          k (.int .w64 1#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool false :: (pPre ++ env))) true
                  refine AtomSep.Entails.trans (entails_of_eq (Q :=
                    arm64StateOwnOpt useTpidr (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs 0#64) s) ∗
                    (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                    PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                    ((∀ₛ succeeded : Bool,
                        if succeeded then
                          AtomSep.ptsTo ea0 .full newBs -∗
                            k (.int .w64 0#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool true :: (pPre ++ env))
                        else
                          ⌜0 < fuel⌝ -∗ AtomSep.exclFuel (fuel - 1) -∗ AtomSep.ptsTo ea0 .full oldBs -∗
                            k (.int .w64 1#64 :: .int .w64 1#64 :: .int .w64 0#64 :: .bool false :: (pPre ++ env))) ∗
                      AtomSep.ptsTo ea0 .full newBs)) (by simp only [↓reduceIte]; sep_perm)) ?_
                  exact AtomSep.Entails.trans
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                        (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                          (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                            (AtomSep.Entails.trans (AtomSep.sepConj_mono hInst (AtomSep.Entails.refl _))
                              (AtomSep.sepImp_elim (AtomSep.Entails.refl _))))))) hFinish
  | _ => simp [checkArm64StxrInsn] at hChk

/-- Zero-assumption traced `Arm64InsnSimOk` soundness of `checkArm64StxrInsn` directly on
    `AtomSep.Effects.WpAtEff` across BOTH `LeakModel.erased` and `LeakModel.traced`, proved from
    `AtomSep.ReachesEff.step_stxr_uninit_eff` and `AtomSep.ReachesEff.step_stxr_ptsTo_eff` for
    both 32-bit and 64-bit `STXR`/`STLXR` (`0 sorry`, `0 bv_decide`). -/
public theorem checkArm64StxrInsn_eff_sound
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr) (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64StxrInsn lm cc insn st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) insn st st' ops :=
  checkArm64StxrInsn_eff_soundOpt true lm ctx cc pc insn st st' ops hChk


private theorem execInstPure_cas_dit (sz : MemWidth) (acq rel : Bool) (rs rn rt : Reg)
    (u : _root_.Arm64.State) : (execInstPure (.cas sz acq rel rs rn rt) u).dit = u.dit := by
  dsimp only [execInstPure]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · cases sz <;> dsimp only <;> split <;> cases rs <;> rfl

private theorem execInstPure_atomicRmw_dit (op : AtomicOp) (sz : MemWidth) (acq rel : Bool)
    (rs rn rt : Reg) (u : _root_.Arm64.State) :
    (execInstPure (.atomicRmw op sz acq rel rs rn rt) u).dit = u.dit := by
  dsimp only [execInstPure]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · cases sz <;> cases rt <;> rfl

private theorem checkCasInsn_sound
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (sz : MemWidth) (acq rel : Bool) (rs rn rt : Reg)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkCasInsn lm cc sz acq rel rs rn rt st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.cas sz acq rel rs rn rt) st st' ops := by
  cases lm with
  | traced => simp [checkCasInsn] at hChk
  | erased =>
      dsimp only [checkCasInsn] at hChk
      rcases hB : lookupRegOps st.locMap rn with _ | ⟨bOps, kb, bVar⟩
      · rw [hB] at hChk; cases hChk
      · rw [hB] at hChk; dsimp only at hChk
        let spInfo := baseSpOps rn bVar
        let alOps := natAlignAssertOps spInfo.2.2 sz
        let ka := natAlignAssertPushed sz
        let bVar2 := spInfo.2.2 + ka
        rcases hE : lookupRegOps (LocMap.shift st.locMap (kb + spInfo.2.1 + ka)) rs with _ | ⟨eOps, ke, eVar0⟩
        · rw [hE] at hChk; cases hChk
        · rw [hE] at hChk; dsimp only at hChk
          let eTi := strTruncInfo sz bVar2 eVar0 ke
          rcases hD : lookupRegOps (LocMap.shift st.locMap (kb + spInfo.2.1 + ka + ke + eTi.2.1)) rt with _ | ⟨dOps, kd, dVar0⟩
          · rw [hD] at hChk; cases hChk
          · rw [hD] at hChk; dsimp only at hChk
            let dTi := strTruncInfo sz eTi.2.2.2 dVar0 kd
            let eVar2 := eTi.2.2.1 + kd + dTi.2.1
            let ordSucc := acqRelToAtomOrd acq rel
            let ordFail : AtomOrd := if acq then .acquire else .relaxed
            let extOps := loadExtOps (ldxrRegWidth sz) sz false
            let expected :=
              bOps ++ spInfo.1 ++ alOps ++ eOps ++ eTi.1 ++ dOps ++ dTi.1 ++
                [.casAtm (arm64MemWidthToMemW sz) ordSucc ordFail dTi.2.2.2 eVar2 dTi.2.2.1] ++ extOps
            cases hEq : arm64OpsEq ops expected
            · rw [hEq] at hChk; simp at hChk
            · rw [hEq] at hChk; simp only [↓reduceIte] at hChk
              have hOps : ops = expected := by simpa using hEq
              let totalShift := kb + spInfo.2.1 + ka + ke + eTi.2.1 + kd + dTi.2.1 + 1 + extOps.length
              rcases hGpr : checkGprWriteUpdate cc st rs (LocMap.shift st.locMap totalShift) 0 with _ | lm1
              · rw [hGpr] at hChk; cases hChk
              · rw [hGpr] at hChk; simp only [Option.some.injEq] at hChk; subst hChk
                refine arm64_insnSimOk_intro_opt useTpidr .erased ctx cc pc (pc + 4#64) (.cas sz acq rel rs rn rt) st _ ops
                  fun envCtx cfg onExit fs env tr s k hMatch hSp hTls => ?_
                let ea0 := (AtomSep.MachineRegs.ofState s).readReg64 rn
                let rsVal := (AtomSep.MachineRegs.ofState s).readReg64 rs
                let rtVal := (AtomSep.MachineRegs.ofState s).readReg64 rt
                have hPrep :
                    wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit ops env k ⊢
                      ∃ₛ pPre : List Val,
                        ⌜pPre.length = kb + spInfo.2.1 + ka + ke + eTi.2.1 + kd + dTi.2.1 ∧
                          AtomSep.checkRegSPAlignedPure (AtomSep.MachineRegs.ofState s) rn = true ∧
                          sz.isAligned ea0 = true⌝ ∗
                        ∃ₛ bs : List (BitVec 8),
                          let old := AtomSep.decodeMemSizedPure sz false bs 0
                          let newBs :=
                            if old == AtomSep.casExpectedPure sz rsVal then
                              AtomSep.encodeMemSizedPure sz rtVal
                            else bs
                          ⌜bs.length = sz.bytes⌝ ∗ AtomSep.ptsTo ea0 .full bs ∗
                          (AtomSep.ptsTo ea0 .full newBs -∗
                            wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit extOps
                              (Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pPre ++ env)) k) := by
                  rw [hOps]
                  dsimp only [expected]
                  rw [arm64_wpOps_append, arm64_wpOps_append, arm64_wpOps_append, arm64_wpOps_append,
                      arm64_wpOps_append, arm64_wpOps_append, arm64_wpOps_append, arm64_wpOps_append]
                  refine AtomSep.Entails.trans (wpOps_lookupRegOps .erased envCtx cfg fs.ab onExit st.locMap rn bOps kb bVar env s hMatch hB _) ?_
                  refine AtomSep.sepExists_elim fun p1 => AtomSep.pure_sepConj_elim_left fun ⟨hL1, hV1⟩ => ?_
                  refine AtomSep.Entails.trans (wpOps_baseSpOps .erased envCtx cfg fs.ab onExit rn bVar (p1 ++ env) s hV1 _) ?_
                  refine AtomSep.sepExists_elim fun p2 => AtomSep.pure_sepConj_elim_left fun ⟨hL2, hV2, hSpAl⟩ => ?_
                  refine AtomSep.Entails.trans (wpOps_natAlignAssertOps .erased envCtx cfg fs.ab onExit spInfo.2.2 sz
                    (p2 ++ (p1 ++ env)) ea0 hV2 _) ?_
                  refine AtomSep.sepExists_elim fun p3 => AtomSep.pure_sepConj_elim_left fun ⟨hL3, hAl⟩ => ?_
                  have hL3' : p3.length = ka := by cases sz <;> exact hL3
                  have hMatch3 : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                      (LocMap.shift st.locMap (kb + spInfo.2.1 + ka)) (p3 ++ (p2 ++ (p1 ++ env))) s := by
                    letI : DecidableEq Arm64Loc := arm64LocDecEq
                    have hA : p3 ++ (p2 ++ (p1 ++ env)) = (p3 ++ p2 ++ p1) ++ env := by simp [List.append_assoc]
                    have hL : (p3 ++ p2 ++ p1).length = kb + spInfo.2.1 + ka := by
                      simp only [List.length_append, hL1, hL2, hL3', spInfo]; omega
                    rw [hA, ← hL]; exact LocMap.envMatches_shift hMatch
                  refine AtomSep.Entails.trans (wpOps_lookupRegOps .erased envCtx cfg fs.ab onExit _ rs eOps ke eVar0
                    (p3 ++ (p2 ++ (p1 ++ env))) s hMatch3 hE _) ?_
                  refine AtomSep.sepExists_elim fun p4 => AtomSep.pure_sepConj_elim_left fun ⟨hL4, hV4⟩ => ?_
                  have hEa4 : envGet (p4 ++ (p3 ++ (p2 ++ (p1 ++ env)))) (bVar2 + ke) = .int .w64 ea0 := by
                    dsimp only [bVar2]; rw [← hL4, envGet_append_shift, ← hL3', envGet_append_shift]; exact hV2
                  refine AtomSep.Entails.trans
                    (wpOps_strTruncInfo .erased envCtx cfg fs.ab onExit sz bVar2 eVar0 ke _ ea0 rsVal hEa4 hV4 _) ?_
                  refine AtomSep.sepExists_elim fun p5 => AtomSep.pure_sepConj_elim_left fun ⟨hL5, hVe5, hEa5⟩ => ?_
                  have hMatch5 : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                      (LocMap.shift st.locMap (kb + spInfo.2.1 + ka + ke + eTi.2.1))
                      (p5 ++ (p4 ++ (p3 ++ (p2 ++ (p1 ++ env))))) s := by
                    letI : DecidableEq Arm64Loc := arm64LocDecEq
                    have hA : p5 ++ (p4 ++ (p3 ++ (p2 ++ (p1 ++ env)))) =
                        (p5 ++ p4 ++ p3 ++ p2 ++ p1) ++ env := by simp [List.append_assoc]
                    have hL : (p5 ++ p4 ++ p3 ++ p2 ++ p1).length =
                        kb + spInfo.2.1 + ka + ke + eTi.2.1 := by
                      simp only [List.length_append, hL1, hL2, hL3', hL4, hL5, spInfo, eTi]; omega
                    rw [hA, ← hL]; exact LocMap.envMatches_shift hMatch
                  refine AtomSep.Entails.trans (wpOps_lookupRegOps .erased envCtx cfg fs.ab onExit _ rt dOps kd dVar0
                    _ s hMatch5 hD _) ?_
                  refine AtomSep.sepExists_elim fun p6 => AtomSep.pure_sepConj_elim_left fun ⟨hL6, hV6⟩ => ?_
                  have hEa6 : envGet (p6 ++ (p5 ++ (p4 ++ (p3 ++ (p2 ++ (p1 ++ env)))))) (eTi.2.2.2 + kd) =
                      .int .w64 ea0 := by
                    rw [← hL6, envGet_append_shift]; exact hEa5
                  refine AtomSep.Entails.trans
                    (wpOps_strTruncInfo .erased envCtx cfg fs.ab onExit sz eTi.2.2.2 dVar0 kd _ ea0 rtVal hEa6 hV6 _) ?_
                  refine AtomSep.sepExists_elim fun p7 => AtomSep.pure_sepConj_elim_left fun ⟨hL7, hVd7, hEa7⟩ => ?_
                  have hVe7 : envGet (p7 ++ (p6 ++ (p5 ++ (p4 ++ (p3 ++ (p2 ++ (p1 ++ env))))))) eVar2 =
                      truncValForMemWidth sz rsVal := by
                    dsimp only [eVar2]
                    rw [← hL7, envGet_append_shift, ← hL6, envGet_append_shift]; exact hVe5
                  have hAssoc7 : p7 ++ (p6 ++ (p5 ++ (p4 ++ (p3 ++ (p2 ++ (p1 ++ env)))))) =
                      (p7 ++ p6 ++ p5 ++ p4 ++ p3 ++ p2 ++ p1) ++ env := by simp [List.append_assoc]
                  rw [hAssoc7] at hEa7 hVe7 hVd7 ⊢
                  dsimp only [wpOps, wpOp]
                  rw [hEa7, hVe7, hVd7]
                  simp only [Val.as64, arm64MemWidthToMemW_bytes, cas_matched_eq,
                    encodeLE_truncValForMemWidth, arm64V4Arch_emitLeak_erased]
                  refine AtomSep.Entails.trans ?_
                    (AtomSep.sepExists_intro _ (p7 ++ p6 ++ p5 ++ p4 ++ p3 ++ p2 ++ p1))
                  change (AtomSep.emp ∗ ∃ₛ bs : List (BitVec 8),
                    ⌜bs.length = sz.bytes⌝ ∗
                    (if (AtomSep.decodeMemSizedPure sz false bs 0 == AtomSep.casExpectedPure sz rsVal) = true then
                      AtomSep.emp else AtomSep.emp) ∗
                    AtomSep.ptsTo ea0 .full bs ∗ _) ⊢ _
                  simp only [ite_self, AtomSep.emp_sepConj]
                  refine AtomSep.pure_sepConj_intro_left
                    ⟨by simp only [List.length_append, hL1, hL2, hL3', hL4, hL5, hL6, hL7, spInfo, eTi, dTi]; omega,
                      hSpAl, hAl⟩ (AtomSep.Entails.refl _)
                refine AtomSep.Entails.trans
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                        (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                          (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                            (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                              (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hPrep))))))) ?_
                simp only [AtomSep.sepExists_sepConj_right]
                refine AtomSep.sepExists_elim fun pPre => AtomSep.sepExists_elim fun bs => ?_
                let rawVal := AtomSep.decodeMemSizedPure sz false bs 0
                let newBs :=
                  if rawVal == AtomSep.casExpectedPure sz rsVal then
                    AtomSep.encodeMemSizedPure sz rtVal
                  else bs
                refine AtomSep.Entails.trans (entails_of_eq (Q :=
                  ⌜pPre.length = kb + spInfo.2.1 + ka + ke + eTi.2.1 + kd + dTi.2.1 ∧
                    AtomSep.checkRegSPAlignedPure (AtomSep.MachineRegs.ofState s) rn = true ∧
                    sz.isAligned ea0 = true⌝ ∗ ⌜bs.length = sz.bytes⌝ ∗
                  ((arm64ModeCtx .erased ∗ (arm64L0MachineOpt useTpidr).ditCtx .erased ∗
                    arm64DecodedAt pc (.cas sz acq rel rs rn rt) ∗
                    arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes .erased tr ∗ AtomSep.ptsTo ea0 .full bs) ∗
                    (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                      (AtomSep.ptsTo ea0 .full newBs -∗
                        wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit extOps
                          (Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pPre ++ env)) k)))) (by sep_perm)) ?_
                refine AtomSep.pure_sepConj_elim_left fun ⟨hLenPre, hSpAl, hAl⟩ =>
                  AtomSep.pure_sepConj_elim_left fun hLenBs => ?_
                let rb' := (AtomSep.MachineRegs.ofState s).writeReg (ldxrRegWidth sz) rs rawVal
                have hAlAtm : AtomSep.checkAtomicAligned (.cas sz acq rel rs rn rt)
                    (AtomSep.MachineRegs.ofState s) = true := by
                  dsimp only [AtomSep.checkAtomicAligned]
                  exact Bool.and_eq_true_iff.mpr ⟨hSpAl, hAl⟩
                have hFin : AtomSep.evalMemRmwFinish? pc (.cas sz acq rel rs rn rt)
                    (AtomSep.MachineRegs.ofState s) bs = some (newBs, pc + 4#64, rb') := by
                  cases sz <;> rfl
                have hStep := arm64_step_rmw_erased_wp useTpidr (onExit := onExit) (pc := pc) (ea := ea0)
                  (insn := .cas sz acq rel rs rn rt) (width := sz.bytes) (s := s) (rb' := rb')
                  (oldBs := bs) (newBs := newBs) (tr := tr)
                  hAlAtm rfl hLenBs hFin (execInstPure_cas_dit sz acq rel rs rn rt)
                  (by intro h; cases h)
                refine AtomSep.Entails.trans ((arm64L0MachineOpt useTpidr).wpAtEffAt_frame _ hStep) ?_
                refine (arm64L0MachineOpt useTpidr).wpAtEffAt_conseq (AtomSep.Entails.refl _) (AtomSep.Entails.refl _) ?_
                change (_ ∗ _) ⊢ _
                let s' := arm64ApplyRegs rb' s
                refine AtomSep.Entails.trans (entails_of_eq (Q :=
                  arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes .erased tr ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                  ((AtomSep.ptsTo ea0 .full newBs -∗
                    wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit extOps
                      (Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pPre ++ env)) k) ∗
                    AtomSep.ptsTo ea0 .full newBs)) (by sep_perm)) ?_
                refine AtomSep.Entails.trans
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                        (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                          (AtomSep.Entails.trans (AtomSep.sepImp_elim (AtomSep.Entails.refl _))
                            (wpOps_loadExtOps .erased envCtx cfg fs.ab onExit (ldxrRegWidth sz) sz false bs (pPre ++ env) k)))))) ?_
                simp only [AtomSep.sepExists_sepConj_right]
                refine AtomSep.sepExists_elim fun pExt => ?_
                refine AtomSep.Entails.trans (entails_of_eq (Q :=
                  ⌜pExt.length = extOps.length ∧
                    envGet (pExt ++ Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pPre ++ env)) 0 =
                      .int .w64 (match ldxrRegWidth sz with | .W64 => rawVal | .W32 => (rawVal.truncate 32).zeroExtend 64)⌝ ∗
                  (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes .erased tr ∗
                    PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                    k (pExt ++ Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pPre ++ env)))) (by sep_perm)) ?_
                refine AtomSep.pure_sepConj_elim_left fun ⟨hLenExt, hRes0⟩ => ?_
                let env' := pExt ++ Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pPre ++ env)
                have hShiftLen : (pExt ++ [Val.decodeLE (arm64MemWidthToMemW sz) bs] ++ pPre).length = totalShift := by
                  simp only [List.length_append, List.length_singleton, hLenExt, hLenPre, totalShift]; omega
                have hMatchShift : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                    (LocMap.shift st.locMap totalShift) env' s := by
                  letI : DecidableEq Arm64Loc := arm64LocDecEq
                  rw [show env' = (pExt ++ [Val.decodeLE (arm64MemWidthToMemW sz) bs] ++ pPre) ++ env by
                    simp [env', List.append_assoc], ← hShiftLen]
                  exact LocMap.envMatches_shift hMatch
                have hGprRes := checkGprWriteUpdate_sound useTpidr cc { fs with spOffset := st.spOffset } st
                  (ldxrRegWidth sz) rs (LocMap.shift st.locMap totalShift) lm1 0 env' s rawVal hGpr hMatchShift hRes0
                dsimp only at hGprRes
                refine AtomSep.Entails.trans
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (entails_of_eq hGprRes.2.2.2.1.symm)
                        (AtomSep.sepConj_mono (entails_of_eq hGprRes.2.2.2.2.symm)
                          (AtomSep.Entails.refl _))))) ?_
                exact arm64_step_post_intro_opt useTpidr .erased cfg cc fs { st with locMap := lm1 }
                  s' env' tr k hGprRes.1 (by rw [hGprRes.2.1, hSp]) (by rw [hGprRes.2.2.1, hTls])

private theorem wpOps_clrNotOps
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (op : AtomicOp) (sz : MemWidth) (eaVar vVar : VarId) (env : List Val)
    (eaVal rsVal : BitVec 64)
    (hEa : envGet env eaVar = .int .w64 eaVal)
    (hV : envGet env vVar = truncValForMemWidth sz rsVal)
    (k : List Val → AtomSep.SepProp) :
    let clrOps : List Op := if op == .CLR then [.pure (.un .not (arm64MemWidthToW sz)) [vVar]] else []
    let kc : Nat := if op == .CLR then 1 else 0
    let vVar2 : VarId := if op == .CLR then 0 else vVar
    let eaVar2 : VarId := eaVar + kc
    wpOps arm64V4Arch lm envCtx cfg ab onExit clrOps env k ⊢
      ∃ₛ pC : List Val,
        ⌜pC.length = kc ∧
          envGet (pC ++ env) vVar2 = rmwOperandVal op sz rsVal ∧
          envGet (pC ++ env) eaVar2 = .int .w64 eaVal⌝ ∗
        k (pC ++ env) := by
  by_cases hClr : op = .CLR
  · subst hClr
    have hEqT : (AtomicOp.CLR == AtomicOp.CLR) = true := rfl
    cases sz <;> (
      simp only [hEqT, ↓reduceIte, arm64MemWidthToW, wpOps, wpOp, evalCorePureOp,
        evalUnOp, envGetList, List.map_cons, List.map_nil, argAt, Val.asInt, List.getD_cons_zero,
        hV, truncValForMemWidth, ↓reduceDIte]
      exact sep_exists_pushed [_] ⟨rfl, rfl, by simpa [envGet_succ] using hEa⟩)
  · have hEqF : (op == AtomicOp.CLR) = false := by
      cases op <;> first | exact (hClr rfl).elim | rfl
    simp only [hEqF, Bool.false_eq_true, ↓reduceIte, wpOps, Nat.add_zero]
    have hRmw : rmwOperandVal op sz rsVal = truncValForMemWidth sz rsVal := by
      cases sz <;> simp [rmwOperandVal, truncValForMemWidth, hEqF]
    rw [hRmw]
    exact sep_exists_pushed [] ⟨rfl, hV, hEa⟩

private theorem checkAtomicRmwInsn_sound
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (op : AtomicOp) (sz : MemWidth) (acq rel : Bool) (rs rn rt : Reg)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkAtomicRmwInsn lm cc op sz acq rel rs rn rt st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.atomicRmw op sz acq rel rs rn rt) st st' ops := by
  cases lm with
  | traced => simp [checkAtomicRmwInsn] at hChk
  | erased =>
      dsimp only [checkAtomicRmwInsn] at hChk
      rcases hB : lookupRegOps st.locMap rn with _ | ⟨bOps, kb, bVar⟩
      · rw [hB] at hChk; cases hChk
      · rw [hB] at hChk; dsimp only at hChk
        let spInfo := baseSpOps rn bVar
        let alOps := natAlignAssertOps spInfo.2.2 sz
        let ka := natAlignAssertPushed sz
        let bVar2 := spInfo.2.2 + ka
        rcases hV : lookupRegOps (LocMap.shift st.locMap (kb + spInfo.2.1 + ka)) rs with _ | ⟨vOps, kv, vVar⟩
        · rw [hV] at hChk; cases hChk
        · rw [hV] at hChk; dsimp only at hChk
          let ti := strTruncInfo sz bVar2 vVar kv
          let clrOps : List Op :=
            if op == .CLR then [.pure (.un .not (arm64MemWidthToW sz)) [ti.2.2.1]] else []
          let kc : Nat := if op == .CLR then 1 else 0
          let vVar2 : VarId := if op == .CLR then 0 else ti.2.2.1
          let eaVar2 : VarId := ti.2.2.2 + kc
          let ord := acqRelToAtomOrd acq rel
          let extOps := loadExtOps (ldxrRegWidth sz) sz false
          let expected :=
            bOps ++ spInfo.1 ++ alOps ++ vOps ++ ti.1 ++ clrOps ++
              [.rmwAtm (atomicOpToRmwOp op) (arm64MemWidthToMemW sz) ord eaVar2 vVar2] ++ extOps
          cases hEq : arm64OpsEq ops expected
          · rw [hEq] at hChk; simp at hChk
          · rw [hEq] at hChk; simp only [↓reduceIte] at hChk
            have hOps : ops = expected := by simpa using hEq
            let totalShift := kb + spInfo.2.1 + ka + kv + ti.2.1 + kc + 1 + extOps.length
            rcases hGpr : checkGprWriteUpdate cc st rt (LocMap.shift st.locMap totalShift) 0 with _ | lm1
            · rw [hGpr] at hChk; cases hChk
            · rw [hGpr] at hChk; simp only [Option.some.injEq] at hChk; subst hChk
              refine arm64_insnSimOk_intro_opt useTpidr .erased ctx cc pc (pc + 4#64) (.atomicRmw op sz acq rel rs rn rt) st _ ops
                fun envCtx cfg onExit fs env tr s k hMatch hSp hTls => ?_
              let ea0 := (AtomSep.MachineRegs.ofState s).readReg64 rn
              let rsVal := (AtomSep.MachineRegs.ofState s).readReg64 rs
              have hPrep :
                  wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit ops env k ⊢
                    ∃ₛ pPre : List Val,
                      ⌜pPre.length = kb + spInfo.2.1 + ka + kv + ti.2.1 + kc ∧
                        AtomSep.checkRegSPAlignedPure (AtomSep.MachineRegs.ofState s) rn = true ∧
                        sz.isAligned ea0 = true⌝ ∗
                      ∃ₛ bs : List (BitVec 8),
                        let old := AtomSep.decodeMemSizedPure sz false bs 0
                        let newBs := AtomSep.encodeMemSizedPure sz (evalAtomicOp op sz old rsVal)
                        ⌜bs.length = sz.bytes⌝ ∗ AtomSep.ptsTo ea0 .full bs ∗
                        (AtomSep.ptsTo ea0 .full newBs -∗
                          wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit extOps
                            (Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pPre ++ env)) k) := by
                rw [hOps]
                dsimp only [expected]
                rw [arm64_wpOps_append, arm64_wpOps_append, arm64_wpOps_append, arm64_wpOps_append,
                    arm64_wpOps_append, arm64_wpOps_append, arm64_wpOps_append]
                refine AtomSep.Entails.trans (wpOps_lookupRegOps .erased envCtx cfg fs.ab onExit st.locMap rn bOps kb bVar env s hMatch hB _) ?_
                refine AtomSep.sepExists_elim fun p1 => AtomSep.pure_sepConj_elim_left fun ⟨hL1, hV1⟩ => ?_
                refine AtomSep.Entails.trans (wpOps_baseSpOps .erased envCtx cfg fs.ab onExit rn bVar (p1 ++ env) s hV1 _) ?_
                refine AtomSep.sepExists_elim fun p2 => AtomSep.pure_sepConj_elim_left fun ⟨hL2, hV2, hSpAl⟩ => ?_
                refine AtomSep.Entails.trans (wpOps_natAlignAssertOps .erased envCtx cfg fs.ab onExit spInfo.2.2 sz
                  (p2 ++ (p1 ++ env)) ea0 hV2 _) ?_
                refine AtomSep.sepExists_elim fun p3 => AtomSep.pure_sepConj_elim_left fun ⟨hL3, hAl⟩ => ?_
                have hL3' : p3.length = ka := by cases sz <;> exact hL3
                have hMatch3 : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                    (LocMap.shift st.locMap (kb + spInfo.2.1 + ka)) (p3 ++ (p2 ++ (p1 ++ env))) s := by
                  letI : DecidableEq Arm64Loc := arm64LocDecEq
                  have hA : p3 ++ (p2 ++ (p1 ++ env)) = (p3 ++ p2 ++ p1) ++ env := by simp [List.append_assoc]
                  have hL : (p3 ++ p2 ++ p1).length = kb + spInfo.2.1 + ka := by
                    simp only [List.length_append, hL1, hL2, hL3', spInfo]; omega
                  rw [hA, ← hL]; exact LocMap.envMatches_shift hMatch
                refine AtomSep.Entails.trans (wpOps_lookupRegOps .erased envCtx cfg fs.ab onExit _ rs vOps kv vVar
                  (p3 ++ (p2 ++ (p1 ++ env))) s hMatch3 hV _) ?_
                refine AtomSep.sepExists_elim fun p4 => AtomSep.pure_sepConj_elim_left fun ⟨hL4, hV4⟩ => ?_
                have hEa4 : envGet (p4 ++ (p3 ++ (p2 ++ (p1 ++ env)))) (bVar2 + kv) = .int .w64 ea0 := by
                  dsimp only [bVar2]; rw [← hL4, envGet_append_shift, ← hL3', envGet_append_shift]; exact hV2
                refine AtomSep.Entails.trans
                  (wpOps_strTruncInfo .erased envCtx cfg fs.ab onExit sz bVar2 vVar kv _ ea0 rsVal hEa4 hV4 _) ?_
                refine AtomSep.sepExists_elim fun p5 => AtomSep.pure_sepConj_elim_left fun ⟨hL5, hVt5, hEa5⟩ => ?_
                refine AtomSep.Entails.trans
                  (wpOps_clrNotOps .erased envCtx cfg fs.ab onExit op sz ti.2.2.2 ti.2.2.1 _ ea0 rsVal hEa5 hVt5 _) ?_
                refine AtomSep.sepExists_elim fun p6 => AtomSep.pure_sepConj_elim_left fun ⟨hL6, hVc6, hEa6⟩ => ?_
                have hAssoc6 : p6 ++ (p5 ++ (p4 ++ (p3 ++ (p2 ++ (p1 ++ env))))) =
                    (p6 ++ p5 ++ p4 ++ p3 ++ p2 ++ p1) ++ env := by simp [List.append_assoc]
                rw [hAssoc6] at hEa6 hVc6 ⊢
                dsimp only [wpOps, wpOp]
                rw [hEa6, hVc6]
                simp only [Val.as64, arm64MemWidthToMemW_bytes,
                  encodeLE_evalRmwVal_eq_evalAtomicOp, arm64V4Arch_emitLeak_erased]
                refine AtomSep.Entails.trans ?_
                  (AtomSep.sepExists_intro _ (p6 ++ p5 ++ p4 ++ p3 ++ p2 ++ p1))
                change (AtomSep.emp ∗ AtomSep.emp ∗ ∃ₛ bs : List (BitVec 8),
                  ⌜bs.length = sz.bytes⌝ ∗ AtomSep.ptsTo ea0 .full bs ∗ _) ⊢ _
                simp only [AtomSep.emp_sepConj]
                refine AtomSep.pure_sepConj_intro_left
                  ⟨by simp only [List.length_append, hL1, hL2, hL3', hL4, hL5, hL6, spInfo, ti, kc]; omega,
                    hSpAl, hAl⟩ (AtomSep.Entails.refl _)
              refine AtomSep.Entails.trans
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                        (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                          (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                            (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hPrep))))))) ?_
              simp only [AtomSep.sepExists_sepConj_right]
              refine AtomSep.sepExists_elim fun pPre => AtomSep.sepExists_elim fun bs => ?_
              let rawVal := AtomSep.decodeMemSizedPure sz false bs 0
              let newBs := AtomSep.encodeMemSizedPure sz (evalAtomicOp op sz rawVal rsVal)
              refine AtomSep.Entails.trans (entails_of_eq (Q :=
                ⌜pPre.length = kb + spInfo.2.1 + ka + kv + ti.2.1 + kc ∧
                  AtomSep.checkRegSPAlignedPure (AtomSep.MachineRegs.ofState s) rn = true ∧
                  sz.isAligned ea0 = true⌝ ∗ ⌜bs.length = sz.bytes⌝ ∗
                ((arm64ModeCtx .erased ∗ (arm64L0MachineOpt useTpidr).ditCtx .erased ∗
                  arm64DecodedAt pc (.atomicRmw op sz acq rel rs rn rt) ∗
                  arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes .erased tr ∗ AtomSep.ptsTo ea0 .full bs) ∗
                  (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                    (AtomSep.ptsTo ea0 .full newBs -∗
                      wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit extOps
                        (Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pPre ++ env)) k)))) (by sep_perm)) ?_
              refine AtomSep.pure_sepConj_elim_left fun ⟨hLenPre, hSpAl, hAl⟩ =>
                AtomSep.pure_sepConj_elim_left fun hLenBs => ?_
              let rb' := (AtomSep.MachineRegs.ofState s).writeReg (ldxrRegWidth sz) rt rawVal
              have hAlAtm : AtomSep.checkAtomicAligned (.atomicRmw op sz acq rel rs rn rt)
                  (AtomSep.MachineRegs.ofState s) = true := by
                dsimp only [AtomSep.checkAtomicAligned]
                exact Bool.and_eq_true_iff.mpr ⟨hSpAl, hAl⟩
              have hFin : AtomSep.evalMemRmwFinish? pc (.atomicRmw op sz acq rel rs rn rt)
                  (AtomSep.MachineRegs.ofState s) bs = some (newBs, pc + 4#64, rb') := by
                cases sz <;> rfl
              have hStep := arm64_step_rmw_erased_wp useTpidr (onExit := onExit) (pc := pc) (ea := ea0)
                (insn := .atomicRmw op sz acq rel rs rn rt) (width := sz.bytes) (s := s) (rb' := rb')
                (oldBs := bs) (newBs := newBs) (tr := tr)
                hAlAtm rfl hLenBs hFin (execInstPure_atomicRmw_dit op sz acq rel rs rn rt)
                (by intro h; cases h)
              refine AtomSep.Entails.trans ((arm64L0MachineOpt useTpidr).wpAtEffAt_frame _ hStep) ?_
              refine (arm64L0MachineOpt useTpidr).wpAtEffAt_conseq (AtomSep.Entails.refl _) (AtomSep.Entails.refl _) ?_
              change (_ ∗ _) ⊢ _
              let s' := arm64ApplyRegs rb' s
              refine AtomSep.Entails.trans (entails_of_eq (Q :=
                arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes .erased tr ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                ((AtomSep.ptsTo ea0 .full newBs -∗
                  wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit extOps
                    (Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pPre ++ env)) k) ∗
                  AtomSep.ptsTo ea0 .full newBs)) (by sep_perm)) ?_
              refine AtomSep.Entails.trans
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                        (AtomSep.Entails.trans (AtomSep.sepImp_elim (AtomSep.Entails.refl _))
                          (wpOps_loadExtOps .erased envCtx cfg fs.ab onExit (ldxrRegWidth sz) sz false bs (pPre ++ env) k)))))) ?_
              simp only [AtomSep.sepExists_sepConj_right]
              refine AtomSep.sepExists_elim fun pExt => ?_
              refine AtomSep.Entails.trans (entails_of_eq (Q :=
                ⌜pExt.length = extOps.length ∧
                  envGet (pExt ++ Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pPre ++ env)) 0 =
                    .int .w64 (match ldxrRegWidth sz with | .W64 => rawVal | .W32 => (rawVal.truncate 32).zeroExtend 64)⌝ ∗
                (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes .erased tr ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                  k (pExt ++ Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pPre ++ env)))) (by sep_perm)) ?_
              refine AtomSep.pure_sepConj_elim_left fun ⟨hLenExt, hRes0⟩ => ?_
              let env' := pExt ++ Val.decodeLE (arm64MemWidthToMemW sz) bs :: (pPre ++ env)
              have hShiftLen : (pExt ++ [Val.decodeLE (arm64MemWidthToMemW sz) bs] ++ pPre).length = totalShift := by
                simp only [List.length_append, List.length_singleton, hLenExt, hLenPre, totalShift]; omega
              have hMatchShift : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                  (LocMap.shift st.locMap totalShift) env' s := by
                letI : DecidableEq Arm64Loc := arm64LocDecEq
                rw [show env' = (pExt ++ [Val.decodeLE (arm64MemWidthToMemW sz) bs] ++ pPre) ++ env by
                  simp [env', List.append_assoc], ← hShiftLen]
                exact LocMap.envMatches_shift hMatch
              have hGprRes := checkGprWriteUpdate_sound useTpidr cc { fs with spOffset := st.spOffset } st
                (ldxrRegWidth sz) rt (LocMap.shift st.locMap totalShift) lm1 0 env' s rawVal hGpr hMatchShift hRes0
              dsimp only at hGprRes
              refine AtomSep.Entails.trans
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (entails_of_eq hGprRes.2.2.2.1.symm)
                      (AtomSep.sepConj_mono (entails_of_eq hGprRes.2.2.2.2.symm)
                        (AtomSep.Entails.refl _))))) ?_
              exact arm64_step_post_intro_opt useTpidr .erased cfg cc fs { st with locMap := lm1 }
                s' env' tr k hGprRes.1 (by rw [hGprRes.2.1, hSp]) (by rw [hGprRes.2.2.1, hTls])
private theorem checkLdxrInsn_sound
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (sz : MemWidth) (acq : Bool) (rn rt : Reg)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkLdxrInsn cc sz acq rn rt st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.ldxr sz acq rn rt) st st' ops :=
  checkLoadAtmInsn_sound useTpidr lm ctx cc pc (.ldxr sz acq rn rt) sz acq rn rt st st' ops
    (fun _ => rfl) (by intro h; cases h) rfl
    (fun ea u _ hAl hSpU hEaU hCanSz => by
      simp only [instEffectsBase, hSpU, hEaU, hAl, hCanSz,
        Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte])
    hChk

private theorem checkLdarInsn_sound
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (sz : MemWidth) (rn rt : Reg)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkLdarInsn cc sz rn rt st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.ldarStlr sz true rn rt) st st' ops :=
  checkLoadAtmInsn_sound useTpidr lm ctx cc pc (.ldarStlr sz true rn rt) sz true rn rt st st' ops
    (fun u => by cases sz <;> rfl) (by intro h; cases h) rfl
    (fun ea u _ hAl hSpU hEaU hCanSz => by
      simp only [instEffectsBase, hSpU, hEaU, hAl, hCanSz,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte])
    hChk

private theorem checkAdrInsn_sound
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (page : Bool) (rd : Reg) (offset : BitVec 64)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkAdrInsn cc pc page rd offset st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.adr page rd offset) st st' ops := by
  let target : BitVec 64 := (if page then pc &&& 0xfffffffffffff000#64 else pc) + offset
  have hEvalStep : ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
      (s : _root_.Arm64.State) (k : List Val → AtomSep.SepProp)
      (lm1 : LocMap Arm64Loc) (nShift : Nat) (valVar : VarId),
      checkGprWriteUpdate cc st rd (LocMap.shift st.locMap nShift) valVar = some lm1 →
      @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s →
      s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp →
      s.tpidrEl0 = cfg.tlsBase →
      (wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k ⊢
        ∃ₛ pushed : List Val, ⌜pushed.length = nShift ∧ envGet (pushed ++ env) valVar = .int .w64 target⌝ ∗
          k (pushed ++ env)) →
      (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.adr page rd offset) ∗
        arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
        PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
            lm1 st.savedMap st.retState env' tr' s' ∗ k env') := by
    intro envCtx cfg onExit fs env tr s k lm1 nShift valVar hGpr hMatch hSp hTls hOpsWp
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
        (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
          (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
            (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hOpsWp))))))) ?_
    simp only [AtomSep.sepExists_sepConj_right]
    refine AtomSep.sepExists_elim fun pushed => ?_
    refine AtomSep.Entails.trans (by
      have hEq :
          (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.adr page rd offset) ∗
            arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
            PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
            retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
            (⌜pushed.length = nShift ∧ envGet (pushed ++ env) valVar = .int .w64 target⌝ ∗ k (pushed ++ env))) =
          (⌜pushed.length = nShift ∧ envGet (pushed ++ env) valVar = .int .w64 target⌝ ∗
            ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.adr page rd offset) ∗
              arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr) ∗
              (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗ k (pushed ++ env)))) := by sep_perm
      rw [hEq]; exact AtomSep.Entails.refl _) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨hLenP, hValP⟩ => ?_
    let rb' := (AtomSep.MachineRegs.ofState s).writeReg .W64 rd target
    have hEval : AtomSep.evalPureInstr? pc (.adr page rd offset) (AtomSep.MachineRegs.ofState s) =
        some (pc + 4#64, rb') := rfl
    have hStep := arm64_step_pure_wp_opt useTpidr lm (onExit := onExit) (pc := pc) (nextPc := pc + 4#64)
      (insn := .adr page rd offset) (s := s) (rb' := rb') (tr := tr) hEval rfl (fun _ => by cases page <;> rfl)
    refine AtomSep.Entails.trans ((arm64L0MachineOpt useTpidr).wpAtEffAt_frame _ hStep) ?_
    refine (arm64L0MachineOpt useTpidr).wpAtEffAt_conseq (AtomSep.Entails.refl _) (AtomSep.Entails.refl _) ?_
    have hMatchShift : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        (LocMap.shift st.locMap nShift) (pushed ++ env) s := by
      letI : DecidableEq Arm64Loc := arm64LocDecEq
      rw [← hLenP]; exact LocMap.envMatches_shift hMatch
    have hGprRes := checkGprWriteUpdate_sound useTpidr cc { fs with spOffset := st.spOffset } st
      .W64 rd (LocMap.shift st.locMap nShift) lm1 valVar (pushed ++ env) s target hGpr hMatchShift hValP
    dsimp only at hGprRes
    let s' := arm64ApplyRegs rb' s
    have hFinish :
        ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc])) ∗
          (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
            retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗ k (pushed ++ env))) ⊢
        (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc]) ∗
          PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s' ∗
          retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s' ∗ k (pushed ++ env)) := by
      have hEq :
          ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc])) ∗
            (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
              retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗ k (pushed ++ env))) =
          (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc]) ∗
            PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
            retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗ k (pushed ++ env)) := by sep_perm
      rw [hEq]
      exact AtomSep.sepConj_mono (AtomSep.Entails.refl _)
        (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
          (AtomSep.sepConj_mono (hGprRes.2.2.2.1.symm ▸ AtomSep.Entails.refl _)
            (AtomSep.sepConj_mono (hGprRes.2.2.2.2.symm ▸ AtomSep.Entails.refl _)
              (AtomSep.Entails.refl _))))
    refine AtomSep.Entails.trans hFinish ?_
    exact arm64_step_post_intro_opt useTpidr lm cfg cc fs { st with locMap := lm1 } s' (pushed ++ env) (tr ++ [.pc pc]) k
      hGprRes.1 (by rw [hGprRes.2.1, hSp]) (by rw [hGprRes.2.2.1, hTls])
  dsimp only [checkAdrInsn] at hChk
  split at hChk
  · rename_i c
    cases hC : (c == target)
    · rw [hC] at hChk; simp at hChk
    · rw [hC] at hChk; simp only [↓reduceIte] at hChk
      have hCT : c = target := by simpa using hC
      subst hCT
      rcases hGpr : checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 1) 0 with _ | lm1
      · rw [hGpr] at hChk; cases hChk
      · rw [hGpr] at hChk; simp only [Option.some.injEq] at hChk; subst hChk
        refine arm64_insnSimOk_intro_opt useTpidr lm ctx cc pc (pc + 4#64) (.adr page rd offset) st _ _
          fun envCtx cfg onExit fs env tr s k hMatch hSp hTls =>
            hEvalStep envCtx cfg onExit fs env tr s k lm1 1 0 hGpr hMatch hSp hTls (by
              simp only [wpOps, wpOp, evalCorePureOp]
              exact sep_exists_pushed [.int .w64 target] ⟨rfl, rfl⟩)
  · rename_i sym addend c
    cases hC : (c == target)
    · rw [hC] at hChk; simp at hChk
    · rw [hC] at hChk; simp only [↓reduceIte] at hChk
      have hCT : c = target := by simpa using hC
      subst hCT
      rcases hGpr : checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 3) 2 with _ | lm1
      · rw [hGpr] at hChk; cases hChk
      · rw [hGpr] at hChk; simp only [Option.some.injEq] at hChk; subst hChk
        refine arm64_insnSimOk_intro_opt useTpidr lm ctx cc pc (pc + 4#64) (.adr page rd offset) st _ _
          fun envCtx cfg onExit fs env tr s k hMatch hSp hTls =>
            hEvalStep envCtx cfg onExit fs env tr s k lm1 3 2 hGpr hMatch hSp hTls (by
              simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map_cons, List.map_nil,
                envGet_zero, envGet_succ, argAt, Val.asInt, Val.asBool, evalCmpPred,
                List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                ↓reduceDIte]
              refine AtomSep.pure_sepConj_elim_left fun hEqSym => ?_
              have hSymT : envCtx.symAddr sym + intToBv64 addend = target := by
                simpa [arm64V4Arch, intToBv64] using hEqSym
              exact sep_exists_pushed
                [.bool (envCtx.symAddr sym + BitVec.ofInt 64 addend == target),
                 .int .w64 target,
                 .int .w64 (envCtx.symAddr sym + BitVec.ofInt 64 addend)]
                ⟨rfl, by simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; rw [← intToBv64, hSymT]⟩)
  · cases hChk

public section

/-- Parameterized master soundness theorem for `checkArm64MemInsn` over
    `arm64L0MachineOpt useTpidr` (both `.erased` and `.traced` leak modes), covering memory,
    stack-frame, atomic (`LDXR*`/`LDAXR*`, `LDAR*`/`STLR*`, `STXR*`/`STLXR*`, `CAS*`,
    `SWP*`/`LD<op>*`), and PC-relative instructions (`0 sorry`, `0 bv_decide`). -/
public theorem checkArm64MemInsn_soundOpt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr) (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64MemInsn lm cc pc insn st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) insn st st' ops := by
  cases insn with
  | ldr w sz signed rt addr => exact checkLdrInsn_sound useTpidr lm ctx cc pc w sz signed rt addr st st' ops hChk
  | str sz rt addr => exact checkStrInsn_sound useTpidr lm ctx cc pc sz rt addr st st' ops hChk
  | ldp w signed rt1 rt2 addr => exact checkLdp32Insn_sound useTpidr lm ctx cc pc w signed rt1 rt2 addr st st' ops hChk
  | stp w rt1 rt2 addr =>
      cases w with
      | W32 => exact checkStp32Insn_sound useTpidr lm ctx cc pc rt1 rt2 addr st st' ops hChk
      | W64 => simp [checkArm64MemInsn] at hChk
  | addSubImm w op rd rn imm12 shift12 =>
      cases w with
      | W32 => simp [checkArm64MemInsn] at hChk
      | W64 =>
          cases rd with
          | gpr _ | xzr => simp [checkArm64MemInsn] at hChk
          | sp =>
              cases rn with
              | gpr _ | xzr => simp [checkArm64MemInsn] at hChk
              | sp => exact checkSpAdjustInsn_sound useTpidr lm ctx cc pc op imm12 shift12 st st' ops hChk
  | ldxr sz acq rn rt => exact checkLdxrInsn_sound useTpidr lm ctx cc pc sz acq rn rt st st' ops hChk
  | ldarStlr sz isLoad rn rt =>
      cases isLoad with
      | true => exact checkLdarInsn_sound useTpidr lm ctx cc pc sz rn rt st st' ops hChk
      | false => exact checkStlrInsn_sound useTpidr lm ctx cc pc sz rn rt st st' ops hChk
  | stxr sz rel rs rn rt =>
      exact checkArm64StxrInsn_eff_soundOpt useTpidr lm ctx cc pc (.stxr sz rel rs rn rt) st st' ops hChk
  | cas sz acq rel rs rn rt =>
      exact checkCasInsn_sound useTpidr lm ctx cc pc sz acq rel rs rn rt st st' ops hChk
  | atomicRmw op sz acq rel rs rn rt =>
      exact checkAtomicRmwInsn_sound useTpidr lm ctx cc pc op sz acq rel rs rn rt st st' ops hChk
  | adr page rd offset => exact checkAdrInsn_sound useTpidr lm ctx cc pc page rd offset st st' ops hChk
  | _ => simp [checkArm64MemInsn] at hChk

/-- Master soundness theorem for `checkArm64MemInsn`: every accepted memory, stack-frame,
    load-exclusive, or PC-relative AArch64 instruction simulates its L1 `ops` sequence in both
    `.erased` and `.traced` leak modes (`0 sorry`, `0 bv_decide`). -/
public theorem checkArm64MemInsn_sound
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr) (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64MemInsn lm cc pc insn st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) insn st st' ops :=
  checkArm64MemInsn_soundOpt true lm ctx cc pc insn st st' ops hChk

end

/-! ## 7. Fused `ADRP + ADD` Symbol Addressing & Store-Exclusive (`STXR` / `STLXR`) -/

public section

/-- Fused 2-instruction `ADRP Xd1, #immPage` + `ADD Xd2, Xd1, #imm12` checker lowering directly
    to `[.pure (.symAddr sym addend) [], .pure (.const .w64 concreteAddr) [],
         .pure (.cmp .eq .w64) [1, 0], .assert 0]`.
    The equality assertion makes soundness hold universally for every `Arm64EnvCtx` (without an
    external relocation hypothesis). Requires `rd1` to be a clobberable general-purpose register
    (kills `rd1` when `rd1 ≠ rd2`) and `rd2` to be a clobberable GPR or `XZR`. -/
@[expose] public def checkArm64AdrpAddPair
    (cc : CallConv Arm64Loc) (pc : BitVec 64)
    (insn1 insn2 : _root_.Arm64.Instr)
    (st : Arm64StepState) (ops : List Op) : Option Arm64StepState :=
  match insn1, insn2 with
  | .adr true rd1 immPage, .addSubImm .W64 .ADD rd2 rn2 imm12 false =>
      if rd1 == rn2 then
        match arm64GprLoc? rd1 with
        | none => none
        | some loc1 =>
            if !canClobberLoc cc st loc1 then none
            else
              let concreteAddr : BitVec 64 :=
                (pc &&& 0xfffffffffffff000#64) + immPage + imm12.zeroExtend 64
              match ops with
              | [ .pure (.symAddr _ _) [],
                  .pure (.const .w64 c) [],
                  .pure (.cmp .eq .w64) [1, 0],
                  .assert 0 ] =>
                  if c == concreteAddr then
                    let lmKill := @LocMap.kill Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 3) loc1
                    match checkGprWriteUpdate cc st rd2 lmKill 2 with
                    | some lm' => some { st with locMap := lm' }
                    | none => none
                  else none
              | _ => none
      else none
  | _, _ => none

/-- Zero-assert fused 2-instruction `ADRP Xd1, #immPage` + `ADD Xd2, Xd1, #imm12` checker
    lowering directly to `[.pure (.symAddr sym addend) []]`. Returns `(sym, addend, st')` for
    discharging under an external relocation equality
    `envCtx.symAddr sym + intToBv64 addend = (pc &&& 0xfffffffffffff000#64) + immPage + imm12.zeroExtend 64`. -/
@[expose] public def checkArm64AdrpAddPairReloc
    (cc : CallConv Arm64Loc)
    (insn1 insn2 : _root_.Arm64.Instr)
    (st : Arm64StepState) (ops : List Op) : Option (SymId × Int × Arm64StepState) :=
  match insn1, insn2 with
  | .adr true rd1 _, .addSubImm .W64 .ADD rd2 rn2 _ false =>
      if rd1 == rn2 then
        match arm64GprLoc? rd1 with
        | none => none
        | some loc1 =>
            if !canClobberLoc cc st loc1 then none
            else
              match ops with
              | [.pure (.symAddr sym addend) []] =>
                  let lmKill := @LocMap.kill Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) loc1
                  match checkGprWriteUpdate cc st rd2 lmKill 0 with
                  | some lm' => some (sym, addend, { st with locMap := lm' })
                  | none => none
              | _ => none
      else none
  | _, _ => none

end

private theorem readReg64_writeReg64_of_gprLoc
    (rb : AtomSep.MachineRegs) (s : _root_.Arm64.State)
    (r : Reg) (loc : Arm64Loc) (v : BitVec 64)
    (hr : arm64GprLoc? r = some loc) :
    (rb.writeReg64 r v).readReg64 r = v := by
  have h1 : Arm64Loc.readMachineRegs (rb.writeReg .W64 r v) loc = .int .w64 v := by
    rw [readMachineRegs_writeReg_gpr rb .W64 r v loc hr loc]
    simp only [↓reduceIte]
  have hW64 : rb.writeReg64 r v = rb.writeReg .W64 r v := by
    cases r with
    | sp | xzr => simp [arm64GprLoc?] at hr
    | gpr _ => rfl
  have h2 : Arm64Loc.readMachineRegs (rb.writeReg64 r v) loc =
      .int .w64 ((rb.writeReg64 r v).readReg64 r) := by
    have hLoc := readLoc_of_arm64GprLoc? hr (arm64ApplyRegs (rb.writeReg64 r v) s)
    simpa [arm64ApplyRegs_readLoc, arm64ApplyRegs_ofState] using hLoc
  rw [← hW64, h2] at h1
  injection h1 with _ hV

private theorem arm64_adrpAdd_pair_wp
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (rd1 rd2 : Reg) (loc1 : Arm64Loc)
    (immPage : BitVec 64) (imm12 : BitVec 12)
    (st : Arm64StepState) (ops : List Op)
    (nShift valVar : Nat) (lm' : LocMap Arm64Loc)
    (hLoc1 : arm64GprLoc? rd1 = some loc1)
    (hClob1 : canClobberLoc cc st loc1 = true)
    (hGpr2 : checkGprWriteUpdate cc st rd2
      (@LocMap.kill Arm64Loc arm64LocDecEq (LocMap.shift st.locMap nShift) loc1) valVar = some lm')
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State) (k : List Val → AtomSep.SepProp)
    (hOpsEval :
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k ⊢
        ∃ₛ pushed : List Val,
          ⌜pushed.length = nShift ∧
            envGet (pushed ++ env) valVar =
              .int .w64 ((pc &&& 0xfffffffffffff000#64) + immPage + imm12.zeroExtend 64)⌝ ∗
          k (pushed ++ env)) :
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      arm64ModeCtx lm ∗
      arm64DecodedAt pc (.adr true rd1 immPage) ∗
      arm64DecodedAt (pc + 4#64) (.addSubImm .W64 .ADD rd2 rd1 imm12 false) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 8#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
        ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
          lm' st.savedMap st.retState env' tr' s' ∗ k env') := by
  have hCtx := arm64_l1Ctx_elim_opt useTpidr lm ctx
  have hRel := arm64_l1StepRel_elim_opt useTpidr lm cfg cc { fs with spOffset := st.spOffset }
    st.locMap st.savedMap st.retState env tr s
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono hCtx
      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
        (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
          (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
            (AtomSep.sepConj_mono hRel hOpsEval))))) ?_
  simp only [AtomSep.sepExists_sepConj_right]
  refine AtomSep.sepExists_elim fun pushed => ?_
  have hPull :
      ((AtomSep.pers ctx ∗ (arm64L0MachineOpt useTpidr).ditCtx lm) ∗
        arm64ModeCtx lm ∗
        arm64DecodedAt pc (.adr true rd1 immPage) ∗
        arm64DecodedAt (pc + 4#64) (.addSubImm .W64 .ADD rd2 rd1 imm12 false) ∗
        (⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
          s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp ∧
          s.tpidrEl0 = cfg.tlsBase⌝ ∗
          arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
          PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
          retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s) ∗
        (⌜pushed.length = nShift ∧
          envGet (pushed ++ env) valVar =
            .int .w64 ((pc &&& 0xfffffffffffff000#64) + immPage + imm12.zeroExtend 64)⌝ ∗
          k (pushed ++ env))) =
      ((⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
          s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp ∧
          s.tpidrEl0 = cfg.tlsBase⌝ ∗
        ⌜pushed.length = nShift ∧
          envGet (pushed ++ env) valVar =
            .int .w64 ((pc &&& 0xfffffffffffff000#64) + immPage + imm12.zeroExtend 64)⌝ ∗
        arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
        arm64DecodedAt pc (.adr true rd1 immPage) ∗
        arm64DecodedAt (pc + 4#64) (.addSubImm .W64 .ADD rd2 rd1 imm12 false) ∗
        arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
        PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
        k (pushed ++ env)) ∗ AtomSep.pers ctx) := by sep_perm
  refine AtomSep.Entails.trans (entails_of_eq hPull) ?_
  refine AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨hMatch, hSp, hTls⟩ => ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨hLenP, hValP⟩ => ?_
  have hPersMode : arm64ModeCtx lm ⊢ (arm64ModeCtx lm ∗ arm64ModeCtx lm) := by
    cases lm <;> exact entails_of_eq (AtomSep.pers_dup _)
  have hPersDit : (arm64L0MachineOpt useTpidr).ditCtx lm ⊢
      ((arm64L0MachineOpt useTpidr).ditCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm) := by
    cases lm <;> simp only [arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_ditCtx_traced] <;>
      exact entails_of_eq (AtomSep.pers_dup _)
  let pageBase : BitVec 64 := (pc &&& 0xfffffffffffff000#64) + immPage
  let concreteAddr : BitVec 64 := pageBase + imm12.zeroExtend 64
  let rb1 := (AtomSep.MachineRegs.ofState s).writeReg64 rd1 pageBase
  let s1 := arm64ApplyRegs rb1 s
  have hStep1 := arm64_step_pure_wp_opt useTpidr lm (onExit := onExit) (pc := pc) (nextPc := pc + 4#64)
    (insn := .adr true rd1 immPage) (s := s) (rb' := rb1) (tr := tr)
    rfl rfl (fun _ => rfl)
  have hRd1Read : rb1.readReg64 rd1 = pageBase :=
    readReg64_writeReg64_of_gprLoc (AtomSep.MachineRegs.ofState s) s rd1 loc1 pageBase hLoc1
  have hS1Of : AtomSep.MachineRegs.ofState s1 = rb1 := arm64ApplyRegs_ofState rb1 s
  have hRd2NotSp : rd2 ≠ .sp := by intro h; subst h; simp [checkGprWriteUpdate] at hGpr2
  let rb2 := rb1.writeReg64 rd2 concreteAddr
  have hEval2 : AtomSep.evalPureInstr? (pc + 4#64) (.addSubImm .W64 .ADD rd2 rd1 imm12 false)
      (AtomSep.MachineRegs.ofState s1) = some (pc + 8#64, rb2) := by
    rw [hS1Of]
    dsimp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hReadW64 : rb1.readReg .W64 rd1 = pageBase := hRd1Read
    have hWriteW64 : rb1.writeReg .W64 rd2 concreteAddr = rb2 := by
      cases rd2 with
      | sp => exact (hRd2NotSp rfl).elim
      | gpr _ | xzr => rfl
    rw [hReadW64, hWriteW64, show (pc + 4#64) + 4#64 = pc + 8#64 by bv_omega]
  have hStep2 := arm64_step_pure_wp_opt useTpidr lm (onExit := onExit) (pc := pc + 4#64) (nextPc := pc + 8#64)
    (insn := .addSubImm .W64 .ADD rd2 rd1 imm12 false) (s := s1) (rb' := rb2) (tr := tr ++ [.pc pc])
    hEval2 rfl (fun _ => rfl)
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono hPersMode
      (AtomSep.sepConj_mono hPersDit (AtomSep.Entails.refl _))) ?_
  have hPre1 :
      ((arm64ModeCtx lm ∗ arm64ModeCtx lm) ∗
        ((arm64L0MachineOpt useTpidr).ditCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm) ∗
        arm64DecodedAt pc (.adr true rd1 immPage) ∗
        arm64DecodedAt (pc + 4#64) (.addSubImm .W64 .ADD rd2 rd1 imm12 false) ∗
        arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
        PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
        k (pushed ++ env)) =
      ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.adr true rd1 immPage) ∗
        arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr) ∗
        (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
          arm64DecodedAt (pc + 4#64) (.addSubImm .W64 .ADD rd2 rd1 imm12 false) ∗
          PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
          retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
          k (pushed ++ env))) := by sep_perm
  refine AtomSep.Entails.trans (entails_of_eq hPre1) ?_
  refine (arm64L0MachineOpt useTpidr).wpAtEffAt_bind ((arm64L0MachineOpt useTpidr).wpAtEffAt_frame _ hStep1) ?_
  have hPre2 :
      ((arm64StateOwnOpt useTpidr s1 ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc])) ∗
        (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
          arm64DecodedAt (pc + 4#64) (.addSubImm .W64 .ADD rd2 rd1 imm12 false) ∗
          PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
          retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
          k (pushed ++ env))) =
      ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
        arm64DecodedAt (pc + 4#64) (.addSubImm .W64 .ADD rd2 rd1 imm12 false) ∗
        arm64StateOwnOpt useTpidr s1 ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc])) ∗
        (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
          retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
          k (pushed ++ env))) := by sep_perm
  refine AtomSep.Entails.trans (entails_of_eq hPre2) ?_
  refine AtomSep.Entails.trans ((arm64L0MachineOpt useTpidr).wpAtEffAt_frame _ hStep2) ?_
  refine (arm64L0MachineOpt useTpidr).wpAtEffAt_conseq (AtomSep.Entails.refl _) (AtomSep.Entails.refl _) ?_
  have hRd1NotSp : rd1 ≠ .sp := by intro h; subst h; simp [arm64GprLoc?] at hLoc1
  have hW64_1 : rb1 = (AtomSep.MachineRegs.ofState s).writeReg .W64 rd1 pageBase := by
    cases rd1 with
    | sp | xzr => simp [arm64GprLoc?] at hLoc1
    | gpr _ => rfl
  have hLoc1NeSp : loc1 ≠ .sp := by
    cases rd1 with
    | sp | xzr => simp [arm64GprLoc?] at hLoc1
    | gpr idx =>
        simp only [arm64GprLoc?] at hLoc1; split at hLoc1
        · cases hLoc1; intro h; cases h
        · cases hLoc1
  rcases canClobberLoc_split hClob1 with ⟨hNotIn1, hRetD1⟩
  have hMatchShift : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (LocMap.shift st.locMap nShift) (pushed ++ env) s := by
    letI : DecidableEq Arm64Loc := arm64LocDecEq
    rw [← hLenP]; exact LocMap.envMatches_shift hMatch
  have hMatch1 : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (@LocMap.kill Arm64Loc arm64LocDecEq (LocMap.shift st.locMap nShift) loc1) (pushed ++ env) s1 := by
    letI : DecidableEq Arm64Loc := arm64LocDecEq
    intro l v hlk
    by_cases hl : l = loc1
    · subst l; simp [LocMap.lookup_kill_self] at hlk
    · rw [LocMap.lookup_kill_ne _ hl] at hlk
      dsimp only [s1]
      rw [hW64_1, arm64ApplyRegs_readLoc, readMachineRegs_writeReg_gpr _ .W64 rd1 pageBase loc1 hLoc1 l]
      simp only [hl, ↓reduceIte, Arm64Loc.readMachineRegs_ofState]
      exact hMatchShift l v hlk
  have hSp1 : s1.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp := by
    have hSpLoc := arm64ApplyRegs_readLoc ((AtomSep.MachineRegs.ofState s).writeReg .W64 rd1 pageBase) s .sp
    rw [readMachineRegs_writeReg_gpr _ .W64 rd1 pageBase loc1 hLoc1 .sp] at hSpLoc
    simp only [hLoc1NeSp.symm, ↓reduceIte, Arm64Loc.readMachineRegs_ofState] at hSpLoc
    have hEqSp : s1.sp = s.sp := by
      dsimp only [s1]; rw [hW64_1]
      simpa [Arm64Loc.readLoc] using hSpLoc
    rw [hEqSp]; exact hSp
  have hPm1 : PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s1 =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s := by
    dsimp only [s1]; rw [hW64_1]
    exact preservedMap_interp_writeReg_eq useTpidr _ _ s .W64 rd1 pageBase (fun l hl => by
      rw [hLoc1] at hl; cases hl; exact hNotIn1) hRd1NotSp
  have hRet1 : retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s1 =
      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s := by
    dsimp only [s1]; rw [hW64_1]
    exact retAddrRes_writeReg_eq useTpidr cc _ _ s .W64 rd1 pageBase (fun l hl => by
      rw [hLoc1] at hl; cases hl; exact hRetD1) hRd1NotSp
  have hGpr2Res := checkGprWriteUpdate_sound useTpidr cc { fs with spOffset := st.spOffset } st .W64 rd2
    (@LocMap.kill Arm64Loc arm64LocDecEq (LocMap.shift st.locMap nShift) loc1) lm' valVar
    (pushed ++ env) s1 concreteAddr hGpr2 hMatch1 hValP
  dsimp only at hGpr2Res
  have hRd2NotSp : rd2 ≠ .sp := by intro h; subst h; simp [checkGprWriteUpdate] at hGpr2
  have hRb2Eq : rb2 = (AtomSep.MachineRegs.ofState s1).writeReg .W64 rd2 concreteAddr := by
    rw [hS1Of]
    cases rd2 with
    | sp => exact (hRd2NotSp rfl).elim
    | gpr _ | xzr => rfl
  let s2 := arm64ApplyRegs rb2 s1
  have hS2Eq : s2 = arm64ApplyRegs ((AtomSep.MachineRegs.ofState s1).writeReg .W64 rd2 concreteAddr) s1 := by
    dsimp only [s2]; rw [hRb2Eq]
  have hPmEq : PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s2 := by
    rw [hS2Eq]; exact (hGpr2Res.2.2.2.1.trans hPm1).symm
  have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s =
      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s2 := by
    rw [hS2Eq]; exact (hGpr2Res.2.2.2.2.trans hRet1).symm
  have hFinish :
      ((arm64StateOwnOpt useTpidr s2 ∗ (arm64L0MachineOpt useTpidr).leakRes lm ((tr ++ [.pc pc]) ++ [.pc (pc + 4#64)])) ∗
        (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
          retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
          k (pushed ++ env))) ⊢
      (arm64StateOwnOpt useTpidr s2 ∗ (arm64L0MachineOpt useTpidr).leakRes lm ((tr ++ [.pc pc]) ++ [.pc (pc + 4#64)]) ∗
        PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s2 ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s2 ∗
        k (pushed ++ env)) := by
    refine AtomSep.Entails.trans
      (entails_of_eq (P :=
        ((arm64StateOwnOpt useTpidr s2 ∗ (arm64L0MachineOpt useTpidr).leakRes lm ((tr ++ [.pc pc]) ++ [.pc (pc + 4#64)])) ∗
          (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
            retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
            k (pushed ++ env))))
        (Q :=
        (arm64StateOwnOpt useTpidr s2 ∗ (arm64L0MachineOpt useTpidr).leakRes lm ((tr ++ [.pc pc]) ++ [.pc (pc + 4#64)]) ∗
          PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
          retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
          k (pushed ++ env))) (by sep_perm)) ?_
    exact AtomSep.sepConj_mono (AtomSep.Entails.refl _)
      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
        (AtomSep.sepConj_mono (entails_of_eq hPmEq)
          (AtomSep.sepConj_mono (entails_of_eq hRetEq) (AtomSep.Entails.refl _))))
  refine AtomSep.Entails.trans hFinish ?_
  exact arm64_step_post_intro_opt useTpidr lm cfg cc fs { st with locMap := lm' } s2 (pushed ++ env)
    ((tr ++ [.pc pc]) ++ [.pc (pc + 4#64)]) k
    (hS2Eq.symm ▸ hGpr2Res.1)
    (by rw [hS2Eq]; exact hGpr2Res.2.1.trans hSp1)
    (by rw [hS2Eq]; exact hGpr2Res.2.2.1.trans ((arm64ApplyRegs_tpidr rb1 s).trans hTls))

public section

/-- Parameterized soundness of the guarded fused 2-instruction `ADRP` + `ADD` → `CorePureOp.symAddr`
    rule (`checkArm64AdrpAddPair`) over `arm64L0MachineOpt useTpidr`. -/
public theorem checkArm64AdrpAddPair_soundOpt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn1 insn2 : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64AdrpAddPair cc pc insn1 insn2 st ops = some st') :
    ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
      (fs : FrameState Arm64Loc)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (env : List Val) (tr : List (AsmCore.Effect RegWidth))
      (s : _root_.Arm64.State) (k : List Val → AtomSep.SepProp),
      (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
        arm64ModeCtx lm ∗
        arm64DecodedAt pc insn1 ∗
        arm64DecodedAt (pc + 4#64) insn2 ∗
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
          st.locMap st.savedMap st.retState env tr s ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 8#64)
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
          ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗ k env') := by
  dsimp only [checkArm64AdrpAddPair] at hChk
  split at hChk
  · rename_i rd1 immPage rd2 rn2 imm12
    cases hEqR : (rd1 == rn2)
    · rw [hEqR] at hChk; simp at hChk
    · rw [hEqR] at hChk; simp only [↓reduceIte] at hChk
      have hRn : rd1 = rn2 := by
        cases rd1 <;> cases rn2 <;>
          first | rfl | cases hEqR | (congr 1; exact beq_iff_eq.mp hEqR)
      subst hRn
      rcases hLoc1 : arm64GprLoc? rd1 with _ | loc1
      · rw [hLoc1] at hChk; cases hChk
      · rw [hLoc1] at hChk; dsimp only at hChk
        cases hClob : canClobberLoc cc st loc1
        · rw [hClob] at hChk; simp at hChk
        · rw [hClob] at hChk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
          let concreteAddr : BitVec 64 :=
            (pc &&& 0xfffffffffffff000#64) + immPage + imm12.zeroExtend 64
          split at hChk
          · rename_i sym addend c
            cases hC : (c == concreteAddr)
            · rw [hC] at hChk; simp at hChk
            · rw [hC] at hChk; simp only [↓reduceIte] at hChk
              have hCT : c = concreteAddr := by simpa using hC
              subst hCT
              rcases hGpr : checkGprWriteUpdate cc st rd2
                  (@LocMap.kill Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 3) loc1) 2 with _ | lm'
              · rw [hGpr] at hChk; cases hChk
              · rw [hGpr] at hChk; simp only [Option.some.injEq] at hChk; subst hChk
                intro envCtx cfg fs onExit env tr s k
                exact arm64_adrpAdd_pair_wp useTpidr lm ctx cc pc rd1 rd2 loc1 immPage imm12 st _ 3 2 lm'
                  hLoc1 hClob hGpr envCtx cfg fs onExit env tr s k (by
                    simp only [wpOps, wpOp, evalCorePureOp, envGetList, List.map_cons, List.map_nil,
                      envGet_zero, envGet_succ, argAt, Val.asInt, Val.asBool, evalCmpPred,
                      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                      ↓reduceDIte]
                    refine AtomSep.pure_sepConj_elim_left fun hEqSym => ?_
                    have hSymT : envCtx.symAddr sym + intToBv64 addend = concreteAddr := by
                      simpa [arm64V4Arch, intToBv64] using hEqSym
                    exact sep_exists_pushed
                      [.bool (envCtx.symAddr sym + BitVec.ofInt 64 addend == concreteAddr),
                       .int .w64 concreteAddr,
                       .int .w64 (envCtx.symAddr sym + BitVec.ofInt 64 addend)]
                      ⟨rfl, by simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
                                 Option.getD_some]; rw [← intToBv64, hSymT]⟩)
          · cases hChk
  · cases hChk

/-- Soundness of the guarded fused 2-instruction `ADRP` + `ADD` → `CorePureOp.symAddr` rule
    (`checkArm64AdrpAddPair`): holds universally for every `Arm64EnvCtx` in both `.erased` and
    `.traced` leak modes (`0 sorry`, `0 bv_decide`). -/
public theorem checkArm64AdrpAddPair_sound
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn1 insn2 : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64AdrpAddPair cc pc insn1 insn2 st ops = some st') :
    ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
      (fs : FrameState Arm64Loc)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (env : List Val) (tr : List (AsmCore.Effect RegWidth))
      (s : _root_.Arm64.State) (k : List Val → AtomSep.SepProp),
      (l1Ctx arm64L0Machine lm ctx ∗
        arm64ModeCtx lm ∗
        arm64DecodedAt pc insn1 ∗
        arm64DecodedAt (pc + 4#64) insn2 ∗
        L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st.spOffset }
          st.locMap st.savedMap st.retState env tr s ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
      arm64L0Machine.wpAtEffAt onExit pc (pc + 8#64)
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
          ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗ k env') :=
  checkArm64AdrpAddPair_soundOpt true lm ctx cc pc insn1 insn2 st st' ops hChk

/-- Parameterized soundness of the zero-assert fused 2-instruction `ADRP` + `ADD` →
    `[.pure (.symAddr sym addend) []]` rule (`checkArm64AdrpAddPairReloc`) over
    `arm64L0MachineOpt useTpidr`. -/
public theorem checkArm64AdrpAddPairReloc_soundOpt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn1 insn2 : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (ops : List Op) (sym : SymId) (addend : Int)
    (hChk : checkArm64AdrpAddPairReloc cc insn1 insn2 st ops = some (sym, addend, st')) :
    ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
      (fs : FrameState Arm64Loc)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (env : List Val) (tr : List (AsmCore.Effect RegWidth))
      (s : _root_.Arm64.State) (k : List Val → AtomSep.SepProp),
      (∀ rd1 immPage rd2 rn2 imm12,
        insn1 = .adr true rd1 immPage →
        insn2 = .addSubImm .W64 .ADD rd2 rn2 imm12 false →
        envCtx.symAddr sym + intToBv64 addend =
          (pc &&& 0xfffffffffffff000#64) + immPage + imm12.zeroExtend 64) →
      (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
        arm64ModeCtx lm ∗
        arm64DecodedAt pc insn1 ∗
        arm64DecodedAt (pc + 4#64) insn2 ∗
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
          st.locMap st.savedMap st.retState env tr s ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 8#64)
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
          ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗ k env') := by
  dsimp only [checkArm64AdrpAddPairReloc] at hChk
  split at hChk
  · rename_i rd1 immPage rd2 rn2 imm12
    cases hEqR : (rd1 == rn2)
    · rw [hEqR] at hChk; simp at hChk
    · rw [hEqR] at hChk; simp only [↓reduceIte] at hChk
      have hRn : rd1 = rn2 := by
        cases rd1 <;> cases rn2 <;>
          first | rfl | cases hEqR | (congr 1; exact beq_iff_eq.mp hEqR)
      subst hRn
      rcases hLoc1 : arm64GprLoc? rd1 with _ | loc1
      · rw [hLoc1] at hChk; cases hChk
      · rw [hLoc1] at hChk; dsimp only at hChk
        cases hClob : canClobberLoc cc st loc1
        · rw [hClob] at hChk; simp at hChk
        · rw [hClob] at hChk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
          split at hChk
          · rename_i sym0 addend0
            rcases hGpr : checkGprWriteUpdate cc st rd2
                (@LocMap.kill Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) loc1) 0 with _ | lm'
            · rw [hGpr] at hChk; cases hChk
            · rw [hGpr] at hChk; simp only [Option.some.injEq, Prod.mk.injEq] at hChk
              rcases hChk with ⟨rfl, rfl, rfl⟩
              intro envCtx cfg fs onExit env tr s k hReloc
              have hEqSym := hReloc rd1 immPage rd2 rd1 imm12 rfl rfl
              exact arm64_adrpAdd_pair_wp useTpidr lm ctx cc pc rd1 rd2 loc1 immPage imm12 st _ 1 0 lm'
                hLoc1 hClob hGpr envCtx cfg fs onExit env tr s k (by
                  simp only [wpOps, wpOp, evalCorePureOp]
                  exact sep_exists_pushed [.int .w64 (envCtx.symAddr sym0 + BitVec.ofInt 64 addend0)]
                    ⟨rfl, by simp only [List.cons_append, envGet_zero]; rw [← intToBv64, hEqSym]⟩)
          · cases hChk
  · cases hChk

/-- Soundness of the zero-assert fused 2-instruction `ADRP` + `ADD` → `[.pure (.symAddr sym addend) []]`
    rule (`checkArm64AdrpAddPairReloc`) under the static relocation equality
    `envCtx.symAddr sym + intToBv64 addend = (pc &&& 0xfffffffffffff000#64) + immPage + imm12.zeroExtend 64`. -/
public theorem checkArm64AdrpAddPairReloc_sound
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn1 insn2 : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (ops : List Op) (sym : SymId) (addend : Int)
    (hChk : checkArm64AdrpAddPairReloc cc insn1 insn2 st ops = some (sym, addend, st')) :
    ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
      (fs : FrameState Arm64Loc)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (env : List Val) (tr : List (AsmCore.Effect RegWidth))
      (s : _root_.Arm64.State) (k : List Val → AtomSep.SepProp),
      (∀ rd1 immPage rd2 rn2 imm12,
        insn1 = .adr true rd1 immPage →
        insn2 = .addSubImm .W64 .ADD rd2 rn2 imm12 false →
        envCtx.symAddr sym + intToBv64 addend =
          (pc &&& 0xfffffffffffff000#64) + immPage + imm12.zeroExtend 64) →
      (l1Ctx arm64L0Machine lm ctx ∗
        arm64ModeCtx lm ∗
        arm64DecodedAt pc insn1 ∗
        arm64DecodedAt (pc + 4#64) insn2 ∗
        L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st.spOffset }
          st.locMap st.savedMap st.retState env tr s ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
      arm64L0Machine.wpAtEffAt onExit pc (pc + 8#64)
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
          ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗ k env') :=
  checkArm64AdrpAddPairReloc_soundOpt true lm ctx cc pc insn1 insn2 st st' ops sym addend hChk

/-- Companion initialized-memory (`ptsTo ea .full oldBs`) effect-aware single-step hook for
    `STXR*` / `STLXR*`, mirroring `Arm64StxrEffHook` while preserving `ptsTo ea .full oldBs` on
    exclusive-store failure (`ok = false`). -/
public structure Arm64StxrPtsToEffHook (lm : LeakModel) where
  step_stxr_ptsTo_wp :
    ∀ {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
      {pc ea : BitVec 64} {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
      {s : _root_.Arm64.State} {oldBs newBs : List (BitVec 8)}
      {tr : List (AsmCore.Effect RegWidth)},
      AtomSep.checkAtomicAligned (.stxr sz rel rs rn rt) (AtomSep.MachineRegs.ofState s) = true →
      ea = (AtomSep.MachineRegs.ofState s).readReg64 rn →
      oldBs.length = sz.bytes →
      newBs = Val.encodeLE (arm64MemWidthToMemW sz) (.int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 rt)) →
      (arm64ModeCtx lm ∗ arm64L0Machine.ditCtx lm ∗
        arm64DecodedAt pc (.stxr sz rel rs rn rt) ∗
        (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits sz.bytes) ∗
        arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr ∗
        AtomSep.ptsTo ea .full oldBs) ⊢
      arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ ok : Bool, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          let statusVal : BitVec 64 := if ok then 0#64 else 1#64
          arm64StateOwn (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs statusVal) s) ∗
          arm64L0Machine.leakRes lm tr' ∗
          (if ok then AtomSep.ptsTo ea .full newBs else AtomSep.ptsTo ea .full oldBs))


/-- Hook-parameterized soundness of `checkArm64StxrInsn` on the uninitialized-memory branch
    (`ptsToUninit`), requiring ONLY `hook : Arm64StxrEffHook lm` (`0 sorry`, `0 bv_decide`). -/
public theorem checkArm64StxrInsn_uninit_sound_withHook
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr) (st st' : Arm64StepState) (ops : List Op)
    (hook : Arm64StxrEffHook lm)
    (hChk : checkArm64StxrInsn lm cc insn st ops = some st') :
    ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
      (fs : FrameState Arm64Loc)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (env : List Val) (tr : List (AsmCore.Effect RegWidth))
      (s : _root_.Arm64.State) (k : List Val → AtomSep.SepProp),
      ∀ {rel rs rn rt}, insn = .stxr .X64 rel rs rn rt →
        (l1Ctx arm64L0Machine lm ctx ∗
          arm64ModeCtx lm ∗
          arm64DecodedAt pc insn ∗
          L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st.spOffset }
            st.locMap st.savedMap st.retState env tr s ∗
          wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
            (ops.take (ops.length - 4)) env (fun envPre =>
              let ea0 := (AtomSep.MachineRegs.ofState s).readReg64 rn
              let newBs := AsmCore.leBytes64 ((AtomSep.MachineRegs.ofState s).readReg64 rt)
              LeakModel.casesOn (motive := fun _ => AtomSep.SepProp) lm AtomSep.emp (AtomSep.memCredits 8) ∗
              AtomSep.ptsToUninit ea0 8 ∗
              ∀ₛ succeeded : Bool,
                (if succeeded then AtomSep.ptsTo ea0 .full newBs else AtomSep.ptsToUninit ea0 8) -∗
                k (.int .w64 (if succeeded then 0#64 else 1#64) :: .int .w64 1#64 :: .int .w64 0#64 ::
                  .bool succeeded :: envPre))) ⊢
        arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
          (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
            ∃ₛ tr' : List (AsmCore.Effect RegWidth),
            L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st'.spOffset }
              st'.locMap st'.savedMap st'.retState env' tr' s' ∗ k env') := by
  intro envCtx cfg fs onExit env tr s k rel rs rn rt hInsn
  subst hInsn
  dsimp only [checkArm64StxrInsn] at hChk
  rcases hB : lookupRegOps st.locMap rn with _ | ⟨bOps, kb, bVar⟩
  · rw [hB] at hChk; cases hChk
  · rw [hB] at hChk; dsimp only at hChk
    let spInfo := baseSpOps rn bVar
    let alOps := natAlignAssertOps spInfo.2.2 .X64
    let ka := natAlignAssertPushed .X64
    rcases hV : lookupRegOps (LocMap.shift st.locMap (kb + spInfo.2.1 + ka)) rt with _ | ⟨vOps, kv, vVar⟩
    · rw [hV] at hChk; cases hChk
    · rw [hV] at hChk; dsimp only at hChk
      let ti := strTruncInfo .X64 (spInfo.2.2 + ka) vVar kv
      let ord : AtomOrd := if rel then .release else .relaxed
      let expected :=
        bOps ++ spInfo.1 ++ alOps ++ vOps ++ ti.1 ++
          [ .storeExcl (arm64MemWidthToMemW .X64) ord ti.2.2.2 ti.2.2.1,
            .pure (.const .w64 0#64) [],
            .pure (.const .w64 1#64) [],
            .pure (.select (.int .w64)) [2, 1, 0] ]
      cases hEq : arm64OpsEq ops expected
      · rw [hEq] at hChk; simp at hChk
      · rw [hEq] at hChk; simp only [↓reduceIte] at hChk
        have hOps : ops = expected := by simpa using hEq
        let totalShift := kb + spInfo.2.1 + ka + kv + ti.2.1 + 4
        rcases hGpr : checkGprWriteUpdate cc st rs (LocMap.shift st.locMap totalShift) 0 with _ | lm1
        · rw [hGpr] at hChk; cases hChk
        · rw [hGpr] at hChk; simp only [Option.some.injEq] at hChk; subst hChk
          have hTake : ops.take (ops.length - 4) = bOps ++ spInfo.1 ++ alOps ++ vOps := by
            rw [hOps]; dsimp only [expected, ti, strTruncInfo]
            simp only [List.append_nil, List.length_append, List.length_cons, List.length_nil]
            have hSub : (bOps.length + spInfo.1.length + alOps.length + vOps.length + 4) - 4 =
                (bOps ++ spInfo.1 ++ alOps ++ vOps).length := by simp [List.length_append]; omega
            rw [hSub, List.take_left]
          rw [hTake]
          let ea0 := (AtomSep.MachineRegs.ofState s).readReg64 rn
          let newBs := AsmCore.leBytes64 ((AtomSep.MachineRegs.ofState s).readReg64 rt)
          let kUninit : List Val → AtomSep.SepProp := fun envPre =>
            stxrMemCredits lm .X64 ∗
            AtomSep.ptsToUninit ea0 8 ∗
            ∀ₛ succeeded : Bool,
              (if succeeded then AtomSep.ptsTo ea0 .full newBs else AtomSep.ptsToUninit ea0 8) -∗
              k (.int .w64 (if succeeded then 0#64 else 1#64) :: .int .w64 1#64 :: .int .w64 0#64 ::
                .bool succeeded :: envPre)
          have hkEq :
              (fun envPre =>
                let ea0 := (AtomSep.MachineRegs.ofState s).readReg64 rn
                let newBs := AsmCore.leBytes64 ((AtomSep.MachineRegs.ofState s).readReg64 rt)
                LeakModel.casesOn (motive := fun _ => AtomSep.SepProp) lm AtomSep.emp (AtomSep.memCredits 8) ∗
                AtomSep.ptsToUninit ea0 8 ∗
                ∀ₛ succeeded : Bool,
                  (if succeeded then AtomSep.ptsTo ea0 .full newBs else AtomSep.ptsToUninit ea0 8) -∗
                  k (.int .w64 (if succeeded then 0#64 else 1#64) :: .int .w64 1#64 :: .int .w64 0#64 ::
                    .bool succeeded :: envPre)) = kUninit := by
            funext envPre; cases lm <;> rfl
          rw [hkEq]
          refine AtomSep.Entails.trans
            (AtomSep.sepConj_mono (arm64_l1Ctx_elim lm ctx)
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono
                    (arm64_l1StepRel_elim lm cfg cc { fs with spOffset := st.spOffset }
                      st.locMap st.savedMap st.retState env tr s)
                    (AtomSep.Entails.refl _))))) ?_
          have hPull0 :
              ((AtomSep.pers ctx ∗ arm64L0Machine.ditCtx lm) ∗
                arm64ModeCtx lm ∗
                arm64DecodedAt pc (.stxr .X64 rel rs rn rt) ∗
                (⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                  s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp ∧
                  s.tpidrEl0 = cfg.tlsBase⌝ ∗
                  arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr ∗
                  PreservedMap.interp arm64L0Machine { fs with spOffset := st.spOffset } st.savedMap s ∗
                  retAddrRes arm64L0Machine cc { fs with spOffset := st.spOffset } st.retState s) ∗
                wpOps arm64V4Arch lm envCtx cfg fs.ab onExit (bOps ++ spInfo.1 ++ alOps ++ vOps) env kUninit) =
              ((⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                  s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp ∧
                  s.tpidrEl0 = cfg.tlsBase⌝ ∗
                (arm64ModeCtx lm ∗ arm64L0Machine.ditCtx lm ∗ arm64DecodedAt pc (.stxr .X64 rel rs rn rt) ∗
                  arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr ∗
                  PreservedMap.interp arm64L0Machine { fs with spOffset := st.spOffset } st.savedMap s ∗
                  retAddrRes arm64L0Machine cc { fs with spOffset := st.spOffset } st.retState s ∗
                  wpOps arm64V4Arch lm envCtx cfg fs.ab onExit (bOps ++ spInfo.1 ++ alOps ++ vOps) env kUninit)) ∗
                AtomSep.pers ctx) := by sep_perm
          refine AtomSep.Entails.trans (entails_of_eq hPull0) ?_
          refine AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _) ?_
          refine AtomSep.pure_sepConj_elim_left fun ⟨hMatch, hSp, hTls⟩ => ?_
          have hPref :
              wpOps arm64V4Arch lm envCtx cfg fs.ab onExit (bOps ++ spInfo.1 ++ alOps ++ vOps) env kUninit ⊢
              ∃ₛ pPre : List Val,
                ⌜pPre.length = kb + spInfo.2.1 + ka + kv ∧
                  AtomSep.checkRegSPAlignedPure (AtomSep.MachineRegs.ofState s) rn = true ∧
                  MemWidth.X64.isAligned ea0 = true⌝ ∗
                stxrMemCredits lm .X64 ∗ AtomSep.ptsToUninit ea0 8 ∗
                ∀ₛ succeeded : Bool,
                  (if succeeded then AtomSep.ptsTo ea0 .full newBs else AtomSep.ptsToUninit ea0 8) -∗
                  k (.int .w64 (if succeeded then 0#64 else 1#64) :: .int .w64 1#64 :: .int .w64 0#64 ::
                    .bool succeeded :: (pPre ++ env)) := by
            rw [arm64_wpOps_append, arm64_wpOps_append, arm64_wpOps_append]
            refine AtomSep.Entails.trans (wpOps_lookupRegOps lm envCtx cfg fs.ab onExit st.locMap rn bOps kb bVar env s hMatch hB _) ?_
            refine AtomSep.sepExists_elim fun p1 => AtomSep.pure_sepConj_elim_left fun ⟨hL1, hV1⟩ => ?_
            refine AtomSep.Entails.trans (wpOps_baseSpOps lm envCtx cfg fs.ab onExit rn bVar (p1 ++ env) s hV1 _) ?_
            refine AtomSep.sepExists_elim fun p2 => AtomSep.pure_sepConj_elim_left fun ⟨hL2, hV2, hSpAl⟩ => ?_
            refine AtomSep.Entails.trans (wpOps_natAlignAssertOps lm envCtx cfg fs.ab onExit spInfo.2.2 .X64
              (p2 ++ (p1 ++ env)) ea0 hV2 _) ?_
            refine AtomSep.sepExists_elim fun p3 => AtomSep.pure_sepConj_elim_left fun ⟨hL3, hAl⟩ => ?_
            have hL3' : p3.length = ka := hL3
            have hMatch3 : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                (LocMap.shift st.locMap (kb + spInfo.2.1 + ka)) (p3 ++ (p2 ++ (p1 ++ env))) s := by
              letI : DecidableEq Arm64Loc := arm64LocDecEq
              have hAssoc : p3 ++ (p2 ++ (p1 ++ env)) = (p3 ++ p2 ++ p1) ++ env := by simp [List.append_assoc]
              have hLen3 : (p3 ++ p2 ++ p1).length = kb + spInfo.2.1 + ka := by
                simp only [List.length_append, hL1, hL2, hL3', spInfo]; omega
              rw [hAssoc, ← hLen3]; exact LocMap.envMatches_shift hMatch
            refine AtomSep.Entails.trans (wpOps_lookupRegOps lm envCtx cfg fs.ab onExit _ rt vOps kv vVar
              (p3 ++ (p2 ++ (p1 ++ env))) s hMatch3 hV _) ?_
            refine AtomSep.sepExists_elim fun p4 => AtomSep.pure_sepConj_elim_left fun ⟨hL4, _⟩ => ?_
            have hAssoc4 : p4 ++ (p3 ++ (p2 ++ (p1 ++ env))) = (p4 ++ p3 ++ p2 ++ p1) ++ env := by
              simp [List.append_assoc]
            rw [hAssoc4]
            refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ (p4 ++ p3 ++ p2 ++ p1))
            refine AtomSep.pure_sepConj_intro_left
              ⟨by simp only [List.length_append, hL1, hL2, hL3', hL4, spInfo]; omega, hSpAl, hAl⟩ ?_
            cases lm <;> exact AtomSep.Entails.refl _
          refine AtomSep.Entails.trans
            (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                        (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hPref))))))) ?_
          simp only [AtomSep.sepExists_sepConj_right]
          refine AtomSep.sepExists_elim fun pPre => ?_
          refine elim_pure_at_8 fun ⟨hLenPre, hSpAl, hAl⟩ => ?_
          have hAtmAl : AtomSep.checkAtomicAligned (.stxr .X64 rel rs rn rt) (AtomSep.MachineRegs.ofState s) = true := by
            simp only [AtomSep.checkAtomicAligned, Bool.and_eq_true]
            exact ⟨hSpAl, hAl⟩
          have hStep :
              (arm64ModeCtx lm ∗ arm64L0Machine.ditCtx lm ∗
                arm64DecodedAt pc (.stxr .X64 rel rs rn rt) ∗ stxrMemCredits lm .X64 ∗
                arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr ∗
                wpWritable arm64V4Arch.logic ea0 8) ⊢
              arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
                (∃ₛ ok : Bool, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                  let statusVal : BitVec 64 := if ok then 0#64 else 1#64
                  arm64StateOwn (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs statusVal) s) ∗
                  arm64L0Machine.leakRes lm tr' ∗
                  (if ok then AtomSep.ptsTo ea0 .full newBs else wpWritable arm64V4Arch.logic ea0 8)) := by
            have h := hook.step_stxr_wp (onExit := onExit) (pc := pc) (ea := ea0) (sz := .X64)
              (rel := rel) (rs := rs) (rn := rn) (rt := rt) (s := s) (newBs := newBs) (tr := tr)
              hAtmAl rfl rfl
            cases lm <;> exact h
          have hWrt : AtomSep.ptsToUninit ea0 8 ⊢ wpWritable arm64V4Arch.logic ea0 8 :=
            AtomSep.sepOr_intro_left _ _
          have hPreHook :
              (arm64ModeCtx lm ∗ arm64L0Machine.ditCtx lm ∗ arm64DecodedAt pc (.stxr .X64 rel rs rn rt) ∗
                arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr ∗
                PreservedMap.interp arm64L0Machine { fs with spOffset := st.spOffset } st.savedMap s ∗
                retAddrRes arm64L0Machine cc { fs with spOffset := st.spOffset } st.retState s ∗
                (stxrMemCredits lm .X64 ∗ AtomSep.ptsToUninit ea0 8 ∗
                  ∀ₛ succeeded : Bool,
                    (if succeeded then AtomSep.ptsTo ea0 .full newBs else AtomSep.ptsToUninit ea0 8) -∗
                    k (.int .w64 (if succeeded then 0#64 else 1#64) :: .int .w64 1#64 :: .int .w64 0#64 ::
                      .bool succeeded :: (pPre ++ env)))) ⊢
              ((arm64ModeCtx lm ∗ arm64L0Machine.ditCtx lm ∗ arm64DecodedAt pc (.stxr .X64 rel rs rn rt) ∗
                stxrMemCredits lm .X64 ∗ arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr ∗ wpWritable arm64V4Arch.logic ea0 8) ∗
                (PreservedMap.interp arm64L0Machine { fs with spOffset := st.spOffset } st.savedMap s ∗
                  retAddrRes arm64L0Machine cc { fs with spOffset := st.spOffset } st.retState s ∗
                  ∀ₛ succeeded : Bool,
                    (if succeeded then AtomSep.ptsTo ea0 .full newBs else AtomSep.ptsToUninit ea0 8) -∗
                    k (.int .w64 (if succeeded then 0#64 else 1#64) :: .int .w64 1#64 :: .int .w64 0#64 ::
                      .bool succeeded :: (pPre ++ env)))) := by
            refine AtomSep.Entails.trans (entails_of_eq (Q :=
              (arm64ModeCtx lm ∗ arm64L0Machine.ditCtx lm ∗ arm64DecodedAt pc (.stxr .X64 rel rs rn rt) ∗
                stxrMemCredits lm .X64 ∗ arm64StateOwn s ∗ arm64L0Machine.leakRes lm tr ∗ AtomSep.ptsToUninit ea0 8) ∗
              (PreservedMap.interp arm64L0Machine { fs with spOffset := st.spOffset } st.savedMap s ∗
                retAddrRes arm64L0Machine cc { fs with spOffset := st.spOffset } st.retState s ∗
                ∀ₛ succeeded : Bool,
                  (if succeeded then AtomSep.ptsTo ea0 .full newBs else AtomSep.ptsToUninit ea0 8) -∗
                  k (.int .w64 (if succeeded then 0#64 else 1#64) :: .int .w64 1#64 :: .int .w64 0#64 ::
                    .bool succeeded :: (pPre ++ env)))) (by sep_perm)) ?_
            exact AtomSep.sepConj_mono
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                        (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hWrt))))))
              (AtomSep.Entails.refl _)
          refine AtomSep.Entails.trans hPreHook ?_
          refine AtomSep.Entails.trans (arm64L0Machine.wpAtEffAt_frame _ hStep) ?_
          refine arm64L0Machine.wpAtEffAt_conseq_bupd (AtomSep.Entails.refl _) (AtomSep.Entails.refl _) ?_
          refine AtomSep.Entails.trans (AtomSep.Entails.refl (P :=
            (∃ₛ ok : Bool, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
              let statusVal : BitVec 64 := if ok then 0#64 else 1#64
              arm64StateOwn (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs statusVal) s) ∗
              arm64L0Machine.leakRes lm tr' ∗
              (if ok then AtomSep.ptsTo ea0 .full newBs else wpWritable arm64V4Arch.logic ea0 8)) ∗
            (PreservedMap.interp arm64L0Machine { fs with spOffset := st.spOffset } st.savedMap s ∗
              retAddrRes arm64L0Machine cc { fs with spOffset := st.spOffset } st.retState s ∗
              ∀ₛ succeeded : Bool,
                (if succeeded then AtomSep.ptsTo ea0 .full newBs else AtomSep.ptsToUninit ea0 8) -∗
                k (.int .w64 (if succeeded then 0#64 else 1#64) :: .int .w64 1#64 :: .int .w64 0#64 ::
                  .bool succeeded :: (pPre ++ env))))) ?_
          simp only [AtomSep.sepExists_sepConj_left]
          refine AtomSep.sepExists_elim fun ok => AtomSep.sepExists_elim fun tr' => ?_
          have hInst := AtomSep.sepForall_elim
            (fun succeeded : Bool =>
              (if succeeded then AtomSep.ptsTo ea0 .full newBs else AtomSep.ptsToUninit ea0 8) -∗
              k (.int .w64 (if succeeded then 0#64 else 1#64) :: .int .w64 1#64 :: .int .w64 0#64 ::
                .bool succeeded :: (pPre ++ env))) ok
          have hResBupd :
              (if ok then AtomSep.ptsTo ea0 .full newBs else wpWritable arm64V4Arch.logic ea0 8) ⊢
              |==> (if ok then AtomSep.ptsTo ea0 .full newBs else AtomSep.ptsToUninit ea0 8) := by
            cases ok
            · exact wpWritable_to_uninit ea0 8
            · exact AtomSep.bupd_intro _
          have hFinish := stxr_post_finish lm cfg cc fs st rs lm1 pPre env s tr' ok k totalShift
            (by dsimp only [totalShift, ti, strTruncInfo]; omega) hMatch hSp hTls hGpr
          have hStepPost :
              ((arm64StateOwn (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs (if ok then 0#64 else 1#64)) s) ∗
                arm64L0Machine.leakRes lm tr' ∗
                (if ok then AtomSep.ptsTo ea0 .full newBs else wpWritable arm64V4Arch.logic ea0 8)) ∗
                (PreservedMap.interp arm64L0Machine { fs with spOffset := st.spOffset } st.savedMap s ∗
                  retAddrRes arm64L0Machine cc { fs with spOffset := st.spOffset } st.retState s ∗
                  ∀ₛ succeeded : Bool,
                    (if succeeded then AtomSep.ptsTo ea0 .full newBs else AtomSep.ptsToUninit ea0 8) -∗
                    k (.int .w64 (if succeeded then 0#64 else 1#64) :: .int .w64 1#64 :: .int .w64 0#64 ::
                      .bool succeeded :: (pPre ++ env)))) ⊢
              |==> (arm64StateOwn (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs (if ok then 0#64 else 1#64)) s) ∗
                arm64L0Machine.leakRes lm tr' ∗
                PreservedMap.interp arm64L0Machine { fs with spOffset := st.spOffset } st.savedMap s ∗
                retAddrRes arm64L0Machine cc { fs with spOffset := st.spOffset } st.retState s ∗
                k (.int .w64 (if ok then 0#64 else 1#64) :: .int .w64 1#64 :: .int .w64 0#64 ::
                  .bool ok :: (pPre ++ env))) := by
            refine AtomSep.Entails.trans (entails_of_eq (Q :=
              (if ok then AtomSep.ptsTo ea0 .full newBs else wpWritable arm64V4Arch.logic ea0 8) ∗
              (arm64StateOwn (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs (if ok then 0#64 else 1#64)) s) ∗
                arm64L0Machine.leakRes lm tr' ∗
                PreservedMap.interp arm64L0Machine { fs with spOffset := st.spOffset } st.savedMap s ∗
                retAddrRes arm64L0Machine cc { fs with spOffset := st.spOffset } st.retState s ∗
                ∀ₛ succeeded : Bool,
                  (if succeeded then AtomSep.ptsTo ea0 .full newBs else AtomSep.ptsToUninit ea0 8) -∗
                  k (.int .w64 (if succeeded then 0#64 else 1#64) :: .int .w64 1#64 :: .int .w64 0#64 ::
                    .bool succeeded :: (pPre ++ env)))) (by sep_perm)) ?_
            refine AtomSep.Entails.trans (AtomSep.sepConj_mono hResBupd (AtomSep.Entails.refl _)) ?_
            refine AtomSep.Entails.trans (AtomSep.bupd_frame_r _ _) ?_
            refine AtomSep.bupd_mono ?_
            refine AtomSep.Entails.trans (entails_of_eq (Q :=
              arm64StateOwn (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg .W32 rs (if ok then 0#64 else 1#64)) s) ∗
              arm64L0Machine.leakRes lm tr' ∗
              PreservedMap.interp arm64L0Machine { fs with spOffset := st.spOffset } st.savedMap s ∗
              retAddrRes arm64L0Machine cc { fs with spOffset := st.spOffset } st.retState s ∗
              ((∀ₛ succeeded : Bool,
                  (if succeeded then AtomSep.ptsTo ea0 .full newBs else AtomSep.ptsToUninit ea0 8) -∗
                  k (.int .w64 (if succeeded then 0#64 else 1#64) :: .int .w64 1#64 :: .int .w64 0#64 ::
                    .bool succeeded :: (pPre ++ env))) ∗
                (if ok then AtomSep.ptsTo ea0 .full newBs else AtomSep.ptsToUninit ea0 8))) (by sep_perm)) ?_
            exact AtomSep.sepConj_mono (AtomSep.Entails.refl _)
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.Entails.trans (AtomSep.sepConj_mono hInst (AtomSep.Entails.refl _))
                      (AtomSep.sepImp_elim (AtomSep.Entails.refl _))))))
          exact AtomSep.Entails.trans hStepPost (AtomSep.bupd_mono hFinish)

end

private def opNoOnExit : Op → Bool
  | .call _ _ _ | .callInd _ _ _ | .syscall _ _ => false
  | _ => true

private theorem wpOp_onExit_eq
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (op : Op) (hNo : opNoOnExit op = true) (env : List Val) (k : List Val → AtomSep.SepProp) :
    wpOp arm64V4Arch lm envCtx cfg ab onExit1 op env k =
      wpOp arm64V4Arch lm envCtx cfg ab onExit2 op env k := by
  cases op <;> simp [opNoOnExit] at hNo <;> rfl

private theorem wpOps_onExit_eq
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (ops : List Op) (hNo : ops.all opNoOnExit = true) (env : List Val)
    (k : List Val → AtomSep.SepProp) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit1 ops env k =
      wpOps arm64V4Arch lm envCtx cfg ab onExit2 ops env k := by
  induction ops generalizing env with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hNo
      simp only [wpOps]
      rw [wpOp_onExit_eq lm envCtx cfg ab onExit1 onExit2 op hNo.1]
      congr 1; funext env'
      exact ih hNo.2 env'

private theorem stxrOps_noOnExit
    (cc : CallConv Arm64Loc) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64StxrInsn .erased cc insn st ops = some st') :
    ops.all opNoOnExit = true := by
  cases insn with
  | stxr sz rel rs rn rt =>
      dsimp only [checkArm64StxrInsn] at hChk
      rcases hB : lookupRegOps st.locMap rn with _ | ⟨bOps, kb, bVar⟩
      · rw [hB] at hChk; cases hChk
      · rw [hB] at hChk; dsimp only at hChk
        rcases hV : lookupRegOps (LocMap.shift st.locMap (kb + (baseSpOps rn bVar).2.1 + natAlignAssertPushed sz)) rt with _ | ⟨vOps, kv, vVar⟩
        · rw [hV] at hChk; cases hChk
        · rw [hV] at hChk; dsimp only at hChk
          let spInfo := baseSpOps rn bVar
          let alOps := natAlignAssertOps spInfo.2.2 sz
          let ka := natAlignAssertPushed sz
          let bVar2 := spInfo.2.2 + ka
          let ti := strTruncInfo sz bVar2 vVar kv
          let ord : AtomOrd := if rel then .release else .relaxed
          let expected : List Op :=
            bOps ++ spInfo.1 ++ alOps ++ vOps ++ ti.1 ++
              [.storeExcl (arm64MemWidthToMemW sz) ord ti.2.2.2 ti.2.2.1,
               .pure (.const .w64 0#64) [],
               .pure (.const .w64 1#64) [],
               .pure (.select (.int .w64)) [2, 1, 0]]
          cases hEq : arm64OpsEq ops expected
          · rw [hEq] at hChk; simp at hChk
          · have hOps : ops = expected := by simpa using hEq
            rw [hOps]
            have hL : ∀ lm0 r o k v, lookupRegOps lm0 r = some (o, k, v) → o.all opNoOnExit = true := by
              intro lm0 r o k v h
              cases r with
              | xzr => simp [lookupRegOps] at h; rcases h with ⟨rfl, _, _⟩; rfl
              | sp =>
                  simp only [lookupRegOps, arm64RegOrSpLoc?] at h
                  cases hlu : @LocMap.lookup Arm64Loc arm64LocDecEq lm0 .sp <;> simp [hlu] at h
                  rcases h with ⟨rfl, _, _⟩; rfl
              | gpr idx =>
                  simp only [lookupRegOps] at h
                  cases hr : arm64RegOrSpLoc? (.gpr idx) <;> simp [hr] at h
                  rename_i loc
                  cases hlu : @LocMap.lookup Arm64Loc arm64LocDecEq lm0 loc <;> simp [hlu] at h
                  rcases h with ⟨rfl, _, _⟩; rfl
            have hSp : spInfo.1.all opNoOnExit = true := by cases rn <;> rfl
            have hAl : alOps.all opNoOnExit = true := by cases sz <;> rfl
            have hTi : ti.1.all opNoOnExit = true := by cases sz <;> rfl
            simp only [expected, List.all_append, Bool.and_eq_true]
            refine ⟨⟨⟨⟨⟨hL _ _ _ _ _ hB, hSp⟩, hAl⟩, hL _ _ _ _ _ hV⟩, hTi⟩, rfl⟩
  | _ => simp [checkArm64StxrInsn] at hChk


public section

/-- Direct concrete `AtomSep.Reaches` soundness of `checkArm64StxrInsn` (`.erased` mode, zero
    hooks) across all 4 `MemWidth`s (`.B8`, `.H16`, `.W32`, `.X64`) (`0 sorry`, `0 bv_decide`). -/
public theorem checkArm64StxrInsn_reaches_sound
    (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr) (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64StxrInsn .erased cc insn st ops = some st') :
    ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
      (fs : FrameState Arm64Loc)
      (onExit : AsmCore.Process.ProcessOutcome → Prop)
      (onExitEff : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (env : List Val) (s : _root_.Arm64.State) (k : List Val → AtomSep.SepProp),
      AtomSep.Reaches onExit pc
        (arm64DecodedAt pc insn ∗
          L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st.spOffset }
            st.locMap st.savedMap st.retState env [] s ∗
          wpOps arm64V4Arch .erased envCtx cfg fs.ab onExitEff ops env k)
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
          ∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
          L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' [] s' ∗ k env') := by
  intro envCtx cfg fs onExit onExitEff env s k
  rw [AtomSep.reaches_iff_reachesEff_erased, AtomSep.Effects.reachesEff_iff_wpAtEff]
  have hNo := stxrOps_noOnExit cc insn st st' ops hChk
  rw [wpOps_onExit_eq .erased envCtx cfg fs.ab onExitEff (fun out _ => onExit out) ops hNo]
  have hEff := checkArm64StxrInsn_eff_sound .erased AtomSep.emp cc pc insn st st' ops hChk
    envCtx cfg fs (fun out _ => onExit out) env [] s k
  have hPre :
      (AtomSep.effErased ∗ arm64DecodedAt pc insn ∗
        L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st.spOffset }
          st.locMap st.savedMap st.retState env [] s ∗
        wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops env k) ⊢
      (l1Ctx arm64L0Machine .erased AtomSep.emp ∗
        arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
        L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st.spOffset }
          st.locMap st.savedMap st.retState env [] s ∗
        wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops env k) := by
    have hL1 : AtomSep.emp ⊢ l1Ctx arm64L0Machine .erased AtomSep.emp := by
      dsimp only [l1Ctx, arm64L0Machine_ditCtx_erased]
      change AtomSep.emp ⊢ (AtomSep.pers AtomSep.emp ∗ AtomSep.emp)
      rw [AtomSep.pers_emp, AtomSep.sepConj_emp]
      exact AtomSep.Entails.refl _
    have hMode : AtomSep.effErased ⊢ (l1Ctx arm64L0Machine .erased AtomSep.emp ∗ arm64ModeCtx .erased) := by
      refine AtomSep.Entails.trans (entails_of_eq (AtomSep.emp_sepConj _).symm) ?_
      exact AtomSep.sepConj_mono hL1 AtomSep.effErased_to_channels
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono hMode (AtomSep.Entails.refl _)) ?_
    sep_perm
  refine AtomSep.Entails.trans hPre (AtomSep.Entails.trans hEff (AtomSep.Effects.wpAtEff_mono fun pc' => ?_))
  refine AtomSep.sepConj_mono (AtomSep.Entails.refl _) ?_
  refine AtomSep.sepExists_elim fun s' => AtomSep.sepExists_elim fun env' => AtomSep.sepExists_elim fun tr' => ?_
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ s')
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ env')
  exact AtomSep.Entails.refl _

/-- Full `Arm64InsnSimOk` soundness of `checkArm64StxrInsn` covering BOTH the `ptsToUninit` and
    initialized `ptsTo .full oldBs` disjuncts of `Op.storeExcl` for both 32-bit and 64-bit
    `STXR`/`STLXR` (hook-compatible wrapper delegating to `checkArm64StxrInsn_eff_sound`). -/
public theorem checkArm64StxrInsn_sound_withHook
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr) (st st' : Arm64StepState) (ops : List Op)
    (hook : Arm64StxrEffHook lm)
    (hookPtsTo : Arm64StxrPtsToEffHook lm)
    (hChk : checkArm64StxrInsn lm cc insn st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) insn st st' ops := by
  have _ := hook
  have _ := hookPtsTo
  exact checkArm64StxrInsn_eff_sound lm ctx cc pc insn st st' ops hChk

end

end ProofLib.Arm64.V4
