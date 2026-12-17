/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64L0Machine
public import ProofLib.Arm64.V4.Arm64RulesMem
public import ProofLib.Arm64.V4.Arm64RulesSimdStruct

import ProofLib.Core.V4.WP.Algebra
import ProofLib.BV.MemEval
import ProofLib.Effects.Hoare

/-!
# ProofLib V4 AArch64 SIMD/FP Memory Lowering Rules (`Arm64RulesSimdMem`)

- **Layer / Role**: `ProofLib` AArch64 V4 backend (`Role::Proof`, `0 TCB`).
- **Purpose & Key Exports**: Decidable `L0 → L1` lowering checkers and dual-mode
  (`LeakModel.erased` and `LeakModel.traced`) `Arm64InsnSimOk` soundness proofs for
  AArch64 SIMD/FP load/store instructions across all widths (`B8`/`H16`/`S32`/`D64`/`Q128`):
  - `checkLdrSimdInsn` (`Instr.ldrSimd`): direct `.w128` load for `Q128` (zero bitcast
    assumptions) and scalar `.load` + `.ditSafe` bitcast `Op.isaRaw` (`0x100..0x103`) for
    `B8`/`H16`/`S32`/`D64`, plus optional writeback (`checkAddrWbUpdate`).
  - `checkStrSimdInsn` (`Instr.strSimd`): direct `.w128` store for `Q128` (zero bitcast
    assumptions) and `.ditSafe` bitcast `Op.isaRaw` (`0x104..0x107`) + scalar `.store` for
    `B8`/`H16`/`S32`/`D64`, plus optional writeback.
  - `checkLdpSimdInsn` / `checkStpSimdInsn` (`Instr.ldpSimd` / `Instr.stpSimd`): two
    adjacent loads/stores at `eaVar` and `eaVar + sz.bytes` (plus bitcasts for narrow
    widths and optional writeback), accepting both interleaved and batched bitcast order.
  - `Arm64SimdBitcastOk`: narrow hypothesis capturing the `.ditSafe` scalar↔`v128` bitcast
    `RawId` table/relation entries (`0x100..0x107`), discharged once `Arm64Raw` wires them.
  - `Arm64PairMemHook`: explicit hook isolating the `AtomSep` disjoint-wand extraction and
    two-`Dfrac` pair-read step primitives needed for two-op `LDP`/`STP` simulation.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open ProofLib.V4
open ProofLib.V4.L1
open AsmCore
open _root_.Arm64
open scoped AtomSep

-- ============================================================================
-- Section 1: Public Decidable Lowering Checkers & Contracts
-- ============================================================================

public section

/-- Map an AArch64 `SimdMemSize` to the corresponding V4 memory width `MemW`. -/
@[expose] def simdMemW : SimdMemSize → MemW
  | .B8 => .w8
  | .H16 => .w16
  | .S32 => .w32
  | .D64 => .w64
  | .Q128 => .w128

/-- Scalar integer width `W` for sub-128-bit SIMD memory sizes (`none` for `Q128`). -/
@[expose] def simdScalarW? : SimdMemSize → Option W
  | .B8 => some .w8
  | .H16 => some .w16
  | .S32 => some .w32
  | .D64 => some .w64
  | .Q128 => none

/-- Frozen `RawId` for zero-extending a scalar integer load into a 128-bit vector register. -/
@[expose] def v128FromRawId? : SimdMemSize → Option RawId
  | .B8 => some 0x100
  | .H16 => some 0x101
  | .S32 => some 0x102
  | .D64 => some 0x103
  | .Q128 => none

/-- Frozen `RawId` for truncating a 128-bit vector register to a scalar integer for storage. -/
@[expose] def v128ToRawId? : SimdMemSize → Option RawId
  | .B8 => some 0x104
  | .H16 => some 0x105
  | .S32 => some 0x106
  | .D64 => some 0x107
  | .Q128 => none

/-- Contract for the 8 pure `.ditSafe` scalar↔`v128` bitcast `RawId`s (`0x100..0x107`).
    Not required for `Q128` single load/store rules; discharged in one line once `Arm64Raw`
    wires the SIMD bitcast entries. -/
structure Arm64SimdBitcastOk : Prop where
  fromTable : ∀ (sz : SimdMemSize) (r : RawId),
    v128FromRawId? sz = some r →
    ∃ eff, arm64RawTable r = some (eff, .ditSafe, [.v128])
  fromRel : ∀ (cfg : Arm64CallCfg) (sz : SimdMemSize) (w : W) (r : RawId)
      (v : BitVec w.bits),
    simdScalarW? sz = some w →
    v128FromRawId? sz = some r →
    arm64RawRel cfg r [.int w v] [.v128 (v.zeroExtend 128)]
  toTable : ∀ (sz : SimdMemSize) (w : W) (r : RawId),
    simdScalarW? sz = some w →
    v128ToRawId? sz = some r →
    ∃ eff, arm64RawTable r = some (eff, .ditSafe, [.int w])
  toRel : ∀ (cfg : Arm64CallCfg) (sz : SimdMemSize) (w : W) (r : RawId)
      (v : BitVec 128),
    simdScalarW? sz = some w →
    v128ToRawId? sz = some r →
    arm64RawRel cfg r [.v128 v] [.int w (v.truncate w.bits)]

/-- Hook isolating the `AtomSep` pair-memory primitives needed to step a single atomic
    `LDP`/`STP` SIMD hardware instruction against two sequential L1 `Op.load`/`Op.store`
    operations:
    1. Disjoint-range wand extraction for adjacent loads/stores (semantically valid in
       `UPred WorldUR` because `[ea, ea + w.bytes)`, `[ea + w.bytes, ea + 2 * w.bytes)`,
       and `eff` are pairwise disjoint coordinates).
    2. Two-`Dfrac` adjacent memory-read step (`step_mem_read_pair_wp`) extending
       `arm64_step_mem_read_wp` to independent fractions `dq1`, `dq2`. -/
structure Arm64PairMemHookOpt (useTpidr : Bool) (lm : LeakModel) : Prop where
  load_wand_extract :
    ∀ (ea : BitVec 64) (w : MemW) (dq1 : AtomSep.Dfrac) (bs1 : List (BitVec 8))
      (K : List (BitVec 8) → AtomSep.SepProp),
      bs1.length = w.bytes →
      (AtomSep.ptsTo ea dq1 bs1 ∗
        (AtomSep.ptsTo ea dq1 bs1 -∗
          arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 w.bytes) w) ∗
          ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
            ⌜bs2.length = w.bytes⌝ ∗
            AtomSep.ptsTo (ea + BitVec.ofNat 64 w.bytes) dq2 bs2 ∗
            (AtomSep.ptsTo (ea + BitVec.ofNat 64 w.bytes) dq2 bs2 -∗ K bs2))) ⊢
      (arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 w.bytes) w) ∗
        ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
          ⌜bs2.length = w.bytes⌝ ∗
          AtomSep.ptsTo ea dq1 bs1 ∗
          AtomSep.ptsTo (ea + BitVec.ofNat 64 w.bytes) dq2 bs2 ∗
          ((AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 w.bytes) dq2 bs2) -∗
            K bs2))
  store_wand_extract :
    ∀ {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
      {pc nextPc : BitVec 64} {Qpost : AtomSep.SepProp}
      (ea : BitVec 64) (w : MemW) (newBs1 newBs2 : List (BitVec 8)) (K : AtomSep.SepProp),
      newBs1.length = w.bytes →
      newBs2.length = w.bytes →
      (wpWritable arm64V4Arch.logic ea w.bytes ∗
        (AtomSep.ptsTo ea .full newBs1 -∗
          arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 w.bytes) w) ∗
          |==> (wpWritable arm64V4Arch.logic (ea + BitVec.ofNat 64 w.bytes) w.bytes ∗
            (AtomSep.ptsTo (ea + BitVec.ofNat 64 w.bytes) .full newBs2 -∗ K))) ∗
        ((arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 w.bytes) w) ∗
          wpWritable arm64V4Arch.logic ea w.bytes ∗
          wpWritable arm64V4Arch.logic (ea + BitVec.ofNat 64 w.bytes) w.bytes ∗
          ((AtomSep.ptsTo ea .full newBs1 ∗
            AtomSep.ptsTo (ea + BitVec.ofNat 64 w.bytes) .full newBs2) -∗ |==> K)) -∗
          (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Qpost)) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Qpost
  step_mem_read_pair_wp :
    ∀ {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
      {pc nextPc ea : BitVec 64} {insn : _root_.Arm64.Instr} {s : _root_.Arm64.State}
      {rb' : AtomSep.MachineRegs} {dq1 dq2 : AtomSep.Dfrac}
      {bs1 bs2 : List (BitVec 8)} {tr effs : List (AsmCore.Effect RegWidth)},
      AtomSep.checkMemSPAligned insn (AtomSep.MachineRegs.ofState s) = true →
      AtomSep.evalMemReadAddr? pc insn (AtomSep.MachineRegs.ofState s) =
        some (ea, bs1.length + bs2.length) →
      AtomSep.evalMemReadFinish? pc insn (AtomSep.MachineRegs.ofState s) (bs1 ++ bs2) =
        some (nextPc, rb') →
      AtomSep.Effects.evalMemReadEff? pc insn (AtomSep.MachineRegs.ofState s) = some effs →
      _root_.Arm64.isDitCovered insn = true →
      AsmCore.ctTrace? effs = some effs →
      (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
        (match lm with
          | .erased => AtomSep.emp
          | .traced => AtomSep.memCredits (bs1.length + bs2.length)) ∗
        arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
        AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
         (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ AsmCore.Effect.pc pc :: effs) ∗
         AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2)

/-- Specialization of `Arm64PairMemHookOpt` to `arm64L0Machine` (`useTpidr = true`). -/
@[expose] def Arm64PairMemHook (lm : LeakModel) : Prop :=
  Arm64PairMemHookOpt true lm

/-- Update `locMap` for writing vector register `vt` to `valVar`, checking that `V(vt)` is
    clobberable (not a live `.inReg` callee-saved location or live return address). -/
@[expose] def checkVRegWriteUpdate (cc : CallConv Arm64Loc) (st : Arm64StepState)
    (vt : VReg) (lmCur : LocMap Arm64Loc) (valVar : VarId) : Option (LocMap Arm64Loc) :=
  let vLoc := Arm64Loc.ofVReg vt
  if canClobberLoc cc st vLoc then
    some (@LocMap.set Arm64Loc arm64LocDecEq lmCur vLoc valVar)
  else none

/-- Decidable `L0 → L1` checker for `Instr.ldrSimd sz vt addr` across all widths
    (`B8`/`H16`/`S32`/`D64`/`Q128`). -/
@[expose] def checkLdrSimdInsn (cc : CallConv Arm64Loc) (sz : SimdMemSize) (vt : VReg)
    (addr : AddrMode) (st : Arm64StepState) (ops : List Op) : Option Arm64StepState :=
  let mw := simdMemW sz
  match checkAddrOps st addr mw ops with
  | none => none
  | some res =>
    match v128FromRawId? sz with
    | none =>
      if arm64OpsEq res.restOps [.load mw res.eaVar] then
        match checkAddrWbUpdate cc st addr (st.locMap.shift (res.pushed + 1))
            (res.wbVar?.map (· + 1)) with
        | none => none
        | some (lm1, spOff1) =>
          match checkVRegWriteUpdate cc st vt lm1 0 with
          | none => none
          | some lm2 => some { st with locMap := lm2, spOffset := spOff1 }
      else none
    | some rid =>
      if arm64OpsEq res.restOps [.load mw res.eaVar, .isaRaw rid [0]] then
        match checkAddrWbUpdate cc st addr (st.locMap.shift (res.pushed + 2))
            (res.wbVar?.map (· + 2)) with
        | none => none
        | some (lm1, spOff1) =>
          match checkVRegWriteUpdate cc st vt lm1 0 with
          | none => none
          | some lm2 => some { st with locMap := lm2, spOffset := spOff1 }
      else none

/-- Decidable `L0 → L1` checker for `Instr.strSimd sz vt addr` across all widths
    (`B8`/`H16`/`S32`/`D64`/`Q128`). -/
@[expose] def checkStrSimdInsn (cc : CallConv Arm64Loc) (sz : SimdMemSize) (vt : VReg)
    (addr : AddrMode) (st : Arm64StepState) (ops : List Op) : Option Arm64StepState :=
  let mw := simdMemW sz
  match checkAddrOps st addr mw ops with
  | none => none
  | some res =>
    let lm0 := st.locMap.shift res.pushed
    match @LocMap.lookup Arm64Loc arm64LocDecEq lm0 (Arm64Loc.ofVReg vt) with
    | none => none
    | some vVar =>
      match v128ToRawId? sz with
      | none =>
        if arm64OpsEq res.restOps [.store mw res.eaVar vVar] then
          match checkAddrWbUpdate cc st addr lm0 res.wbVar? with
          | none => none
          | some (lm1, spOff1) => some { st with locMap := lm1, spOffset := spOff1 }
        else none
      | some rid =>
        if arm64OpsEq res.restOps [.isaRaw rid [vVar], .store mw (res.eaVar + 1) 0] then
          match checkAddrWbUpdate cc st addr (st.locMap.shift (res.pushed + 1))
              (res.wbVar?.map (· + 1)) with
          | none => none
          | some (lm1, spOff1) => some { st with locMap := lm1, spOffset := spOff1 }
        else none

/-- Decidable `L0 → L1` checker for `Instr.ldpSimd sz vt1 vt2 addr` (two loads at `ea` and
    `ea + sz.bytes`, plus bitcasts for sub-128-bit widths and optional writeback). Accepts
    both interleaved (`load1; cast1; addr2; load2; cast2`) and batched
    (`load1; addr2; load2; cast1; cast2`) bitcast order. -/
@[expose] def checkLdpSimdInsn (cc : CallConv Arm64Loc) (sz : SimdMemSize)
    (vt1 vt2 : VReg) (addr : AddrMode) (st : Arm64StepState) (ops : List Op) :
    Option Arm64StepState :=
  let mw := simdMemW sz
  let step := BitVec.ofNat 64 sz.bytes
  match checkAddrOps st addr mw ops with
  | none => none
  | some res =>
    match v128FromRawId? sz with
    | none =>
      let expected :=
        [ Op.load mw res.eaVar
        , Op.pure (.const .w64 step) []
        , Op.pure (.bin .add .w64) [res.eaVar + 2, 0]
        , Op.load mw 0
        ]
      if arm64OpsEq res.restOps expected then
        match checkAddrWbUpdate cc st addr (st.locMap.shift (res.pushed + 4))
            (res.wbVar?.map (· + 4)) with
        | none => none
        | some (lm1, spOff1) =>
          match checkVRegWriteUpdate cc st vt1 lm1 3 with
          | none => none
          | some lm2 =>
            match checkVRegWriteUpdate cc st vt2 lm2 0 with
            | none => none
            | some lm3 => some { st with locMap := lm3, spOffset := spOff1 }
      else none
    | some rid =>
      let expectedInterleaved :=
        [ Op.load mw res.eaVar
        , Op.isaRaw rid [0]
        , Op.pure (.const .w64 step) []
        , Op.pure (.bin .add .w64) [res.eaVar + 3, 0]
        , Op.load mw 0
        , Op.isaRaw rid [0]
        ]
      let expectedBatched :=
        [ Op.load mw res.eaVar
        , Op.pure (.const .w64 step) []
        , Op.pure (.bin .add .w64) [res.eaVar + 2, 0]
        , Op.load mw 0
        , Op.isaRaw rid [3]
        , Op.isaRaw rid [1]
        ]
      let v1Idx? : Option VarId :=
        if arm64OpsEq res.restOps expectedInterleaved then some 4
        else if arm64OpsEq res.restOps expectedBatched then some 1
        else none
      match v1Idx? with
      | none => none
      | some v1Idx =>
        match checkAddrWbUpdate cc st addr (st.locMap.shift (res.pushed + 6))
            (res.wbVar?.map (· + 6)) with
        | none => none
        | some (lm1, spOff1) =>
          match checkVRegWriteUpdate cc st vt1 lm1 v1Idx with
          | none => none
          | some lm2 =>
            match checkVRegWriteUpdate cc st vt2 lm2 0 with
            | none => none
            | some lm3 => some { st with locMap := lm3, spOffset := spOff1 }

/-- Decidable `L0 → L1` checker for `Instr.stpSimd sz vt1 vt2 addr` (two stores at `ea` and
    `ea + sz.bytes`, plus bitcasts for sub-128-bit widths and optional writeback). Accepts
    both interleaved (`cast1; store1; addr2; cast2; store2`) and batched
    (`cast1; cast2; store1; addr2; store2`) bitcast order. -/
@[expose] def checkStpSimdInsn (cc : CallConv Arm64Loc) (sz : SimdMemSize)
    (vt1 vt2 : VReg) (addr : AddrMode) (st : Arm64StepState) (ops : List Op) :
    Option Arm64StepState :=
  let mw := simdMemW sz
  let step := BitVec.ofNat 64 sz.bytes
  match checkAddrOps st addr mw ops with
  | none => none
  | some res =>
    let lm0 := st.locMap.shift res.pushed
    match @LocMap.lookup Arm64Loc arm64LocDecEq lm0 (Arm64Loc.ofVReg vt1),
          @LocMap.lookup Arm64Loc arm64LocDecEq lm0 (Arm64Loc.ofVReg vt2) with
    | some v1Var, some v2Var =>
      match v128ToRawId? sz with
      | none =>
        let expected :=
          [ Op.store mw res.eaVar v1Var
          , Op.pure (.const .w64 step) []
          , Op.pure (.bin .add .w64) [res.eaVar + 1, 0]
          , Op.store mw 0 (v2Var + 2)
          ]
        if arm64OpsEq res.restOps expected then
          match checkAddrWbUpdate cc st addr (st.locMap.shift (res.pushed + 2))
              (res.wbVar?.map (· + 2)) with
          | none => none
          | some (lm1, spOff1) => some { st with locMap := lm1, spOffset := spOff1 }
        else none
      | some rid =>
        let expectedInterleaved :=
          [ Op.isaRaw rid [v1Var]
          , Op.store mw (res.eaVar + 1) 0
          , Op.pure (.const .w64 step) []
          , Op.pure (.bin .add .w64) [res.eaVar + 2, 0]
          , Op.isaRaw rid [v2Var + 3]
          , Op.store mw 1 0
          ]
        let expectedBatched :=
          [ Op.isaRaw rid [v1Var]
          , Op.isaRaw rid [v2Var + 1]
          , Op.store mw (res.eaVar + 2) 1
          , Op.pure (.const .w64 step) []
          , Op.pure (.bin .add .w64) [res.eaVar + 3, 0]
          , Op.store mw 0 2
          ]
        if arm64OpsEq res.restOps expectedInterleaved ||
           arm64OpsEq res.restOps expectedBatched then
          match checkAddrWbUpdate cc st addr (st.locMap.shift (res.pushed + 4))
              (res.wbVar?.map (· + 4)) with
          | none => none
          | some (lm1, spOff1) => some { st with locMap := lm1, spOffset := spOff1 }
        else none
    | _, _ => none

/-- Frozen `RawId` for 128-bit `ZIP1 Vd.2D, Vn.2D, Vm.2D` (`0x83b`). -/
@[expose] def ld4Zip1RawId : RawId := (SimdRawKey.permute true 3#2 0b011#3).toRawId

/-- Frozen `RawId` for 128-bit `ZIP2 Vd.2D, Vn.2D, Vm.2D` (`0x83f`). -/
@[expose] def ld4Zip2RawId : RawId := (SimdRawKey.permute true 3#2 0b111#3).toRawId

/-- Narrow hook isolating the four-`Dfrac` wand-extraction and 64-byte quad-read step primitives
    needed to simulate a single atomic `LD4 {Vt..Vt+3}.2D, [Rn]` instruction against four
    sequential L1 `Op.load .w128` operations with independent fractional permissions `dq0..dq3`. -/
structure Arm64QuadMemHookOpt (useTpidr : Bool) (lm : LeakModel) : Prop where
  quad_load_wand_extract :
    ∀ (ea : BitVec 64) (dq0 : AtomSep.Dfrac) (bs0 : List (BitVec 8))
      (K : List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → AtomSep.SepProp),
      bs0.length = 16 →
      (AtomSep.ptsTo ea dq0 bs0 ∗
        (AtomSep.ptsTo ea dq0 bs0 -∗
          arm64V4Arch.emitLeak lm (.memRead (ea + 16#64) .w128) ∗
          ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
            ⌜bs1.length = 16⌝ ∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
            (AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
              arm64V4Arch.emitLeak lm (.memRead (ea + 32#64) .w128) ∗
              ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
                ⌜bs2.length = 16⌝ ∗ AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
                (AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗
                  arm64V4Arch.emitLeak lm (.memRead (ea + 48#64) .w128) ∗
                  ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
                    ⌜bs3.length = 16⌝ ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
                    (AtomSep.ptsTo (ea + 48#64) dq3 bs3 -∗ K bs1 bs2 bs3))))) ⊢
      (arm64V4Arch.emitLeak lm (.memRead (ea + 16#64) .w128) ∗
        arm64V4Arch.emitLeak lm (.memRead (ea + 32#64) .w128) ∗
        arm64V4Arch.emitLeak lm (.memRead (ea + 48#64) .w128) ∗
        ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
        ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
        ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
          ⌜bs1.length = 16 ∧ bs2.length = 16 ∧ bs3.length = 16⌝ ∗
          AtomSep.ptsTo ea dq0 bs0 ∗
          AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
          AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
          AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
          ((AtomSep.ptsTo ea dq0 bs0 ∗
            AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
            AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
            AtomSep.ptsTo (ea + 48#64) dq3 bs3) -∗ K bs1 bs2 bs3))
  step_mem_read_quad_wp :
    ∀ {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
      {pc nextPc ea : BitVec 64} {insn : _root_.Arm64.Instr} {s : _root_.Arm64.State}
      {rb' : AtomSep.MachineRegs} {dq0 dq1 dq2 dq3 : AtomSep.Dfrac}
      {bs0 bs1 bs2 bs3 : List (BitVec 8)} {tr : List (AsmCore.Effect RegWidth)},
      AtomSep.checkMemSPAligned insn (AtomSep.MachineRegs.ofState s) = true →
      AtomSep.evalMemReadAddr? pc insn (AtomSep.MachineRegs.ofState s) = some (ea, 64) →
      bs0.length = 16 → bs1.length = 16 → bs2.length = 16 → bs3.length = 16 →
      AtomSep.evalMemReadFinish? pc insn (AtomSep.MachineRegs.ofState s)
        (bs0 ++ bs1 ++ bs2 ++ bs3) = some (nextPc, rb') →
      _root_.Arm64.isDitCovered insn = true →
      (∀ s0 : _root_.Arm64.State,
        s0.status = .Running → s0.pc = pc →
        AtomSep.MachineRegs.ofState s0 = AtomSep.MachineRegs.ofState s →
        s0.mem.canRead ea 64 = true →
        _root_.Arm64.instEffectsBase s0 (_root_.Arm64.execInstPure insn s0) insn =
          [AsmCore.Effect.memRead ea 64]) →
      (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
        (match lm with
          | .erased => AtomSep.emp
          | .traced => AtomSep.memCredits 64) ∗
        arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
        AtomSep.ptsTo ea dq0 bs0 ∗
        AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
        AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
        AtomSep.ptsTo (ea + 48#64) dq3 bs3) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
         (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [AsmCore.Effect.pc pc, AsmCore.Effect.memRead ea 64]) ∗
         AtomSep.ptsTo ea dq0 bs0 ∗
         AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
         AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
         AtomSep.ptsTo (ea + 48#64) dq3 bs3)

/-- Specialization of `Arm64QuadMemHookOpt` to `arm64L0Machine` (`useTpidr = true`). -/
@[expose] def Arm64QuadMemHook (lm : LeakModel) : Prop :=
  Arm64QuadMemHookOpt true lm

/-- Decidable `L0 → L1` checker for `LD4 {Vt.2D, Vt+1.2D, Vt+2.2D, Vt+3.2D}, [Rn]`
    (`Instr.simdLdStMulti true true 3#2 4 rn false _rm vt`, GPR base, no post-index):
    four contiguous `.w128` loads at `ea`, `ea + 16`, `ea + 32`, `ea + 48` followed by
    four `.ditSafe` `ZIP1.2D`/`ZIP2.2D` deinterleave ops (`0x83b`/`0x83f`). -/
@[expose] def checkSimdLd4Insn (cc : CallConv Arm64Loc) (isLoad q : Bool)
    (size : BitVec 2) (selem : Nat) (rn : Reg) (postIdx : Bool) (vt : VReg)
    (st : Arm64StepState) (ops : List Op) : Option Arm64StepState :=
  if isLoad && q && size == 3#2 && selem == 4 && !postIdx then
    match arm64GprLoc? rn with
    | none => none
    | some rnLoc =>
      match @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap rnLoc with
      | none => none
      | some eaVar =>
        let expected : List Op :=
          [ Op.load .w128 eaVar
          , Op.pure (.const .w64 16#64) []
          , Op.pure (.bin .add .w64) [eaVar + 2, 0]
          , Op.load .w128 0
          , Op.pure (.const .w64 32#64) []
          , Op.pure (.bin .add .w64) [eaVar + 5, 0]
          , Op.load .w128 0
          , Op.pure (.const .w64 48#64) []
          , Op.pure (.bin .add .w64) [eaVar + 8, 0]
          , Op.load .w128 0
          , Op.isaRaw ld4Zip1RawId [9, 3]
          , Op.isaRaw ld4Zip2RawId [10, 4]
          , Op.isaRaw ld4Zip1RawId [8, 2]
          , Op.isaRaw ld4Zip2RawId [9, 3]
          ]
        if arm64OpsEq ops expected then
          let lm0 := st.locMap.shift 14
          match checkVRegWriteUpdate cc st vt lm0 3 with
          | none => none
          | some lm1 =>
            match checkVRegWriteUpdate cc st (vt + 1#5) lm1 2 with
            | none => none
            | some lm2 =>
              match checkVRegWriteUpdate cc st (vt + 2#5) lm2 1 with
              | none => none
              | some lm3 =>
                match checkVRegWriteUpdate cc st (vt + 3#5) lm3 0 with
                | none => none
                | some lm4 => some { st with locMap := lm4 }
        else none
  else none

/-- Unified SIMD/FP memory lowering checker (`LDR`/`STR`/`LDP`/`STP` SIMD across all widths,
    `LD4 {Vt..Vt+3}.2D, [Rn]`, and AdvSIMD structure loads/stores `LD1R`, `LD1`/`ST1` single/multi,
    and `LD2`–`LD4`/`ST2`–`ST4`). -/
@[expose] def checkArm64SimdMemInsn (_lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : _root_.Arm64.Instr) (st : Arm64StepState) (ops : List Op) :
    Option Arm64StepState :=
  match insn with
  | .ldrSimd sz vt addr => checkLdrSimdInsn cc sz vt addr st ops
  | .strSimd sz vt addr => checkStrSimdInsn cc sz vt addr st ops
  | .ldpSimd sz vt1 vt2 addr => checkLdpSimdInsn cc sz vt1 vt2 addr st ops
  | .stpSimd sz vt1 vt2 addr => checkStpSimdInsn cc sz vt1 vt2 addr st ops
  | .simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    match checkSimdLd4Insn cc isLoad q size selem rn postIdx vt st ops with
    | some st' => some st'
    | none => checkSimdLdStMultiGenInsn cc isLoad q size selem rn postIdx rm vt st ops
  | .simdLd1r q size rn postIdx rm vt =>
    checkSimdLd1rInsn cc q size rn postIdx rm vt st ops
  | .simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    checkSimdLdSt1SingleInsn cc isLoad q postIdx rm opcode sBit size rn vt st ops
  | .st1SinglePost q rm opcode sBit size rn vt =>
    checkSt1SinglePostInsn cc q rm opcode sBit size rn vt st ops
  | .simdLdSt1Multi isLoad q _size nregs rn postIdx rm vt =>
    checkSimdLdSt1MultiInsn cc isLoad q nregs rn postIdx rm vt st ops
  | _ => none

end -- public section

-- ============================================================================
-- Section 2: Private Byte/Encoding, Address, Writeback, & WP Helper Lemmas
-- ============================================================================

private theorem simdMemW_bytes (sz : SimdMemSize) : (simdMemW sz).bytes = sz.bytes := by
  cases sz <;> rfl

private theorem encodeSimdSizedPure_length (sz : SimdMemSize) (v : BitVec 128) :
    (AtomSep.encodeSimdSizedPure sz v).length = sz.bytes := by
  cases sz <;> rfl

private theorem decodeLE_scalar_eq (sz : SimdMemSize) (w : W) (bs : List (BitVec 8))
    (hw : simdScalarW? sz = some w) :
    ∃ v : BitVec w.bits,
      Val.decodeLE (simdMemW sz) bs = .int w v ∧
      v.zeroExtend 128 = AtomSep.decodeSimdSizedPure sz bs 0 := by
  cases sz <;> simp [simdScalarW?] at hw <;> subst hw
  · exact ⟨bs.getD 0 0#8, rfl, rfl⟩
  · exact ⟨AsmCore.word16OfBytesLE bs 0, rfl, rfl⟩
  · exact ⟨AsmCore.word32OfBytesLE bs 0, rfl, rfl⟩
  · exact ⟨AsmCore.word64OfBytesLE bs 0, rfl, rfl⟩

private theorem encodeLE_scalar_eq (sz : SimdMemSize) (w : W) (v : BitVec 128)
    (hw : simdScalarW? sz = some w) :
    Val.encodeLE (simdMemW sz) (.int w (v.truncate w.bits)) =
      AtomSep.encodeSimdSizedPure sz v := by
  cases sz <;> simp [simdScalarW?] at hw <;> subst hw <;> rfl

private theorem getElem?_append_left_of_lt {bs1 bs2 : List (BitVec 8)} {i : Nat}
    (h : i < bs1.length) :
    (bs1 ++ bs2)[i]? = bs1[i]? :=
  List.getElem?_append_left h

private theorem getElem?_append_right_add {bs1 bs2 : List (BitVec 8)} (i : Nat) :
    (bs1 ++ bs2)[bs1.length + i]? = bs2[i]? := by
  simp [List.getElem?_append_right (Nat.le_add_right bs1.length i)]

private theorem decodeSimdSizedPure_append_zero (sz : SimdMemSize)
    {bs1 bs2 : List (BitVec 8)} (h1 : bs1.length = sz.bytes) :
    AtomSep.decodeSimdSizedPure sz (bs1 ++ bs2) 0 = AtomSep.decodeSimdSizedPure sz bs1 0 := by
  have hl : ∀ i, i < bs1.length → (bs1 ++ bs2)[i]? = bs1[i]? :=
    fun _ hi => getElem?_append_left_of_lt hi
  cases sz <;> simp only [SimdMemSize.bytes] at h1
  · simp [AtomSep.decodeSimdSizedPure, List.getD, hl 0 (by omega)]
  · simp [AtomSep.decodeSimdSizedPure, AsmCore.word16OfBytesLE,
      hl 0 (by omega), hl 1 (by omega)]
  · simp [AtomSep.decodeSimdSizedPure, AsmCore.word32OfBytesLE,
      hl 0 (by omega), hl 1 (by omega), hl 2 (by omega), hl 3 (by omega)]
  · simp only [AtomSep.decodeSimdSizedPure, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE]
    have hg : ∀ i, i < 8 → (bs1 ++ bs2)[i]? = bs1[i]? := fun i hi => hl i (by omega)
    simp [hg]
  · simp only [AtomSep.decodeSimdSizedPure, AsmCore.word128OfBytesLE, AsmCore.word64OfBytesLE,
      AsmCore.word32OfBytesLE]
    have hg : ∀ i, i < 16 → (bs1 ++ bs2)[i]? = bs1[i]? := fun i hi => hl i (by omega)
    simp [hg]

private theorem decodeSimdSizedPure_append_step (sz : SimdMemSize)
    {bs1 bs2 : List (BitVec 8)} (h1 : bs1.length = sz.bytes) :
    AtomSep.decodeSimdSizedPure sz (bs1 ++ bs2) sz.bytes = AtomSep.decodeSimdSizedPure sz bs2 0 := by
  rw [← h1]
  have hg : ∀ j : Nat, (bs1 ++ bs2)[bs1.length + j]? = bs2[j]? :=
    getElem?_append_right_add
  have h0 : (bs1 ++ bs2)[bs1.length]? = bs2[0]? := by
    simpa using hg 0
  cases sz
  · simp [AtomSep.decodeSimdSizedPure, List.getD, h0]
  · simp [AtomSep.decodeSimdSizedPure, AsmCore.word16OfBytesLE, h0, hg]
  · simp [AtomSep.decodeSimdSizedPure, AsmCore.word32OfBytesLE, h0, hg]
  · simp [AtomSep.decodeSimdSizedPure, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE,
      Nat.add_assoc, h0, hg]
  · simp [AtomSep.decodeSimdSizedPure, AsmCore.word128OfBytesLE, AsmCore.word64OfBytesLE,
      AsmCore.word32OfBytesLE, Nat.add_assoc, h0, hg]

private theorem wpOp_isaRaw_ditSafe_elim (lm : LeakModel) (envCtx : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (r : RawId) (eff : RawEffect) (retTy : Ty) (argVar : VarId) (env : List Val)
    (outVal : Val) (k : List Val → AtomSep.SepProp)
    (hTab : arm64RawTable r = some (eff, .ditSafe, [retTy]))
    (hRel : arm64RawRel cfg r [envGet env argVar] [outVal]) :
    wpOp arm64V4Arch lm envCtx cfg ab onExit (.isaRaw r [argVar]) env k ⊢
      k (outVal :: env) := by
  have hwp :
      wpOp arm64V4Arch lm envCtx cfg ab onExit (.isaRaw r [argVar]) env k =
        (∀ₛ outs : List Val,
          ⌜arm64RawRel cfg r [envGet env argVar] outs ∧ outs.length = 1⌝ -∗
            k (outs.reverse ++ env)) := by
    cases lm <;> simp only [wpOp, arm64V4Arch, arm64IslandSpec_table, arm64IslandSpec_rawRel,
      hTab, envGetList, List.map, List.length_singleton] <;>
      exact AtomSep.emp_sepConj _
  rw [hwp]
  refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ [outVal]) ?_
  have hPure :
      (⌜arm64RawRel cfg r [envGet env argVar] [outVal] ∧ ([outVal] : List Val).length = 1⌝ -∗
        k ([outVal].reverse ++ env)) ⊢
      (⌜arm64RawRel cfg r [envGet env argVar] [outVal] ∧ ([outVal] : List Val).length = 1⌝ ∗
        (⌜arm64RawRel cfg r [envGet env argVar] [outVal] ∧ ([outVal] : List Val).length = 1⌝ -∗
          k ([outVal].reverse ++ env))) :=
    AtomSep.pure_sepConj_intro_left ⟨hRel, rfl⟩ (AtomSep.Entails.refl _)
  exact AtomSep.Entails.trans hPure (AtomSep.sepImp_mp_symm _ _)

private theorem wpWritable_to_uninit (a : BitVec 64) (n : Nat) :
    wpWritable arm64V4Arch.logic a n ⊢ |==> AtomSep.ptsToUninit a n := by
  change (AtomSep.ptsToUninit a n ∨ₛ
    ∃ₛ oldBs : List (BitVec 8), ⌜oldBs.length = n⌝ ∗ AtomSep.ptsTo a .full oldBs) ⊢ _
  refine AtomSep.sepOr_elim ?_ ?_
  · exact AtomSep.bupd_intro _
  · refine AtomSep.sepExists_elim fun oldBs => ?_
    refine AtomSep.pure_sepConj_elim_left fun hlen => ?_
    rw [← hlen]
    exact AtomSep.ptsTo_uninit_of_full a oldBs

private theorem wpWritable_pair_to_combined (a : BitVec 64) (n m : Nat) (h : n + m ≤ 2 ^ 64) :
    (wpWritable arm64V4Arch.logic a n ∗
      wpWritable arm64V4Arch.logic (a + BitVec.ofNat 64 n) m) ⊢
      |==> wpWritable arm64V4Arch.logic a (n + m) := by
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono (wpWritable_to_uninit a n)
      (wpWritable_to_uninit (a + BitVec.ofNat 64 n) m)) ?_
  refine AtomSep.Entails.trans (AtomSep.bupd_sepConj _ _) ?_
  rw [← AtomSep.ptsToUninit_add h]
  refine AtomSep.bupd_mono ?_
  exact AtomSep.sepOr_intro_left _ _

private theorem envGet_cons_zero (v : Val) (env : List Val) :
    envGet (v :: env) 0 = v := rfl

private theorem envGet_cons_succ (v : Val) (env : List Val) (i : VarId) :
    envGet (v :: env) (i + 1) = envGet env i := rfl

private theorem envGet_append_add (vs env : List Val) (v : VarId) :
    envGet (vs ++ env) (v + vs.length) = envGet env v := by
  simp only [envGet, List.getD]
  have hge : vs.length ≤ v + vs.length := Nat.le_add_left vs.length v
  rw [List.getElem?_append_right hge, Nat.add_sub_cancel]

private theorem wpOps_nil_arm64 {lm : LeakModel} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {env : List Val} {cont : List Val → AtomSep.SepProp} :
    wpOps arm64V4Arch lm envCtx cfg ab onExit [] env cont = cont env := rfl

private theorem wpOps_append_arm64 {lm : LeakModel} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ops1 ops2 : List Op} {env : List Val} {cont : List Val → AtomSep.SepProp} :
    wpOps arm64V4Arch lm envCtx cfg ab onExit (ops1 ++ ops2) env cont =
      wpOps arm64V4Arch lm envCtx cfg ab onExit ops1 env
        (fun env' => wpOps arm64V4Arch lm envCtx cfg ab onExit ops2 env' cont) :=
  wpOps_append arm64V4Arch lm envCtx cfg ab onExit ops1 ops2 env cont

private theorem wpOps_pure_cons {lm : LeakModel} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pop : CorePureOp} {args : List VarId} {rest : List Op} {env : List Val}
    {cont : List Val → AtomSep.SepProp}
    (hNonDiv : pop.isDiv = false) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit (.pure pop args :: rest) env cont =
      wpOps arm64V4Arch lm envCtx cfg ab onExit rest
        (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) pop
          (envGetList env args) :: env)
        cont := by
  simp only [wpOps]
  exact wpOp_pure_nonDiv_eq arm64V4Arch lm envCtx cfg ab onExit pop args env _ hNonDiv

private theorem lookupRegOps_wp (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (locMap : LocMap Arm64Loc) (r : Reg) (ops : List Op) (k : Nat) (v : VarId)
    (env : List Val) (s : _root_.Arm64.State) (cont : List Val → AtomSep.SepProp)
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s)
    (hLk : lookupRegOps locMap r = some (ops, k, v)) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit ops env cont ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = k ∧ envGet (pushed ++ env) v = .int .w64 (s.readReg64 r)⌝ ∗
          cont (pushed ++ env) := by
  cases r with
  | xzr =>
    simp [lookupRegOps] at hLk
    rcases hLk with ⟨rfl, rfl, rfl⟩
    rw [wpOps_pure_cons (pop := .const .w64 0#64) rfl]
    simp only [wpOps, evalCorePureOp]
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ [.int .w64 0#64])
    exact AtomSep.pure_sepConj_intro_left ⟨rfl, rfl⟩ (AtomSep.Entails.refl _)
  | sp =>
    simp only [lookupRegOps, arm64RegOrSpLoc?] at hLk
    cases hFind : @LocMap.lookup Arm64Loc arm64LocDecEq locMap .sp with
    | none => simp [hFind] at hLk
    | some idx =>
      simp [hFind] at hLk
      rcases hLk with ⟨rfl, rfl, rfl⟩
      have hEq := hMatch .sp idx hFind
      rw [Arm64Loc.readLoc_sp_eq_readReg64] at hEq
      simp only [wpOps]
      refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ [])
      exact AtomSep.pure_sepConj_intro_left ⟨rfl, hEq.symm⟩ (AtomSep.Entails.refl _)
  | gpr idx =>
    simp only [lookupRegOps, arm64RegOrSpLoc?] at hLk
    by_cases hlt : idx.toNat < 31
    · simp only [hlt, ↓reduceDIte] at hLk
      cases hFind : @LocMap.lookup Arm64Loc arm64LocDecEq locMap (.x ⟨idx.toNat, hlt⟩) with
      | none => simp [hFind] at hLk
      | some vIdx =>
        simp [hFind] at hLk
        rcases hLk with ⟨rfl, rfl, rfl⟩
        have hEq := hMatch (.x ⟨idx.toNat, hlt⟩) vIdx hFind
        rw [Arm64Loc.readLoc_x_eq_readReg64] at hEq
        have hBv : BitVec.ofNat 5 idx.toNat = idx := by
          ext i hi
          simp
        rw [hBv] at hEq
        simp only [wpOps]
        refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ [])
        exact AtomSep.pure_sepConj_intro_left ⟨rfl, hEq.symm⟩ (AtomSep.Entails.refl _)
    · simp [hlt] at hLk

private theorem spAlignAssertOps_wp (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (spVar : VarId) (spVal : BitVec 64) (env : List Val) (cont : List Val → AtomSep.SepProp)
    (hSp : envGet env spVar = .int .w64 spVal) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit (spAlignAssertOps spVar) env cont ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = 4 ∧ ((spVal &&& 0xf#64) == 0#64) = true⌝ ∗
          cont (pushed ++ env) := by
  simp only [spAlignAssertOps, wpOps_pure_cons, CorePureOp.isDiv, BinOp.isDiv,
    evalCorePureOp, envGetList, List.map, argAt, envGet_cons_zero, envGet_cons_succ, hSp,
    Val.asInt_int, evalBinOp, evalCmpPred, wpOps, wpOp, Val.asBool]
  refine AtomSep.pure_sepConj_elim_left fun hAl => ?_
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _
    [ .bool ((spVal &&& 15#64) == 0#64)
    , .int .w64 0#64
    , .int .w64 (spVal &&& 15#64)
    , .int .w64 15#64 ])
  exact AtomSep.pure_sepConj_intro_left ⟨rfl, hAl⟩ (AtomSep.Entails.refl _)

private theorem baseSpOps_wp (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (base : Reg) (bVar : VarId) (env : List Val) (s : _root_.Arm64.State)
    (cont : List Val → AtomSep.SepProp)
    (hBase : envGet env bVar = .int .w64 (s.readReg64 base)) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit (baseSpOps base bVar).1 env cont ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = (baseSpOps base bVar).2.1 ∧ checkRegSPAligned s base = true ∧
          envGet (pushed ++ env) (baseSpOps base bVar).2.2 = .int .w64 (s.readReg64 base)⌝ ∗
          cont (pushed ++ env) := by
  cases base with
  | sp =>
    simp only [baseSpOps]
    refine AtomSep.Entails.trans
      (spAlignAssertOps_wp lm envCtx cfg ab onExit bVar (s.readReg64 .sp) env cont hBase) ?_
    refine AtomSep.sepExists_elim fun pushed => ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨hlen, hAl⟩ => ?_
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ pushed)
    have hV : envGet (pushed ++ env) (bVar + 4) = .int .w64 (s.readReg64 .sp) := by
      rw [← hlen, envGet_append_add, hBase]
    exact AtomSep.pure_sepConj_intro_left ⟨hlen, hAl, hV⟩ (AtomSep.Entails.refl _)
  | xzr =>
    simp only [baseSpOps, wpOps]
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ [])
    exact AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, hBase⟩ (AtomSep.Entails.refl _)
  | gpr idx =>
    simp only [baseSpOps, wpOps]
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ [])
    exact AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, hBase⟩ (AtomSep.Entails.refl _)

private theorem sepExists_pushed (P : List Val → Prop) (cont : List Val → AtomSep.SepProp)
    (env pushed : List Val) (hP : P pushed) :
    cont (pushed ++ env) ⊢ ∃ₛ p : List Val, ⌜P p⌝ ∗ cont (p ++ env) :=
  AtomSep.Entails.trans (AtomSep.pure_sepConj_intro_left hP (AtomSep.Entails.refl _))
    (AtomSep.sepExists_intro (fun p => ⌜P p⌝ ∗ cont (p ++ env)) pushed)

private theorem extendIdxOps_wp (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (idxVar : VarId) (idxVal : BitVec 64) (ext : ExtendType) (amount : Nat)
    (hAmt : amount < 64) (env : List Val) (cont : List Val → AtomSep.SepProp)
    (hIdx : envGet env idxVar = .int .w64 idxVal) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit (extendIdxOps idxVar ext amount).1 env cont ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = (extendIdxOps idxVar ext amount).2.1 ∧
          envGet (pushed ++ env) (extendIdxOps idxVar ext amount).2.2 =
            .int .w64 (extendVal .W64 idxVal ext amount)⌝ ∗
          cont (pushed ++ env) := by
  have hShl : ∀ (v : BitVec 64),
      (v <<< ((BitVec.ofNat 64 amount).toNat % 64)) = (v <<< amount) := by
    intro v
    have hMod : (BitVec.ofNat 64 amount).toNat % 64 = amount := by
      rw [BitVec.toNat_ofNat]
      have : amount % 2 ^ 64 = amount := Nat.mod_eq_of_lt (by omega)
      rw [this]
      exact Nat.mod_eq_of_lt hAmt
    rw [hMod]
  have hStep : ∀ (v : BitVec 64) (e : List Val) (iv : VarId) (hE : envGet e iv = .int .w64 v),
      wpOps arm64V4Arch lm envCtx cfg ab onExit
        [Op.pure (.const .w64 (BitVec.ofNat 64 amount)) [],
         Op.pure (.bin .shl .w64) [iv + 1, 0]] e cont =
        cont (.int .w64 (v <<< amount) :: .int .w64 (BitVec.ofNat 64 amount) :: e) := by
    intro v e iv hE
    rw [wpOps_pure_cons (pop := .const .w64 (BitVec.ofNat 64 amount)) rfl]
    rw [wpOps_pure_cons (pop := .bin .shl .w64) rfl]
    simp only [wpOps, evalCorePureOp, envGetList, List.map, argAt, envGet_cons_zero,
      envGet_cons_succ, hE, Val.asInt_int, evalBinOp, W.bits, hShl]
  cases ext <;> by_cases ha : amount = 0
  all_goals
    simp only [extendIdxOps, extendVal, ha, beq_self_eq_true, beq_iff_eq, ↓reduceIte]
    try rw [wpOps_append_arm64]
    try (rw [wpOps_pure_cons (pop := .trunc _ _) rfl];
         try rw [wpOps_pure_cons (pop := .zext _ _) rfl];
         try rw [wpOps_pure_cons (pop := .sext _ _) rfl])
    try rw [wpOps_nil_arm64]
    try simp only [evalCorePureOp, envGetList, List.map, argAt, envGet_cons_zero, hIdx,
      Val.asInt_int, W.bits]
  all_goals first
    | (rw [hStep _ _ 0 rfl];
       exact sepExists_pushed _ cont env [_, _, _, _] ⟨rfl, rfl⟩)
    | (rw [hStep _ _ idxVar hIdx];
       exact sepExists_pushed _ cont env [_, _] ⟨rfl, rfl⟩)
    | exact sepExists_pushed _ cont env [] ⟨rfl, by simpa [BitVec.shiftLeft_zero] using hIdx⟩
    | exact sepExists_pushed _ cont env [_, _] ⟨rfl, by simp [BitVec.shiftLeft_zero]⟩

private theorem checkSpillDemotePrefix_wp (lm : LeakModel) (envCtx : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (st : Arm64StepState) (spVar : VarId) (imm : BitVec 64) (accessW : MemW)
    (ops : List Op) (res : AddrCheckRes) (env : List Val) (s : _root_.Arm64.State)
    (cont : List Val → AtomSep.SepProp)
    (hSp : envGet env spVar = .int .w64 s.sp)
    (hChk : checkSpillDemotePrefix st spVar imm accessW ops = some res) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit ops env cont ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = res.pushed ∧
          checkRegSPAligned s .sp = true ∧
          envGet (pushed ++ env) res.eaVar = .int .w64 (s.sp + imm) ∧
          res.wbVar? = none⌝ ∗
          wpOps arm64V4Arch lm envCtx cfg ab onExit res.restOps (pushed ++ env) cont := by
  unfold checkSpillDemotePrefix at hChk
  split at hChk
  · rename_i slot slotOff rest
    split at hChk
    · dsimp only at hChk
      split at hChk
      · rename_i _ hPref
        simp only [Option.some.injEq] at hChk
        subst hChk
        rw [arm64OpsEq_iff] at hPref
        let expectedTail : List Op :=
          [ Op.pure (.const .w64 imm) []
          , Op.pure (.bin .add .w64) [spVar + 2, 0]
          , Op.pure (.cmp .eq .w64) [2, 0]
          , Op.assert 0] ++ spAlignAssertOps (spVar + 4)
        have hSplit : rest = expectedTail ++ rest.drop expectedTail.length := by
          have ht := (List.take_append_drop expectedTail.length rest).symm
          dsimp only [expectedTail] at ht ⊢
          rwa [hPref] at ht
        rw [wpOps_pure_cons (pop := .allocaAddr slot slotOff) rfl]
        have hLhs :
            wpOps arm64V4Arch lm envCtx cfg ab onExit rest
              (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
                (.allocaAddr slot slotOff) (envGetList env []) :: env) cont =
            wpOps arm64V4Arch lm envCtx cfg ab onExit
              ([ Op.pure (.const .w64 imm) []
               , Op.pure (.bin .add .w64) [spVar + 2, 0]
               , Op.pure (.cmp .eq .w64) [2, 0]
               , Op.assert 0] ++
               (spAlignAssertOps (spVar + 4) ++ rest.drop expectedTail.length))
              (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
                (.allocaAddr slot slotOff) (envGetList env []) :: env) cont := by
          conv => lhs; rw [hSplit]
          simp only [expectedTail, List.append_assoc]
        rw [hLhs]
        simp only [wpOps_append_arm64]
        rw [wpOps_pure_cons (pop := .const .w64 imm) rfl]
        rw [wpOps_pure_cons (pop := .bin .add .w64) rfl]
        rw [wpOps_pure_cons (pop := .cmp .eq .w64) rfl]
        simp only [evalCorePureOp, envGetList, List.map, argAt, envGet_cons_zero,
          envGet_cons_succ, hSp, Val.asInt_int, evalBinOp, evalCmpPred, wpOps, wpOp, Val.asBool]
        refine AtomSep.pure_sepConj_elim_left fun hEq => ?_
        have hEqBv : ab slot + BitVec.ofInt 64 slotOff = s.sp + imm := by
          simpa [beq_iff_eq] using hEq
        let pfx : List Val :=
          [ .bool ((ab slot + BitVec.ofInt 64 slotOff) == s.sp + imm)
          , .int .w64 (s.sp + imm)
          , .int .w64 imm
          , .int .w64 (ab slot + BitVec.ofInt 64 slotOff) ]
        let midEnv : List Val := pfx ++ env
        have hSp4 : envGet midEnv (spVar + 4) = .int .w64 s.sp := hSp
        refine AtomSep.Entails.trans
          (spAlignAssertOps_wp lm envCtx cfg ab onExit (spVar + 4) s.sp midEnv _ hSp4) ?_
        refine AtomSep.sepExists_elim fun pushed2 => ?_
        refine AtomSep.pure_sepConj_elim_left fun ⟨hlen2, hAl⟩ => ?_
        refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ (pushed2 ++ pfx))
        have hLenTot : (pushed2 ++ pfx).length = 8 := by simp [pfx, hlen2]
        have hEa : envGet (pushed2 ++ (pfx ++ env)) 7 = .int .w64 (s.sp + imm) := by
          have h7 : 7 = 3 + pushed2.length := by omega
          rw [h7, envGet_append_add]
          simp [pfx, hEqBv]
        rw [List.append_assoc]
        exact AtomSep.pure_sepConj_intro_left ⟨hLenTot, hAl, hEa, trivial⟩
          (AtomSep.Entails.refl _)
      · simp at hChk
    · simp at hChk
  · simp at hChk

private theorem matchOpsPrefix_split {ops pref : List Op} {k : Nat} {eaVar : VarId}
    {wb? : Option VarId} {res : AddrCheckRes}
    (h : matchOpsPrefix ops pref k eaVar wb? = some res) :
    ops = pref ++ res.restOps ∧ res.pushed = k ∧ res.eaVar = eaVar ∧ res.wbVar? = wb? := by
  unfold matchOpsPrefix at h
  split at h
  · rename_i hEq
    simp only [Option.some.injEq] at h
    subst h
    rw [arm64OpsEq_iff] at hEq
    refine ⟨?_, rfl, rfl, rfl⟩
    have ht := (List.take_append_drop pref.length ops).symm
    rwa [hEq] at ht
  · simp at h

private theorem checkAddrOps_wp (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (st : Arm64StepState) (addr : AddrMode) (accessW : MemW) (ops : List Op)
    (res : AddrCheckRes) (env : List Val) (s : _root_.Arm64.State)
    (cont : List Val → AtomSep.SepProp)
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s)
    (hChk : checkAddrOps st addr accessW ops = some res) :
    let rb := AtomSep.MachineRegs.ofState s
    wpOps arm64V4Arch lm envCtx cfg ab onExit ops env cont ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = res.pushed ∧
          AtomSep.checkAddrSPAlignedPure rb addr = true ∧
          envGet (pushed ++ env) res.eaVar = .int .w64 (AtomSep.evalAddrModePure rb addr).1 ∧
          (∀ wbV, res.wbVar? = some wbV →
            ∃ base newBase, (AtomSep.evalAddrModePure rb addr).2 = some (base, newBase) ∧
              envGet (pushed ++ env) wbV = .int .w64 newBase)⌝ ∗
          wpOps arm64V4Arch lm envCtx cfg ab onExit res.restOps (pushed ++ env) cont := by
  simp only [AtomSep.checkAddrSPAlignedPure_ofState, AtomSep.evalAddrModePure_ofState]
  have hBaseAdd :
      ∀ (base : Reg) (imm : BitVec 64) (bOps : List Op) (kb : Nat) (bVar : VarId)
        (hLk : lookupRegOps st.locMap base = some (bOps, kb, bVar)),
      let (spOps, ks, bVar1) := baseSpOps base bVar
      wpOps arm64V4Arch lm envCtx cfg ab onExit
        (bOps ++ spOps ++
          [Op.pure (.const .w64 imm) [], Op.pure (.bin .add .w64) [bVar1 + 1, 0]]) env
        (fun env' => wpOps arm64V4Arch lm envCtx cfg ab onExit res.restOps env' cont) ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = kb + ks + 2 ∧
          checkRegSPAligned s base = true ∧
          envGet (pushed ++ env) 0 = .int .w64 (s.readReg64 base + imm) ∧
          envGet (pushed ++ env) (bVar1 + 2) = .int .w64 (s.readReg64 base)⌝ ∗
          wpOps arm64V4Arch lm envCtx cfg ab onExit res.restOps (pushed ++ env) cont := by
    intro base imm bOps kb bVar hLk
    dsimp only
    rw [wpOps_append_arm64, wpOps_append_arm64]
    refine AtomSep.Entails.trans (lookupRegOps_wp lm envCtx cfg ab onExit st.locMap base bOps kb bVar env s _ hMatch hLk) ?_
    refine AtomSep.sepExists_elim fun p1 => ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨hp1, hb1⟩ => ?_
    refine AtomSep.Entails.trans (baseSpOps_wp lm envCtx cfg ab onExit base bVar (p1 ++ env) s _ hb1) ?_
    refine AtomSep.sepExists_elim fun p2 => ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨hp2, hsp, hb2⟩ => ?_
    rw [wpOps_pure_cons (pop := .const .w64 imm) rfl]
    rw [wpOps_pure_cons (pop := .bin .add .w64) rfl]
    simp only [wpOps, evalCorePureOp, envGetList, List.map, argAt, envGet_cons_zero,
      envGet_cons_succ, hb2, Val.asInt_int, evalBinOp]
    let pushed := [.int .w64 (s.readReg64 base + imm), .int .w64 imm] ++ p2 ++ p1
    have hEnvEq :
        .int .w64 (s.readReg64 base + imm) :: .int .w64 imm :: (p2 ++ (p1 ++ env)) =
          pushed ++ env := by
      simp [pushed, List.append_assoc]
    rw [hEnvEq]
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ pushed)
    have hLen : pushed.length = kb + (baseSpOps base bVar).2.1 + 2 := by
      simp [pushed, hp1, hp2]; omega
    have h0 : envGet (pushed ++ env) 0 = .int .w64 (s.readReg64 base + imm) := by
      simp [pushed]
    have hB : envGet (pushed ++ env) ((baseSpOps base bVar).2.2 + 2) = .int .w64 (s.readReg64 base) := by
      rw [← hEnvEq, envGet_cons_succ, envGet_cons_succ, hb2]
    exact AtomSep.pure_sepConj_intro_left ⟨hLen, hsp, h0, hB⟩ (AtomSep.Entails.refl _)
  have hOffsetCase :
      ∀ (base : Reg) (imm : BitVec 64),
      (match lookupRegOps st.locMap base with
       | none => none
       | some (bOps, kb, bVar) =>
         let spillRes? := match base with
           | .sp => checkSpillDemotePrefix st bVar imm accessW ops
           | _ => none
         match spillRes? with
         | some r => some r
         | none =>
           let (spOps, ks, bVar1) := baseSpOps base bVar
           let basePref := bOps ++ spOps
           let addPref := basePref ++
             [Op.pure (.const .w64 imm) [], Op.pure (.bin .add .w64) [bVar1 + 1, 0]]
           if imm == 0#64 then
             match matchOpsPrefix ops basePref (kb + ks) bVar1 none with
             | some r => some r
             | none => matchOpsPrefix ops addPref (kb + ks + 2) 0 none
           else matchOpsPrefix ops addPref (kb + ks + 2) 0 none) = some res →
      wpOps arm64V4Arch lm envCtx cfg ab onExit ops env cont ⊢
        ∃ₛ pushed : List Val,
          ⌜pushed.length = res.pushed ∧
            checkRegSPAligned s base = true ∧
            envGet (pushed ++ env) res.eaVar = .int .w64 (s.readReg64 base + imm) ∧
            (∀ wbV, res.wbVar? = some wbV →
              ∃ base' newBase, (none : Option (Reg × BitVec 64)) = some (base', newBase) ∧
                envGet (pushed ++ env) wbV = .int .w64 newBase)⌝ ∗
            wpOps arm64V4Arch lm envCtx cfg ab onExit res.restOps (pushed ++ env) cont := by
    intro base imm hOff
    cases hLk : lookupRegOps st.locMap base with
    | none => simp [hLk] at hOff
    | some p =>
      rcases p with ⟨bOps, kb, bVar⟩
      simp only [hLk] at hOff
      cases hSpill : (match base with | .sp => checkSpillDemotePrefix st bVar imm accessW ops | _ => none) with
      | some rSpill =>
        rw [hSpill] at hOff
        simp only [Option.some.injEq] at hOff
        subst rSpill
        cases base with
        | sp =>
          simp only at hSpill
          have hSpVar : envGet env bVar = .int .w64 s.sp := by
            simp only [lookupRegOps, arm64RegOrSpLoc?] at hLk
            cases hFind : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap .sp with
            | none => simp [hFind] at hLk
            | some idx =>
              simp [hFind] at hLk
              rcases hLk with ⟨rfl, rfl, rfl⟩
              have hEq := hMatch .sp idx hFind
              rw [Arm64Loc.readLoc_sp_eq_readReg64] at hEq
              exact hEq.symm
          refine AtomSep.Entails.trans
            (checkSpillDemotePrefix_wp lm envCtx cfg ab onExit st bVar imm accessW ops res env s cont hSpVar hSpill) ?_
          refine AtomSep.sepExists_elim fun pushed => ?_
          refine AtomSep.pure_sepConj_elim_left fun ⟨hlen, hAl, hEa, hWb⟩ => ?_
          refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ pushed)
          exact AtomSep.pure_sepConj_intro_left
            ⟨hlen, hAl, hEa, fun _ h => by simp [hWb] at h⟩ (AtomSep.Entails.refl _)
        | xzr => simp at hSpill
        | gpr _ => simp at hSpill
      | none =>
        rw [hSpill] at hOff
        dsimp only at hOff
        by_cases hImm0 : imm = 0#64
        · simp only [hImm0, beq_self_eq_true, ↓reduceIte] at hOff
          cases hM0 : matchOpsPrefix ops (bOps ++ (baseSpOps base bVar).1) (kb + (baseSpOps base bVar).2.1) (baseSpOps base bVar).2.2 none with
          | some r0 =>
            rw [hM0] at hOff
            simp only [Option.some.injEq] at hOff
            subst r0
            rcases matchOpsPrefix_split hM0 with ⟨hOpsEq, hPush, hEaV, hWbV⟩
            rw [hOpsEq, wpOps_append_arm64, wpOps_append_arm64]
            refine AtomSep.Entails.trans (lookupRegOps_wp lm envCtx cfg ab onExit st.locMap base bOps kb bVar env s _ hMatch hLk) ?_
            refine AtomSep.sepExists_elim fun p1 => ?_
            refine AtomSep.pure_sepConj_elim_left fun ⟨hp1, hb1⟩ => ?_
            refine AtomSep.Entails.trans (baseSpOps_wp lm envCtx cfg ab onExit base bVar (p1 ++ env) s _ hb1) ?_
            refine AtomSep.sepExists_elim fun p2 => ?_
            refine AtomSep.pure_sepConj_elim_left fun ⟨hp2, hsp, hb2⟩ => ?_
            rw [← List.append_assoc]
            refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ (p2 ++ p1))
            have hLen : (p2 ++ p1).length = res.pushed := by
              simp only [List.length_append, hPush, hp1, hp2]; omega
            have hEa : envGet ((p2 ++ p1) ++ env) res.eaVar = .int .w64 (s.readReg64 base + imm) := by
              rw [hEaV, hImm0, BitVec.add_zero, List.append_assoc]
              exact hb2
            exact AtomSep.pure_sepConj_intro_left ⟨hLen, hsp, hEa, fun _ h => by simp [hWbV] at h⟩
              (AtomSep.Entails.refl _)
          | none =>
            rw [hM0] at hOff
            rcases matchOpsPrefix_split hOff with ⟨hOpsEq, hPush, hEaV, hWbV⟩
            rw [hOpsEq, wpOps_append_arm64]
            refine AtomSep.Entails.trans (hBaseAdd base 0#64 bOps kb bVar hLk) ?_
            refine AtomSep.sepExists_elim fun pushed => ?_
            refine AtomSep.pure_sepConj_elim_left fun ⟨hlen, hsp, h0, _⟩ => ?_
            refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ pushed)
            rw [hPush, hEaV, hImm0]
            exact AtomSep.pure_sepConj_intro_left ⟨hlen, hsp, h0, fun _ h => by simp [hWbV] at h⟩
              (AtomSep.Entails.refl _)
        · simp only [beq_iff_eq, hImm0, ↓reduceIte] at hOff
          rcases matchOpsPrefix_split hOff with ⟨hOpsEq, hPush, hEaV, hWbV⟩
          rw [hOpsEq, wpOps_append_arm64]
          refine AtomSep.Entails.trans (hBaseAdd base imm bOps kb bVar hLk) ?_
          refine AtomSep.sepExists_elim fun pushed => ?_
          refine AtomSep.pure_sepConj_elim_left fun ⟨hlen, hsp, h0, _⟩ => ?_
          refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ pushed)
          rw [hPush, hEaV]
          exact AtomSep.pure_sepConj_intro_left ⟨hlen, hsp, h0, fun _ h => by simp [hWbV] at h⟩
            (AtomSep.Entails.refl _)
  cases addr with
  | Offset base imm =>
    simpa [checkAddrOps, checkAddrSPAligned, evalAddrMode, AddrMode.baseReg] using hOffsetCase base imm hChk
  | UnscaledOffset base imm =>
    simpa [checkAddrOps, checkAddrSPAligned, evalAddrMode, AddrMode.baseReg] using hOffsetCase base imm hChk
  | PreIndex base imm =>
    simp only [checkAddrOps] at hChk
    cases hLk : lookupRegOps st.locMap base with
    | none => simp [hLk] at hChk
    | some p =>
      rcases p with ⟨bOps, kb, bVar⟩
      simp only [hLk] at hChk
      rcases matchOpsPrefix_split hChk with ⟨hOpsEq, hPush, hEaV, hWbV⟩
      rw [hOpsEq, wpOps_append_arm64]
      refine AtomSep.Entails.trans (hBaseAdd base imm bOps kb bVar hLk) ?_
      refine AtomSep.sepExists_elim fun pushed => ?_
      refine AtomSep.pure_sepConj_elim_left fun ⟨hlen, hsp, h0, _⟩ => ?_
      refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ pushed)
      refine AtomSep.pure_sepConj_intro_left ?_ (AtomSep.Entails.refl _)
      refine ⟨by rw [hPush]; exact hlen, hsp, by simpa [evalAddrMode, hEaV] using h0, ?_⟩
      intro wbV hW
      rw [hWbV] at hW
      simp only [Option.some.injEq] at hW
      subst hW
      exact ⟨base, s.readReg64 base + imm, rfl, h0⟩
  | PostIndex base imm =>
    simp only [checkAddrOps] at hChk
    cases hLk : lookupRegOps st.locMap base with
    | none => simp [hLk] at hChk
    | some p =>
      rcases p with ⟨bOps, kb, bVar⟩
      simp only [hLk] at hChk
      rcases matchOpsPrefix_split hChk with ⟨hOpsEq, hPush, hEaV, hWbV⟩
      rw [hOpsEq, wpOps_append_arm64]
      refine AtomSep.Entails.trans (hBaseAdd base imm bOps kb bVar hLk) ?_
      refine AtomSep.sepExists_elim fun pushed => ?_
      refine AtomSep.pure_sepConj_elim_left fun ⟨hlen, hsp, h0, hB⟩ => ?_
      refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ pushed)
      refine AtomSep.pure_sepConj_intro_left ?_ (AtomSep.Entails.refl _)
      refine ⟨by rw [hPush]; exact hlen, hsp, ?_, ?_⟩
      · rw [hEaV]; exact hB
      · intro wbV hW
        rw [hWbV] at hW
        simp only [Option.some.injEq] at hW
        subst hW
        exact ⟨base, s.readReg64 base + imm, rfl, h0⟩
  | RegOffset base index ext amount =>
    simp only [checkAddrOps] at hChk
    by_cases hAmt : amount < 64
    · simp only [hAmt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
      cases hLkB : lookupRegOps st.locMap base with
      | none => simp [hLkB] at hChk
      | some pb =>
        rcases pb with ⟨bOps, kb, bVar⟩
        cases hLkI : lookupRegOps st.locMap index with
        | none => simp [hLkB, hLkI] at hChk
        | some pi =>
          rcases pi with ⟨iOps, ki, iVar0⟩
          simp only [hLkB, hLkI] at hChk
          rcases matchOpsPrefix_split hChk with ⟨hOpsEq, hPush, hEaV, hWbV⟩
          rw [hOpsEq]
          simp only [wpOps_append_arm64]
          refine AtomSep.Entails.trans
            (lookupRegOps_wp lm envCtx cfg ab onExit st.locMap base bOps kb bVar env s _ hMatch hLkB) ?_
          refine AtomSep.sepExists_elim fun p1 => ?_
          refine AtomSep.pure_sepConj_elim_left fun ⟨hp1, hb1⟩ => ?_
          refine AtomSep.Entails.trans
            (baseSpOps_wp lm envCtx cfg ab onExit base bVar (p1 ++ env) s _ hb1) ?_
          refine AtomSep.sepExists_elim fun p2 => ?_
          refine AtomSep.pure_sepConj_elim_left fun ⟨hp2, hsp, hb2⟩ => ?_
          have hLkI_env : ∀ (contI : List Val → AtomSep.SepProp),
              wpOps arm64V4Arch lm envCtx cfg ab onExit iOps (p2 ++ (p1 ++ env)) contI ⊢
                ∃ₛ p3 : List Val,
                  ⌜p3.length = ki ∧
                    envGet (p3 ++ (p2 ++ (p1 ++ env)))
                      (if (ki == 0) = true then iVar0 + kb + (baseSpOps base bVar).2.1 else iVar0) =
                      .int .w64 (s.readReg64 index)⌝ ∗
                    contI (p3 ++ (p2 ++ (p1 ++ env))) := by
            intro contI
            cases index with
            | xzr =>
              simp [lookupRegOps] at hLkI
              rcases hLkI with ⟨rfl, rfl, rfl⟩
              rw [wpOps_pure_cons (pop := .const .w64 0#64) rfl]
              simp only [wpOps, evalCorePureOp]
              refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ [.int .w64 0#64])
              exact AtomSep.pure_sepConj_intro_left ⟨rfl, rfl⟩ (AtomSep.Entails.refl _)
            | sp =>
              simp only [lookupRegOps, arm64RegOrSpLoc?] at hLkI
              cases hFind : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap .sp with
              | none => simp [hFind] at hLkI
              | some idx =>
                simp [hFind] at hLkI
                rcases hLkI with ⟨rfl, rfl, rfl⟩
                have hEq := hMatch .sp idx hFind
                rw [Arm64Loc.readLoc_sp_eq_readReg64] at hEq
                simp only [wpOps, beq_self_eq_true, ↓reduceIte]
                refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ [])
                have hV : envGet (p2 ++ (p1 ++ env)) (idx + kb + (baseSpOps base bVar).2.1) =
                    .int .w64 (s.readReg64 .sp) := by
                  rw [← List.append_assoc]
                  have hAdd : idx + kb + (baseSpOps base bVar).2.1 = idx + (p2 ++ p1).length := by
                    simp only [List.length_append, hp1, hp2]
                    exact (Nat.add_assoc idx kb _).trans (congrArg (idx + ·) (Nat.add_comm kb _))
                  rw [hAdd, envGet_append_add, hEq.symm]
                exact AtomSep.pure_sepConj_intro_left ⟨rfl, hV⟩ (AtomSep.Entails.refl _)
            | gpr gidx =>
              simp only [lookupRegOps, arm64RegOrSpLoc?] at hLkI
              by_cases hlt : gidx.toNat < 31
              · simp only [hlt, ↓reduceDIte] at hLkI
                cases hFind : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap (.x ⟨gidx.toNat, hlt⟩) with
                | none => simp [hFind] at hLkI
                | some idx =>
                  simp [hFind] at hLkI
                  rcases hLkI with ⟨rfl, rfl, rfl⟩
                  have hEq := hMatch (.x ⟨gidx.toNat, hlt⟩) idx hFind
                  rw [Arm64Loc.readLoc_x_eq_readReg64] at hEq
                  have hBv : BitVec.ofNat 5 gidx.toNat = gidx := by ext i hi; simp
                  rw [hBv] at hEq
                  simp only [wpOps, beq_self_eq_true, ↓reduceIte]
                  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ [])
                  have hV : envGet (p2 ++ (p1 ++ env)) (idx + kb + (baseSpOps base bVar).2.1) =
                      .int .w64 (s.readReg64 (.gpr gidx)) := by
                    rw [← List.append_assoc]
                    have hAdd : idx + kb + (baseSpOps base bVar).2.1 = idx + (p2 ++ p1).length := by
                      simp only [List.length_append, hp1, hp2]
                      exact (Nat.add_assoc idx kb _).trans (congrArg (idx + ·) (Nat.add_comm kb _))
                    rw [hAdd, envGet_append_add, hEq.symm]
                  exact AtomSep.pure_sepConj_intro_left ⟨rfl, hV⟩ (AtomSep.Entails.refl _)
              · simp [hlt] at hLkI
          refine AtomSep.Entails.trans (hLkI_env _) ?_
          refine AtomSep.sepExists_elim fun p3 => ?_
          refine AtomSep.pure_sepConj_elim_left fun ⟨hp3, hi3⟩ => ?_
          let iVar := if (ki == 0) = true then iVar0 + kb + (baseSpOps base bVar).2.1 else iVar0
          refine AtomSep.Entails.trans
            (extendIdxOps_wp lm envCtx cfg ab onExit iVar (s.readReg64 index) ext amount hAmt
              (p3 ++ (p2 ++ (p1 ++ env))) _ hi3) ?_
          refine AtomSep.sepExists_elim fun p4 => ?_
          refine AtomSep.pure_sepConj_elim_left fun ⟨hp4, he4⟩ => ?_
          have hb4 : envGet (p4 ++ (p3 ++ (p2 ++ (p1 ++ env))))
              ((baseSpOps base bVar).2.2 + ki + (extendIdxOps iVar ext amount).2.1) =
              .int .w64 (s.readReg64 base) := by
            rw [← List.append_assoc]
            have hAdd :
                (baseSpOps base bVar).2.2 + ki + (extendIdxOps iVar ext amount).2.1 =
                  (baseSpOps base bVar).2.2 + (p4 ++ p3).length := by
              simp only [List.length_append, hp3, hp4]
              exact (Nat.add_assoc _ ki _).trans (congrArg (_ + ·) (Nat.add_comm ki _))
            rw [hAdd, envGet_append_add, hb2]
          dsimp only [iVar] at hp4 he4 hb4
          rw [wpOps_pure_cons (pop := .bin .add .w64) rfl]
          simp only [wpOps, evalCorePureOp, envGetList, List.map, argAt, List.getD_cons_zero,
            List.getD_cons_succ, hb4, he4, Val.asInt_int, evalBinOp]
          let pushed :=
            .int .w64 (s.readReg64 base + extendVal .W64 (s.readReg64 index) ext amount) ::
              (p4 ++ p3 ++ p2 ++ p1)
          have hEnvEq :
              .int .w64 (s.readReg64 base + extendVal .W64 (s.readReg64 index) ext amount) ::
                (p4 ++ (p3 ++ (p2 ++ (p1 ++ env)))) = pushed ++ env := by
            simp [pushed, List.append_assoc]
          rw [hEnvEq]
          refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ pushed)
          have hLen : pushed.length = res.pushed := by
            simp only [pushed, List.length_cons, List.length_append, hPush, hp1, hp2, hp3, hp4]
            ac_rfl
          have hEa : envGet (pushed ++ env) res.eaVar =
              .int .w64 (s.readReg64 base + extendVal .W64 (s.readReg64 index) ext amount) := by
            simp [pushed, hEaV]
          exact AtomSep.pure_sepConj_intro_left
            ⟨hLen, hsp, hEa, fun _ h => by simp [hWbV] at h⟩ (AtomSep.Entails.refl _)
    · simp [hAmt] at hChk

private theorem arm64ApplyRegs_sp (rb : AtomSep.MachineRegs) (s : _root_.Arm64.State) :
    (arm64ApplyRegs rb s).sp = rb.sp :=
  congrArg AtomSep.MachineRegs.sp (arm64ApplyRegs_ofState rb s)

private theorem readMachineRegs_writeVReg128_same (rb : AtomSep.MachineRegs)
    (vt : VReg) (v : BitVec 128) :
    Arm64Loc.readMachineRegs (rb.writeVReg128 vt v) (Arm64Loc.ofVReg vt) = .v128 v := by
  have hBv : BitVec.ofNat 5 vt.toNat = vt := by ext i hi; simp
  simp [Arm64Loc.readMachineRegs, Arm64Loc.ofVReg, AtomSep.MachineRegs.writeVReg128,
    AtomSep.MachineRegs.readVReg128, hBv]

private theorem readMachineRegs_writeVReg128_other (rb : AtomSep.MachineRegs)
    (vt : VReg) (v : BitVec 128) (l : Arm64Loc) (hne : l ≠ Arm64Loc.ofVReg vt) :
    Arm64Loc.readMachineRegs (rb.writeVReg128 vt v) l = Arm64Loc.readMachineRegs rb l := by
  have hEq : rb = AtomSep.MachineRegs.ofState (arm64ApplyRegs rb default) :=
    (arm64ApplyRegs_ofState rb default).symm
  rw [hEq, ← AtomSep.MachineRegs.ofState_writeVReg128,
    Arm64Loc.readMachineRegs_ofState, Arm64Loc.readMachineRegs_ofState]
  cases l with
  | x _ => rfl
  | sp => rfl
  | flagN => rfl
  | flagZ => rfl
  | flagC => rfl
  | flagV => rfl
  | v n =>
    have hNeBv : ({ toFin := n } : BitVec 5) ≠ vt := by
      intro hE
      apply hne
      simp only [Arm64Loc.ofVReg, Arm64Loc.v.injEq, Fin.ext_iff]
      have hNat := congrArg BitVec.toNat hE
      exact hNat
    simp [Arm64Loc.readLoc, CpuState.writeVReg128, VRegFile.read, VRegFile.write]
    intro hE
    exact absurd hE hNeBv

private theorem readMachineRegs_writeReg64_sp_same (rb : AtomSep.MachineRegs) (v : BitVec 64) :
    Arm64Loc.readMachineRegs (rb.writeReg64 .sp v) .sp = .int .w64 v := rfl

private theorem readMachineRegs_writeReg64_sp_other (rb : AtomSep.MachineRegs) (v : BitVec 64)
    (l : Arm64Loc) (hne : l ≠ .sp) :
    Arm64Loc.readMachineRegs (rb.writeReg64 .sp v) l = Arm64Loc.readMachineRegs rb l := by
  cases l with
  | sp => exact absurd rfl hne
  | x _ => rfl
  | v _ => rfl
  | flagN => rfl
  | flagZ => rfl
  | flagC => rfl
  | flagV => rfl

private theorem readMachineRegs_writeReg64_xzr (rb : AtomSep.MachineRegs) (v : BitVec 64)
    (l : Arm64Loc) :
    Arm64Loc.readMachineRegs (rb.writeReg64 .xzr v) l = Arm64Loc.readMachineRegs rb l := by
  cases l <;> rfl

private theorem readMachineRegs_writeReg64_gpr_same (rb : AtomSep.MachineRegs) (g : BitVec 5)
    (hlt : g.toNat < 31) (v : BitVec 64) :
    Arm64Loc.readMachineRegs (rb.writeReg64 (.gpr g) v) (.x ⟨g.toNat, hlt⟩) = .int .w64 v := by
  have hEq : rb = AtomSep.MachineRegs.ofState (arm64ApplyRegs rb default) :=
    (arm64ApplyRegs_ofState rb default).symm
  have hBv : BitVec.ofNat 5 g.toNat = g := by ext i hi; simp
  have hNe31 : g ≠ 31#5 := fun h => by subst h; simp at hlt
  rw [hEq, ← AtomSep.MachineRegs.ofState_writeReg64, Arm64Loc.readMachineRegs_ofState]
  simp [Arm64Loc.readLoc, CpuState.writeReg64, RegFile.read, RegFile.write, hBv, hNe31]

private theorem readMachineRegs_writeReg64_gpr_other (rb : AtomSep.MachineRegs) (g : BitVec 5)
    (v : BitVec 64) (l : Arm64Loc)
    (hne : ∀ hlt : g.toNat < 31, l ≠ .x ⟨g.toNat, hlt⟩) :
    Arm64Loc.readMachineRegs (rb.writeReg64 (.gpr g) v) l = Arm64Loc.readMachineRegs rb l := by
  have hEq : rb = AtomSep.MachineRegs.ofState (arm64ApplyRegs rb default) :=
    (arm64ApplyRegs_ofState rb default).symm
  rw [hEq, ← AtomSep.MachineRegs.ofState_writeReg64,
    Arm64Loc.readMachineRegs_ofState, Arm64Loc.readMachineRegs_ofState]
  cases l with
  | sp => rfl
  | v _ => rfl
  | flagN => rfl
  | flagZ => rfl
  | flagC => rfl
  | flagV => rfl
  | x n =>
    have hNeBv : BitVec.ofNat 5 n.val ≠ g := by
      intro hE
      have hNat := congrArg BitVec.toNat hE
      simp [Nat.mod_eq_of_lt (by omega : n.val < 32)] at hNat
      have hlt : g.toNat < 31 := by omega
      apply hne hlt
      simp only [Arm64Loc.x.injEq, Fin.ext_iff]
      exact hNat
    simp only [Arm64Loc.readLoc, CpuState.writeReg64, RegFile.read, RegFile.write]
    split
    · rfl
    · simp [hNeBv]

private theorem preservedMap_interp_withSpOffset {useTpidr : Bool} (fs : FrameState Arm64Loc) (off : Int)
    (pm : PreservedMap Arm64Loc) (s : _root_.Arm64.State) :
    PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := off } pm s =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s := by
  induction pm with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨l, st⟩
    cases st <;> simp only [PreservedMap.interp, PreservedMap.entryRes, ih]

private theorem retAddrRes_withSpOffset {useTpidr : Bool} (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc)
    (off : Int) (rs : SavedLocState) (s : _root_.Arm64.State) :
    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := off } rs s =
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs rs s := by
  cases hcs : cc.callerReturnSlot <;> cases rs <;> simp [retAddrRes, hcs]

private theorem preservedMap_interp_congr {useTpidr : Bool} (fs : FrameState Arm64Loc) (pm : PreservedMap Arm64Loc)
    (s1 s2 : _root_.Arm64.State)
    (hEq : ∀ l, @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm l = true →
      Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s2 l) :
    PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s1 =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s2 := by
  induction pm with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨l, st⟩
    cases st with
    | inReg =>
      have hL : Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s2 l := by
        apply hEq l
        simp [PreservedMap.hasInReg]
      have hTl : PreservedMap.interp (arm64L0MachineOpt useTpidr) fs tl s1 =
          PreservedMap.interp (arm64L0MachineOpt useTpidr) fs tl s2 := by
        apply ih
        intro l' hIn
        apply hEq l'
        simp only [PreservedMap.hasInReg, List.any_cons, Bool.or_eq_true] at hIn ⊢
        exact Or.inr hIn
      simp only [PreservedMap.interp, PreservedMap.entryRes]
      change (⌜Arm64Loc.readLoc s1 l = fs.savedPreserved l⌝ ∗
          PreservedMap.interp (arm64L0MachineOpt useTpidr) fs tl s1) =
        (⌜Arm64Loc.readLoc s2 l = fs.savedPreserved l⌝ ∗
          PreservedMap.interp (arm64L0MachineOpt useTpidr) fs tl s2)
      rw [hL, hTl]
    | spilled off w =>
      have hTl : PreservedMap.interp (arm64L0MachineOpt useTpidr) fs tl s1 =
          PreservedMap.interp (arm64L0MachineOpt useTpidr) fs tl s2 := by
        apply ih
        intro l' hIn
        apply hEq l'
        simp only [PreservedMap.hasInReg, List.any_cons, Bool.or_eq_true] at hIn ⊢
        exact Or.inr hIn
      simp only [PreservedMap.interp, PreservedMap.entryRes, hTl]

private theorem retAddrRes_congr {useTpidr : Bool} (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc)
    (rs : SavedLocState) (s1 s2 : _root_.Arm64.State)
    (hEq : cc.callerReturnSlot = false → rs = .inReg →
      Arm64Loc.readLoc s1 Arm64Loc.x30 = Arm64Loc.readLoc s2 Arm64Loc.x30) :
    retAddrRes (arm64L0MachineOpt useTpidr) cc fs rs s1 =
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs rs s2 := by
  cases hcs : cc.callerReturnSlot
  · cases rs with
    | inReg =>
      have hX30 := hEq hcs rfl
      simp only [retAddrRes, hcs]
      change ⌜Arm64Loc.readLoc s1 Arm64Loc.x30 = .int .w64 fs.retAddr⌝ =
        ⌜Arm64Loc.readLoc s2 Arm64Loc.x30 = .int .w64 fs.retAddr⌝
      rw [hX30]
    | spilled off w =>
      simp [retAddrRes, hcs]
  · simp [retAddrRes, hcs]

private theorem canClobberLoc_destruct {cc : CallConv Arm64Loc} {st : Arm64StepState} {l : Arm64Loc}
    (h : canClobberLoc cc st l = true) :
    @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap l = false ∧
      (cc.callerReturnSlot = false → st.retState = .inReg → Arm64Loc.x30 ≠ l) := by
  simp only [canClobberLoc, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, fun hcs hrs hEq => ?_⟩
  have hR := h.2
  subst hEq
  simp [retAddrDisjoint, hcs, hrs] at hR

private theorem envMatches_set_regs {m : LocMap Arm64Loc} {env : List Val}
    {rb rb' : AtomSep.MachineRegs} {s : _root_.Arm64.State}
    (hMatch : LocMap.EnvMatches Arm64Loc.readLoc m env (arm64ApplyRegs rb s))
    (l0 : Arm64Loc) (v : Val) (idx : VarId)
    (hSame : Arm64Loc.readMachineRegs rb' l0 = v)
    (hOther : ∀ l, l ≠ l0 → Arm64Loc.readMachineRegs rb' l = Arm64Loc.readMachineRegs rb l)
    (hVal : envGet env idx = v) :
    LocMap.EnvMatches Arm64Loc.readLoc (@LocMap.set Arm64Loc arm64LocDecEq m l0 idx) env
      (arm64ApplyRegs rb' s) := by
  have hDec : arm64LocDecEq = (inferInstance : DecidableEq Arm64Loc) := Subsingleton.elim _ _
  intro l' idx' hLk
  rw [hDec] at hLk
  by_cases hEq : l' = l0
  · subst hEq
    rw [LocMap.lookup_set_self m l' idx] at hLk
    simp only [Option.some.injEq] at hLk
    subst hLk
    rw [arm64ApplyRegs_readLoc, hSame, hVal]
  · rw [LocMap.lookup_set_ne m idx hEq] at hLk
    rw [arm64ApplyRegs_readLoc, hOther l' hEq, ← arm64ApplyRegs_readLoc rb s l']
    exact hMatch l' idx' hLk

private theorem checkVRegWriteUpdate_regs {useTpidr : Bool} {cc : CallConv Arm64Loc} {st : Arm64StepState}
    {fs : FrameState Arm64Loc} {vt : VReg} {lmCur lm' : LocMap Arm64Loc} {valVar : VarId}
    {env : List Val} {rb : AtomSep.MachineRegs} {s : _root_.Arm64.State} {v : BitVec 128}
    (hChk : checkVRegWriteUpdate cc st vt lmCur valVar = some lm')
    (hMatch : LocMap.EnvMatches Arm64Loc.readLoc lmCur env (arm64ApplyRegs rb s))
    (hVal : envGet env valVar = .v128 v) :
    let s1 := arm64ApplyRegs rb s
    let s2 := arm64ApplyRegs (rb.writeVReg128 vt v) s
    LocMap.EnvMatches Arm64Loc.readLoc lm' env s2 ∧
      s2.sp = s1.sp ∧
      s2.tpidrEl0 = s1.tpidrEl0 ∧
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s2 =
        PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s1 ∧
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s2 =
        retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s1 := by
  simp only [checkVRegWriteUpdate] at hChk
  split at hChk
  · rename_i hClob
    simp only [Option.some.injEq] at hChk
    subst hChk
    obtain ⟨hNotIn, _⟩ := canClobberLoc_destruct hClob
    refine ⟨envMatches_set_regs hMatch (Arm64Loc.ofVReg vt) (.v128 v) valVar
        (readMachineRegs_writeVReg128_same rb vt v)
        (readMachineRegs_writeVReg128_other rb vt v) hVal,
      ?_, ?_, ?_, ?_⟩
    · simp [arm64ApplyRegs_sp, AtomSep.MachineRegs.writeVReg128]
    · simp [arm64ApplyRegs_tpidr]
    · apply preservedMap_interp_congr
      intro l hIn
      have hNe : l ≠ Arm64Loc.ofVReg vt := fun hEq => by subst hEq; simp [hNotIn] at hIn
      rw [arm64ApplyRegs_readLoc, arm64ApplyRegs_readLoc]
      exact readMachineRegs_writeVReg128_other rb vt v l hNe
    · apply retAddrRes_congr
      intro _ _
      have hNe : Arm64Loc.x30 ≠ Arm64Loc.ofVReg vt := by simp [Arm64Loc.ofVReg]
      rw [arm64ApplyRegs_readLoc, arm64ApplyRegs_readLoc]
      exact readMachineRegs_writeVReg128_other rb vt v Arm64Loc.x30 hNe
  · simp at hChk

private theorem intToBv64_toInt (imm : BitVec 64) : intToBv64 imm.toInt = imm := by
  simp only [intToBv64]
  exact BitVec.ofInt_toInt

private theorem envMatches_ofState_regs {m : LocMap Arm64Loc} {env : List Val}
    {s : _root_.Arm64.State}
    (hMatch : LocMap.EnvMatches Arm64Loc.readLoc m env s) :
    LocMap.EnvMatches Arm64Loc.readLoc m env
      (arm64ApplyRegs (AtomSep.MachineRegs.ofState s) s) := by
  intro l idx hLk
  rw [arm64ApplyRegs_readLoc, Arm64Loc.readMachineRegs_ofState]
  exact hMatch l idx hLk

private theorem checkAddrWbUpdate_post {useTpidr : Bool} {cc : CallConv Arm64Loc} {st : Arm64StepState}
    {fs : FrameState Arm64Loc} {addr : AddrMode} {lmCur lm1 : LocMap Arm64Loc}
    {wbVar? : Option VarId} {spOff1 : Int} {env : List Val} {s : _root_.Arm64.State}
    (hSpOff : fs.spOffset = st.spOffset)
    (hSpEq : s.sp = fs.currentSp)
    (hChk : checkAddrWbUpdate cc st addr lmCur wbVar? = some (lm1, spOff1))
    (hMatch : LocMap.EnvMatches Arm64Loc.readLoc lmCur env s)
    (hWbEnv : ∀ wbV, wbVar? = some wbV →
      ∃ base newBase,
        (evalAddrMode s addr).2 = some (base, newBase) ∧
        envGet env wbV = .int .w64 newBase) :
    let rb1 := AtomSep.applyAddrWritebackPure (AtomSep.MachineRegs.ofState s)
      (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2
    let s1 := arm64ApplyRegs rb1 s
    let fs1 := { fs with spOffset := spOff1 }
    LocMap.EnvMatches Arm64Loc.readLoc lm1 env s1 ∧
      s1.sp = fs1.currentSp ∧
      s1.tpidrEl0 = s.tpidrEl0 ∧
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs1 st.savedMap s1 =
        PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s ∧
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs1 st.retState s1 =
        retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s := by
  have hEval : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 =
      (evalAddrMode s addr).2 := by
    cases addr <;> simp [AtomSep.evalAddrModePure, evalAddrMode]
  have hUnchanged : ∀ (rb1 : AtomSep.MachineRegs),
      (∀ l, Arm64Loc.readMachineRegs rb1 l = Arm64Loc.readLoc s l) →
      rb1.sp = s.sp →
      lm1 = lmCur → spOff1 = st.spOffset →
      let s1 := arm64ApplyRegs rb1 s
      let fs1 := { fs with spOffset := spOff1 }
      LocMap.EnvMatches Arm64Loc.readLoc lm1 env s1 ∧
        s1.sp = fs1.currentSp ∧
        s1.tpidrEl0 = s.tpidrEl0 ∧
        PreservedMap.interp (arm64L0MachineOpt useTpidr) fs1 st.savedMap s1 =
          PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s ∧
        retAddrRes (arm64L0MachineOpt useTpidr) cc fs1 st.retState s1 =
          retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s := by
    intro rb1 hAll hSp1 hLm hOff
    subst hLm; subst hOff
    refine ⟨?_, ?_, arm64ApplyRegs_tpidr rb1 s, ?_, ?_⟩
    · intro l idx hLk
      rw [arm64ApplyRegs_readLoc, hAll l]
      exact hMatch l idx hLk
    · rw [arm64ApplyRegs_sp, hSp1, hSpEq]
      simp [FrameState.currentSp, ← hSpOff]
    · rw [preservedMap_interp_withSpOffset]
      apply preservedMap_interp_congr
      intro l _
      rw [arm64ApplyRegs_readLoc, hAll l]
    · rw [retAddrRes_withSpOffset]
      apply retAddrRes_congr
      intro _ _
      rw [arm64ApplyRegs_readLoc, hAll Arm64Loc.x30]
  have hIdxCase : ∀ (base : Reg) (imm : BitVec 64) (wbV : VarId),
      wbVar? = some wbV →
      (evalAddrMode s addr).2 = some (base, s.readReg64 base + imm) →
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
            else none) = some (lm1, spOff1) →
      let rb1 := AtomSep.applyAddrWritebackPure (AtomSep.MachineRegs.ofState s)
        (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2
      let s1 := arm64ApplyRegs rb1 s
      let fs1 := { fs with spOffset := spOff1 }
      LocMap.EnvMatches Arm64Loc.readLoc lm1 env s1 ∧
        s1.sp = fs1.currentSp ∧
        s1.tpidrEl0 = s.tpidrEl0 ∧
        PreservedMap.interp (arm64L0MachineOpt useTpidr) fs1 st.savedMap s1 =
          PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s ∧
        retAddrRes (arm64L0MachineOpt useTpidr) cc fs1 st.retState s1 =
          retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s := by
    intro base imm wbV hWbSome hAddrWb hM
    obtain ⟨base', newBase, hEqW, hV⟩ := hWbEnv wbV hWbSome
    rw [hAddrWb] at hEqW
    simp only [Option.some.injEq, Prod.mk.injEq] at hEqW
    rcases hEqW with ⟨_, rfl⟩
    dsimp only
    rw [hEval, hAddrWb, AtomSep.applyAddrWritebackPure]
    cases base with
    | xzr =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hM
      exact hUnchanged _ (fun l => by
        rw [readMachineRegs_writeReg64_xzr, Arm64Loc.readMachineRegs_ofState]) rfl
        hM.1.symm hM.2.symm
    | sp =>
      simp only at hM
      split at hM
      · simp at hM
      · rename_i hNotSp
        simp only [Bool.not_eq_true] at hNotSp
        simp only [Option.some.injEq, Prod.mk.injEq] at hM
        rcases hM with ⟨rfl, rfl⟩
        refine ⟨envMatches_set_regs (envMatches_ofState_regs hMatch) .sp
            (.int .w64 (s.readReg64 .sp + imm)) wbV
            (readMachineRegs_writeReg64_sp_same _ _)
            (readMachineRegs_writeReg64_sp_other _ _) hV,
          ?_, arm64ApplyRegs_tpidr _ s, ?_, ?_⟩
        · rw [arm64ApplyRegs_sp]
          have hAdj : ({ fs with spOffset := st.spOffset + imm.toInt } : FrameState Arm64Loc).currentSp =
              (fs.adjustSp imm.toInt).currentSp := by
            simp [FrameState.currentSp, FrameState.adjustSp, ← hSpOff]
          change ((AtomSep.MachineRegs.ofState s).writeReg64 .sp (s.readReg64 .sp + imm)).sp =
            ({ fs with spOffset := st.spOffset + imm.toInt } : FrameState Arm64Loc).currentSp
          rw [hAdj, FrameState.currentSp_adjustSp, intToBv64_toInt, ← hSpEq]
          rfl
        · rw [preservedMap_interp_withSpOffset]
          apply preservedMap_interp_congr
          intro l hIn
          have hNe : l ≠ .sp := fun hEq => by subst hEq; simp [hNotSp] at hIn
          rw [arm64ApplyRegs_readLoc, readMachineRegs_writeReg64_sp_other _ _ l hNe,
            Arm64Loc.readMachineRegs_ofState]
        · rw [retAddrRes_withSpOffset]
          apply retAddrRes_congr
          intro _ _
          rw [arm64ApplyRegs_readLoc,
            readMachineRegs_writeReg64_sp_other _ _ Arm64Loc.x30 (by simp),
            Arm64Loc.readMachineRegs_ofState]
    | gpr gidx =>
      simp only [arm64GprLoc?] at hM
      by_cases hlt : gidx.toNat < 31
      · simp only [hlt, ↓reduceDIte] at hM
        split at hM
        · rename_i hClob
          simp only [Option.some.injEq, Prod.mk.injEq] at hM
          rcases hM with ⟨rfl, rfl⟩
          obtain ⟨hNotIn, hRetNe⟩ := canClobberLoc_destruct hClob
          refine ⟨envMatches_set_regs (envMatches_ofState_regs hMatch) (.x ⟨gidx.toNat, hlt⟩)
              (.int .w64 (s.readReg64 (.gpr gidx) + imm)) wbV
              (readMachineRegs_writeReg64_gpr_same _ gidx hlt _)
              (fun l hne => readMachineRegs_writeReg64_gpr_other _ gidx _ l (fun _ => hne)) hV,
            ?_, arm64ApplyRegs_tpidr _ s, ?_, ?_⟩
          · rw [arm64ApplyRegs_sp]
            change ((AtomSep.MachineRegs.ofState s).writeReg64 (.gpr gidx) (s.readReg64 (.gpr gidx) + imm)).sp =
              ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp
            have hFs : ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp =
                fs.currentSp := by
              simp [FrameState.currentSp, ← hSpOff]
            rw [hFs, ← hSpEq]
            simp [AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]
            split <;> rfl
          · rw [preservedMap_interp_withSpOffset]
            apply preservedMap_interp_congr
            intro l hIn
            have hNe : l ≠ .x ⟨gidx.toNat, hlt⟩ := fun hEq => by subst hEq; simp [hNotIn] at hIn
            rw [arm64ApplyRegs_readLoc,
              readMachineRegs_writeReg64_gpr_other _ gidx _ l (fun _ => hNe),
              Arm64Loc.readMachineRegs_ofState]
          · rw [retAddrRes_withSpOffset]
            apply retAddrRes_congr
            intro hcs hrs
            have hNe := hRetNe hcs hrs
            rw [arm64ApplyRegs_readLoc,
              readMachineRegs_writeReg64_gpr_other _ gidx _ Arm64Loc.x30 (fun _ => hNe),
              Arm64Loc.readMachineRegs_ofState]
        · simp at hM
      · simp only [hlt, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hM
        refine hUnchanged _ (fun l => by
          rw [readMachineRegs_writeReg64_gpr_other _ gidx _ l (fun h => absurd h hlt),
            Arm64Loc.readMachineRegs_ofState]) ?_ hM.1.symm hM.2.symm
        simp [AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]
        split <;> rfl
  cases addr with
  | Offset base imm =>
    cases wbVar? with
    | none =>
      simp only [checkAddrWbUpdate, Option.some.injEq, Prod.mk.injEq] at hChk
      dsimp only
      rw [hEval, evalAddrMode, AtomSep.applyAddrWritebackPure]
      exact hUnchanged _ (Arm64Loc.readMachineRegs_ofState s) rfl hChk.1.symm hChk.2.symm
    | some _ => simp [checkAddrWbUpdate] at hChk
  | UnscaledOffset base imm =>
    cases wbVar? with
    | none =>
      simp only [checkAddrWbUpdate, Option.some.injEq, Prod.mk.injEq] at hChk
      dsimp only
      rw [hEval, evalAddrMode, AtomSep.applyAddrWritebackPure]
      exact hUnchanged _ (Arm64Loc.readMachineRegs_ofState s) rfl hChk.1.symm hChk.2.symm
    | some _ => simp [checkAddrWbUpdate] at hChk
  | RegOffset base idx ext amt =>
    cases wbVar? with
    | none =>
      simp only [checkAddrWbUpdate, Option.some.injEq, Prod.mk.injEq] at hChk
      dsimp only
      rw [hEval, evalAddrMode, AtomSep.applyAddrWritebackPure]
      exact hUnchanged _ (Arm64Loc.readMachineRegs_ofState s) rfl hChk.1.symm hChk.2.symm
    | some _ => simp [checkAddrWbUpdate] at hChk
  | PreIndex base imm =>
    cases wbVar? with
    | none => simp [checkAddrWbUpdate] at hChk
    | some wbV =>
      simp only [checkAddrWbUpdate] at hChk
      exact hIdxCase base imm wbV rfl rfl hChk
  | PostIndex base imm =>
    cases wbVar? with
    | none => simp [checkAddrWbUpdate] at hChk
    | some wbV =>
      simp only [checkAddrWbUpdate] at hChk
      exact hIdxCase base imm wbV rfl rfl hChk

private def modeCredits (lm : LeakModel) (n : Nat) : AtomSep.SepProp :=
  match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits n

private theorem emitLeak_memRead_to_credits (lm : LeakModel) (ea : BitVec 64) (w : MemW) :
    arm64V4Arch.emitLeak lm (.memRead ea w) ⊢ modeCredits lm w.bytes := by
  cases lm
  · simp only [arm64V4Arch_emitLeak_erased, modeCredits]; exact AtomSep.Entails.refl _
  · simp only [arm64V4Arch_emitLeak_traced_memRead, modeCredits]; exact AtomSep.sepConj_elim_left _ _

private theorem emitLeak_memWrite_to_credits (lm : LeakModel) (ea : BitVec 64) (w : MemW) :
    arm64V4Arch.emitLeak lm (.memWrite ea w) ⊢ modeCredits lm w.bytes := by
  cases lm
  · simp only [arm64V4Arch_emitLeak_erased, modeCredits]; exact AtomSep.Entails.refl _
  · simp only [arm64V4Arch_emitLeak_traced_memWrite, modeCredits]; exact AtomSep.sepConj_elim_left _ _

private theorem emitLeak_memRead_pair_to_credits (lm : LeakModel) (ea1 ea2 : BitVec 64) (w : MemW) :
    (arm64V4Arch.emitLeak lm (.memRead ea1 w) ∗ arm64V4Arch.emitLeak lm (.memRead ea2 w)) ⊢
      modeCredits lm (w.bytes + w.bytes) := by
  cases lm
  · simp only [arm64V4Arch_emitLeak_erased, modeCredits]; sep_perm
  · simp only [arm64V4Arch_emitLeak_traced_memRead, modeCredits]
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono (AtomSep.sepConj_elim_left _ _) (AtomSep.sepConj_elim_left _ _)) ?_
    rw [← AtomSep.memCredits_add]
    exact AtomSep.Entails.refl _

private theorem emitLeak_memWrite_pair_to_credits (lm : LeakModel) (ea1 ea2 : BitVec 64) (w : MemW) :
    (arm64V4Arch.emitLeak lm (.memWrite ea1 w) ∗ arm64V4Arch.emitLeak lm (.memWrite ea2 w)) ⊢
      modeCredits lm (w.bytes + w.bytes) := by
  cases lm
  · simp only [arm64V4Arch_emitLeak_erased, modeCredits]; sep_perm
  · simp only [arm64V4Arch_emitLeak_traced_memWrite, modeCredits]
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono (AtomSep.sepConj_elim_left _ _) (AtomSep.sepConj_elim_left _ _)) ?_
    rw [← AtomSep.memCredits_add]
    exact AtomSep.Entails.refl _

private theorem l1Ctx_to_ditCtx (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) :
    l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ⊢ (arm64L0MachineOpt useTpidr).ditCtx lm := by
  cases lm
  · simp only [l1Ctx, arm64L0MachineOpt_ditCtx_erased]
    exact AtomSep.sepConj_elim_right _ _
  · simp only [l1Ctx]
    exact AtomSep.sepConj_elim_right _ _

private theorem wpAtEffAt_frame_mono {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {P1 P2 R : AtomSep.SepProp}
    (hPost : (P1 ∗ R) ⊢ P2) :
    ((arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc P1 ∗ R) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc P2 := by
  simp only [L0Machine.wpAtEffAt, arm64L0MachineOpt_wpAtEff_eq]
  refine AtomSep.Entails.trans (AtomSep.Effects.wpAtEff_frame R) ?_
  refine AtomSep.Effects.wpAtEff_mono fun pc' => ?_
  refine AtomSep.Entails.trans (by sep_perm : (⌜pc' = nextPc⌝ ∗ P1) ∗ R ⊢ ⌜pc' = nextPc⌝ ∗ (P1 ∗ R)) ?_
  refine AtomSep.pure_sepConj_elim_left fun hPc => ?_
  exact AtomSep.pure_sepConj_intro_left hPc hPost

private theorem l1StepRel_unpack (useTpidr : Bool) (lm : LeakModel) (cfg : Arm64CallCfg)
    (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc) (st : Arm64StepState)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State) :
    L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
      st.locMap st.savedMap st.retState env tr s ⊢
    (⌜LocMap.EnvMatches Arm64Loc.readLoc st.locMap env s ∧
        s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp ∧
        s.tpidrEl0 = cfg.tlsBase⌝ ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s) := by
  unfold L1StepRel
  have hEqM : @LocMap.EnvMatches _ _ (arm64L0MachineOpt useTpidr).locDecEq
      (arm64L0MachineOpt useTpidr).readLoc st.locMap env s =
      LocMap.EnvMatches Arm64Loc.readLoc st.locMap env s := by
    change @LocMap.EnvMatches _ _ arm64LocDecEq Arm64Loc.readLoc st.locMap env s = _
    congr 1
  rw [hEqM]
  exact AtomSep.Entails.refl _

private theorem l1Post_pack (useTpidr : Bool) (lm : LeakModel) (cfg : Arm64CallCfg)
    (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc) (st' : Arm64StepState)
    (k : List Val → AtomSep.SepProp) (s' : _root_.Arm64.State)
    (env' : List Val) (tr' : List (AsmCore.Effect RegWidth))
    (hMatch : LocMap.EnvMatches Arm64Loc.readLoc st'.locMap env' s')
    (hSp : s'.sp = ({ fs with spOffset := st'.spOffset } : FrameState Arm64Loc).currentSp)
    (hTls : s'.tpidrEl0 = cfg.tlsBase) :
    (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st'.spOffset } st'.savedMap s' ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st'.spOffset } st'.retState s' ∗
      k env') ⊢
      (∃ₛ s1 : _root_.Arm64.State, ∃ₛ env1 : List Val, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
          st'.locMap st'.savedMap st'.retState env1 tr1 s1 ∗ k env1) := by
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ s')
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ env')
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ tr')
  unfold L1StepRel
  have hEqM : @LocMap.EnvMatches _ _ (arm64L0MachineOpt useTpidr).locDecEq
      (arm64L0MachineOpt useTpidr).readLoc st'.locMap env' s' =
      LocMap.EnvMatches Arm64Loc.readLoc st'.locMap env' s' := by
    change @LocMap.EnvMatches _ _ arm64LocDecEq Arm64Loc.readLoc st'.locMap env' s' = _
    congr 1
  rw [hEqM]
  change (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st'.spOffset } st'.savedMap s' ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st'.spOffset } st'.retState s' ∗
      k env') ⊢
    ((⌜LocMap.EnvMatches Arm64Loc.readLoc st'.locMap env' s' ∧
        s'.sp = ({ fs with spOffset := st'.spOffset } : FrameState Arm64Loc).currentSp ∧
        s'.tpidrEl0 = cfg.tlsBase⌝ ∗
      arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st'.spOffset } st'.savedMap s' ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st'.spOffset } st'.retState s') ∗
      k env')
  refine AtomSep.Entails.trans (AtomSep.pure_sepConj_intro_left
    (And.intro hMatch (And.intro hSp hTls)) (AtomSep.Entails.refl _)) ?_
  sep_perm

private theorem sepConj_assoc_mid (A B C : AtomSep.SepProp) :
    (A ∗ (B ∗ C)) ⊢ ((A ∗ B) ∗ C) := by sep_perm

private theorem wpOp_load_arm64 (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (w : MemW) (addrVar : VarId) (ea : BitVec 64) (env : List Val)
    (k : List Val → AtomSep.SepProp) (hEa : envGet env addrVar = .int .w64 ea) :
    wpOp arm64V4Arch lm envCtx cfg ab onExit (.load w addrVar) env k =
      (arm64V4Arch.emitLeak lm (.memRead ea w) ∗
        ((∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8),
            ⌜bs.length = w.bytes⌝ ∗ AtomSep.ptsTo ea dq bs ∗
            (AtomSep.ptsTo ea dq bs -∗ k (Val.decodeLE w bs :: env)))
         ∨ₛ
         (AtomSep.ptsToUninit ea w.bytes ∗
            ∀ₛ bs : List (BitVec 8),
              ⌜bs.length = w.bytes⌝ -∗ AtomSep.ptsTo ea .full bs -∗
                k (Val.decodeLE w bs :: env)))) := by
  simp only [wpOp, hEa, Val.as64]; rfl

private theorem wpAtEffAt_wpOp_load_elim {useTpidr : Bool}
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {P Q : AtomSep.SepProp}
    (w : MemW) (addrVar : VarId) (ea : BitVec 64) (env : List Val)
    (k : List Val → AtomSep.SepProp) (hEa : envGet env addrVar = .int .w64 ea)
    (hInit :
      ((P ∗ arm64V4Arch.emitLeak lm (.memRead ea w)) ∗
        ∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8),
          ⌜bs.length = w.bytes⌝ ∗ AtomSep.ptsTo ea dq bs ∗
          (AtomSep.ptsTo ea dq bs -∗ k (Val.decodeLE w bs :: env))) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q) :
    (P ∗ wpOp arm64V4Arch lm envCtx cfg ab onExit (.load w addrVar) env k) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q := by
  rw [wpOp_load_arm64 lm envCtx cfg ab onExit w addrVar ea env k hEa]
  refine AtomSep.Entails.trans (sepConj_assoc_mid _ _ _) ?_
  rw [AtomSep.sepOr_sepConj_right]
  refine AtomSep.sepOr_elim hInit ?_
  refine AtomSep.Entails.trans (by sep_perm :
    ((P ∗ arm64V4Arch.emitLeak lm (.memRead ea w)) ∗
      (AtomSep.ptsToUninit ea w.bytes ∗
        ∀ₛ bs : List (BitVec 8),
          ⌜bs.length = w.bytes⌝ -∗ AtomSep.ptsTo ea .full bs -∗
            k (Val.decodeLE w bs :: env))) ⊢
    (AtomSep.ptsToUninit ea w.bytes ∗
      ((P ∗ arm64V4Arch.emitLeak lm (.memRead ea w)) ∗
        ∀ₛ bs : List (BitVec 8),
          ⌜bs.length = w.bytes⌝ -∗ AtomSep.ptsTo ea .full bs -∗
            k (Val.decodeLE w bs :: env)))) ?_
  unfold L0Machine.wpAtEffAt
  rw [arm64L0MachineOpt_wpAtEff_eq]
  refine AtomSep.Effects.WpAtEff.materialize_uninit ea w.bytes fun bs hLen => ?_
  have hSpec :
      (∀ₛ bs' : List (BitVec 8),
        ⌜bs'.length = w.bytes⌝ -∗ AtomSep.ptsTo ea .full bs' -∗
          k (Val.decodeLE w bs' :: env)) ⊢
      (AtomSep.ptsTo ea .full bs -∗ k (Val.decodeLE w bs :: env)) := by
    refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ bs) ?_
    refine AtomSep.Entails.trans (AtomSep.pure_sepConj_intro_right hLen (AtomSep.Entails.refl _)) ?_
    exact AtomSep.sepImp_mp _ _
  refine AtomSep.Entails.trans ?_ hInit
  refine AtomSep.Entails.trans (by sep_perm :
    (AtomSep.ptsTo ea .full bs ∗
      ((P ∗ arm64V4Arch.emitLeak lm (.memRead ea w)) ∗
        ∀ₛ bs' : List (BitVec 8),
          ⌜bs'.length = w.bytes⌝ -∗ AtomSep.ptsTo ea .full bs' -∗
            k (Val.decodeLE w bs' :: env))) ⊢
    ((P ∗ arm64V4Arch.emitLeak lm (.memRead ea w)) ∗
      (AtomSep.ptsTo ea .full bs ∗
        ∀ₛ bs' : List (BitVec 8),
          ⌜bs'.length = w.bytes⌝ -∗ AtomSep.ptsTo ea .full bs' -∗
            k (Val.decodeLE w bs' :: env)))) ?_
  refine AtomSep.sepConj_mono_right _ ?_
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ AtomSep.Dfrac.full)
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bs)
  refine AtomSep.pure_sepConj_intro_left hLen ?_
  exact AtomSep.sepConj_mono_right _ hSpec

private theorem disjoint_ea_add_memW (ea : BitVec 64) (w : MemW) :
    ∀ a : BitVec 64, (a - ea).toNat < w.bytes →
      ¬ (a - (ea + BitVec.ofNat 64 w.bytes)).toNat < w.bytes := by
  intro a h1 h2
  have hBytes : w.bytes ≤ 16 := by cases w <;> decide
  have hSub : a - (ea + BitVec.ofNat 64 w.bytes) = (a - ea) - BitVec.ofNat 64 w.bytes := by
    bv_omega
  rw [hSub] at h2
  bv_omega

private theorem sepEffFrag_emitLeak_memRead (lm : LeakModel) (a : BitVec 64) (w : MemW) :
    AtomSep.SepEffFrag (arm64V4Arch.emitLeak lm (.memRead a w)) := by
  cases lm
  · change AtomSep.SepEffFrag AtomSep.emp; infer_instance
  · change AtomSep.SepEffFrag (AtomSep.memCredits w.bytes ∗ AtomSep.ditOwn .discarded true)
    infer_instance

private theorem wpLoadBody_mono {ea : BitVec 64} {n : Nat}
    {K1 K2 : List (BitVec 8) → AtomSep.SepProp}
    (hK : ∀ bs, bs.length = n → K1 bs ⊢ K2 bs) :
    ((∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8),
        ⌜bs.length = n⌝ ∗ AtomSep.ptsTo ea dq bs ∗ (AtomSep.ptsTo ea dq bs -∗ K1 bs))
     ∨ₛ
     (AtomSep.ptsToUninit ea n ∗
        ∀ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ -∗ AtomSep.ptsTo ea .full bs -∗ K1 bs)) ⊢
    ((∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8),
        ⌜bs.length = n⌝ ∗ AtomSep.ptsTo ea dq bs ∗ (AtomSep.ptsTo ea dq bs -∗ K2 bs))
     ∨ₛ
     (AtomSep.ptsToUninit ea n ∗
        ∀ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ -∗ AtomSep.ptsTo ea .full bs -∗ K2 bs)) := by
  refine AtomSep.sepOr_elim ?_ ?_
  · refine AtomSep.Entails.trans ?_ (AtomSep.sepOr_intro_left _ _)
    refine AtomSep.sepExists_elim fun dq =>
      AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ dq)
    refine AtomSep.sepExists_elim fun bs =>
      AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bs)
    refine AtomSep.pure_sepConj_elim_left fun hLen =>
      AtomSep.pure_sepConj_intro_left hLen ?_
    refine AtomSep.sepConj_mono (AtomSep.Entails.refl _) ?_
    exact AtomSep.sepImp_mono (AtomSep.Entails.refl _) (hK bs hLen)
  · refine AtomSep.Entails.trans ?_ (AtomSep.sepOr_intro_right _ _)
    refine AtomSep.sepConj_mono (AtomSep.Entails.refl _) ?_
    refine AtomSep.sepForall_intro fun bs => ?_
    refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ bs) ?_
    refine AtomSep.sepImp_intro ?_
    refine AtomSep.Entails.trans (by sep_perm :
      ((⌜bs.length = n⌝ -∗ AtomSep.ptsTo ea .full bs -∗ K1 bs) ∗ ⌜bs.length = n⌝) ⊢
      (⌜bs.length = n⌝ ∗ (⌜bs.length = n⌝ -∗ AtomSep.ptsTo ea .full bs -∗ K1 bs))) ?_
    refine AtomSep.pure_sepConj_elim_left fun hLen => ?_
    refine AtomSep.Entails.trans
      (AtomSep.pure_sepConj_intro_right hLen (AtomSep.Entails.refl _)) ?_
    refine AtomSep.Entails.trans (AtomSep.sepImp_mp _ _) ?_
    exact AtomSep.sepImp_mono (AtomSep.Entails.refl _) (hK bs hLen)

private theorem wpAtEffAt_pair_load_or_elim {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea1 ea2 : BitVec 64} {dq1 : AtomSep.Dfrac} {bs1 : List (BitVec 8)} {n : Nat}
    {P R2 Q : AtomSep.SepProp} [AtomSep.SepEffFrag R2]
    {K : List (BitVec 8) → AtomSep.SepProp}
    (hlen1_le : bs1.length ≤ 2 ^ 64) (hlen2_le : n ≤ 2 ^ 64)
    (hdisj : ∀ a : BitVec 64, (a - ea1).toNat < bs1.length → ¬ (a - ea2).toNat < n)
    (hInit :
      (P ∗
        (AtomSep.ptsTo ea1 dq1 bs1 ∗
          (AtomSep.ptsTo ea1 dq1 bs1 -∗
            (R2 ∗ ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
              ⌜bs2.length = n⌝ ∗ AtomSep.ptsTo ea2 dq2 bs2 ∗
              (AtomSep.ptsTo ea2 dq2 bs2 -∗ K bs2))))) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q) :
    (P ∗
      (AtomSep.ptsTo ea1 dq1 bs1 ∗
        (AtomSep.ptsTo ea1 dq1 bs1 -∗
          (R2 ∗
            ((∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
                ⌜bs2.length = n⌝ ∗ AtomSep.ptsTo ea2 dq2 bs2 ∗
                (AtomSep.ptsTo ea2 dq2 bs2 -∗ K bs2))
             ∨ₛ
             (AtomSep.ptsToUninit ea2 n ∗
                ∀ₛ bs2 : List (BitVec 8),
                  ⌜bs2.length = n⌝ -∗ AtomSep.ptsTo ea2 .full bs2 -∗ K bs2)))))) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q := by
  rw [AtomSep.sepOr_sepConj_right]
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono_right _ AtomSep.ptsTo_wand_sepOr) ?_
  rw [AtomSep.sepOr_sepConj_right]
  refine AtomSep.sepOr_elim hInit ?_
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono_right _
      (AtomSep.ptsTo_disjoint_wand_extract_uninit hlen1_le hlen2_le hdisj)) ?_
  refine AtomSep.Entails.trans (by sep_perm :
    (P ∗ (AtomSep.ptsTo ea1 dq1 bs1 ∗ R2 ∗ AtomSep.ptsToUninit ea2 n ∗
      (AtomSep.ptsTo ea1 dq1 bs1 -∗
        ∀ₛ bs2 : List (BitVec 8),
          ⌜bs2.length = n⌝ -∗ AtomSep.ptsTo ea2 .full bs2 -∗ K bs2))) ⊢
    (AtomSep.ptsToUninit ea2 n ∗
      (P ∗ AtomSep.ptsTo ea1 dq1 bs1 ∗ R2 ∗
        (AtomSep.ptsTo ea1 dq1 bs1 -∗
          ∀ₛ bs2 : List (BitVec 8),
            ⌜bs2.length = n⌝ -∗ AtomSep.ptsTo ea2 .full bs2 -∗ K bs2)))) ?_
  unfold L0Machine.wpAtEffAt
  rw [arm64L0MachineOpt_wpAtEff_eq]
  refine AtomSep.Effects.WpAtEff.materialize_uninit ea2 n fun bs2 hLen2 => ?_
  refine AtomSep.Entails.trans ?_ hInit
  refine AtomSep.Entails.trans (by sep_perm :
    (AtomSep.ptsTo ea2 .full bs2 ∗
      (P ∗ AtomSep.ptsTo ea1 dq1 bs1 ∗ R2 ∗
        (AtomSep.ptsTo ea1 dq1 bs1 -∗
          ∀ₛ bs2' : List (BitVec 8),
            ⌜bs2'.length = n⌝ -∗ AtomSep.ptsTo ea2 .full bs2' -∗ K bs2'))) ⊢
    (P ∗ (AtomSep.ptsTo ea1 dq1 bs1 ∗
      (R2 ∗ AtomSep.ptsTo ea2 .full bs2 ∗
        (AtomSep.ptsTo ea1 dq1 bs1 -∗
          ∀ₛ bs2' : List (BitVec 8),
            ⌜bs2'.length = n⌝ -∗ AtomSep.ptsTo ea2 .full bs2' -∗ K bs2'))))) ?_
  refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_)
  refine AtomSep.sepImp_intro ?_
  refine AtomSep.Entails.trans (by sep_perm :
    ((R2 ∗ AtomSep.ptsTo ea2 .full bs2 ∗
      (AtomSep.ptsTo ea1 dq1 bs1 -∗
        ∀ₛ bs2' : List (BitVec 8),
          ⌜bs2'.length = n⌝ -∗ AtomSep.ptsTo ea2 .full bs2' -∗ K bs2')) ∗
      AtomSep.ptsTo ea1 dq1 bs1) ⊢
    (R2 ∗ (AtomSep.ptsTo ea2 .full bs2 ∗
      ((AtomSep.ptsTo ea1 dq1 bs1 -∗
        ∀ₛ bs2' : List (BitVec 8),
          ⌜bs2'.length = n⌝ -∗ AtomSep.ptsTo ea2 .full bs2' -∗ K bs2') ∗
        AtomSep.ptsTo ea1 dq1 bs1)))) ?_
  refine AtomSep.sepConj_mono_right _ ?_
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ AtomSep.Dfrac.full)
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bs2)
  refine AtomSep.pure_sepConj_intro_left hLen2 ?_
  refine AtomSep.sepConj_mono_right _ ?_
  refine AtomSep.Entails.trans (AtomSep.sepImp_mp _ _) ?_
  refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ bs2) ?_
  refine AtomSep.Entails.trans
    (AtomSep.pure_sepConj_intro_right hLen2 (AtomSep.Entails.refl _)) ?_
  exact AtomSep.sepImp_mp _ _

private theorem wpOp_store_arm64 (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (w : MemW) (addrVar valVar : VarId) (ea : BitVec 64) (v : Val) (env : List Val)
    (k : List Val → AtomSep.SepProp) (hEa : envGet env addrVar = .int .w64 ea)
    (hVal : envGet env valVar = v) :
    wpOp arm64V4Arch lm envCtx cfg ab onExit (.store w addrVar valVar) env k =
      (arm64V4Arch.emitLeak lm (.memWrite ea w) ∗
        |==> (wpWritable arm64V4Arch.logic ea w.bytes ∗
          (AtomSep.ptsTo ea .full (Val.encodeLE w v) -∗ k env))) := by
  simp only [wpOp, hEa, hVal, Val.as64]; rfl

private theorem wpAtEffAt_frame_mono_bupd {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {P1 P2 R : AtomSep.SepProp}
    (hPost : (P1 ∗ R) ⊢ |==> P2) :
    ((arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc P1 ∗ R) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc P2 :=
  (arm64L0MachineOpt useTpidr).wpAtEffAt_conseq_bupd (AtomSep.Entails.refl _)
    ((arm64L0MachineOpt useTpidr).wpAtEffAt_frame R (AtomSep.Entails.refl _)) hPost

private theorem sepConj_sepExists_elim {α : Sort _} {P Q : AtomSep.SepProp}
    {Φ : α → AtomSep.SepProp} (h : ∀ x, (P ∗ Φ x) ⊢ Q) :
    (P ∗ (∃ₛ x, Φ x)) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_right]
  exact AtomSep.sepExists_elim h

private theorem sepConj_pure_elim {P Q : AtomSep.SepProp} {φ : Prop}
    (h : φ → P ⊢ Q) : (P ∗ ⌜φ⌝) ⊢ Q := by
  refine AtomSep.Entails.trans (by sep_perm : P ∗ ⌜φ⌝ ⊢ ⌜φ⌝ ∗ P) ?_
  exact AtomSep.pure_sepConj_elim_left h

private theorem sepConj_pure_sepConj_elim {P R Q : AtomSep.SepProp} {φ : Prop}
    (h : φ → (P ∗ R) ⊢ Q) : (P ∗ (⌜φ⌝ ∗ R)) ⊢ Q := by
  refine AtomSep.Entails.trans (by sep_perm : P ∗ (⌜φ⌝ ∗ R) ⊢ ⌜φ⌝ ∗ (P ∗ R)) ?_
  exact AtomSep.pure_sepConj_elim_left h

private theorem wand_mono_r {P Q1 Q2 : AtomSep.SepProp} (h : Q1 ⊢ Q2) :
    (P -∗ Q1) ⊢ (P -∗ Q2) :=
  AtomSep.sepImp_mono (AtomSep.Entails.refl P) h

private theorem arm64InsnSim_prep (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr) (addr : AddrMode) (mw : MemW)
    (st : Arm64StepState) (ops : List Op) (res : AddrCheckRes)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp) (Q : AtomSep.SepProp)
    (hAddr : checkAddrOps st addr mw ops = some res)
    (hBody :
      let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
      LocMap.EnvMatches Arm64Loc.readLoc st.locMap env s →
      s.sp = fs0.currentSp →
      s.tpidrEl0 = cfg.tlsBase →
      ∀ (pAddr : List Val),
        pAddr.length = res.pushed →
        AtomSep.checkAddrSPAlignedPure (AtomSep.MachineRegs.ofState s) addr = true →
        envGet (pAddr ++ env) res.eaVar =
          .int .w64 (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 →
        (∀ wbV, res.wbVar? = some wbV →
          ∃ base newBase,
            (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 = some (base, newBase) ∧
            envGet (pAddr ++ env) wbV = .int .w64 newBase) →
        (((arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
          arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
          PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
          retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s) ∗
          wpOps arm64V4Arch lm envCtx cfg fs.ab onExit res.restOps (pAddr ++ env) k) ⊢ Q) :
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢ Q := by
  let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono (l1Ctx_to_ditCtx useTpidr lm ctx)
      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
        (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
          (AtomSep.sepConj_mono (l1StepRel_unpack useTpidr lm cfg cc fs st env tr s) (AtomSep.Entails.refl _))))) ?_
  refine AtomSep.Entails.trans (by sep_perm :
    ((arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      (⌜LocMap.EnvMatches Arm64Loc.readLoc st.locMap env s ∧
          s.sp = fs0.currentSp ∧ s.tpidrEl0 = cfg.tlsBase⌝ ∗
        arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
        PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s) ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
    (⌜LocMap.EnvMatches Arm64Loc.readLoc st.locMap env s ∧
        s.sp = fs0.currentSp ∧ s.tpidrEl0 = cfg.tlsBase⌝ ∗
      (((arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
        arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
        PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s) ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k))) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_
  have hMatchDec : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s := by
    have hEqM : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s =
        LocMap.EnvMatches Arm64Loc.readLoc st.locMap env s := by congr 1
    rwa [hEqM]
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
      (checkAddrOps_wp lm envCtx cfg fs.ab onExit st addr mw ops res env s k hMatchDec hAddr)) ?_
  refine sepConj_sepExists_elim fun pAddr => ?_
  refine sepConj_pure_sepConj_elim fun ⟨hpLen, hSpAl, hEa, hWbAddr⟩ => ?_
  exact hBody hMatch hSpEq hTlsEq pAddr hpLen hSpAl hEa hWbAddr

private theorem readLoc_ofVReg_eq (s : _root_.Arm64.State) (vt : VReg) :
    Arm64Loc.readLoc s (Arm64Loc.ofVReg vt) = .v128 (s.readVReg128 vt) := by
  have hBv : BitVec.ofNat 5 vt.toNat = vt := by ext i hi; simp
  simp [Arm64Loc.readLoc, Arm64Loc.ofVReg, CpuState.readVReg128, hBv]

private theorem evalAddrModePure_snd_eq (s : _root_.Arm64.State) (addr : AddrMode) :
    (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 = (evalAddrMode s addr).2 := by
  cases addr <;> simp [AtomSep.evalAddrModePure, evalAddrMode]

private theorem checkLdrSimdInsn_sound_core {useTpidr : Bool} (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (sz : SimdMemSize) (vt : VReg) (addr : AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hBitcast : v128FromRawId? sz ≠ none → Arm64SimdBitcastOk)
    (hChk : checkLdrSimdInsn cc sz vt addr st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.ldrSimd sz vt addr) st st' ops := by
  intro envCtx cfg fs onExit env tr s k
  let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
  simp only [checkLdrSimdInsn] at hChk
  cases hAddr : checkAddrOps st addr (simdMemW sz) ops with
  | none => simp [hAddr] at hChk
  | some res =>
    simp only [hAddr] at hChk
    refine arm64InsnSim_prep useTpidr lm ctx envCtx cfg cc fs onExit pc (.ldrSimd sz vt addr) addr
      (simdMemW sz) st ops res env tr s k _ hAddr
      fun hMatch hSpEq hTlsEq pAddr hpLen hSpAl hEa hWbAddr => ?_
    have hSpAlPure : AtomSep.checkMemSPAligned (.ldrSimd sz vt addr)
        (AtomSep.MachineRegs.ofState s) = true := hSpAl
    let ea := (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1
    let rbWb := AtomSep.applyAddrWritebackPure (AtomSep.MachineRegs.ofState s)
      (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2
    cases hRid : v128FromRawId? sz with
    | none =>
      have hQ128 : sz = .Q128 := by cases sz <;> simp [v128FromRawId?] at hRid; rfl
      subst hQ128
      simp only [hRid] at hChk
      split at hChk
      · rename_i hOpsEq
        rw [arm64OpsEq_iff] at hOpsEq
        cases hWbChk : checkAddrWbUpdate cc st addr (st.locMap.shift (res.pushed + 1))
            (res.wbVar?.map (· + 1)) with
        | none => simp [hWbChk] at hChk
        | some wbRes =>
          rcases wbRes with ⟨lm1, spOff1⟩
          simp only [hWbChk] at hChk
          cases hVrChk : checkVRegWriteUpdate cc st vt lm1 0 with
          | none => simp [hVrChk] at hChk
          | some lm2 =>
            simp only [hVrChk, Option.some.injEq] at hChk
            subst hChk
            rw [hOpsEq]
            simp only [wpOps, simdMemW]
            refine wpAtEffAt_wpOp_load_elim lm envCtx cfg fs.ab .w128 res.eaVar ea
              (pAddr ++ env) k hEa ?_
            refine sepConj_sepExists_elim fun dq => ?_
            refine sepConj_sepExists_elim fun bs => ?_
            refine sepConj_pure_sepConj_elim fun hBsLen => ?_
            let v128 : BitVec 128 := AtomSep.decodeSimdSizedPure .Q128 bs 0
            have hDecVal : Val.decodeLE .w128 bs = .v128 v128 := rfl
            rw [hDecVal]
            have hStep := arm64_step_mem_read_wp_opt useTpidr lm (onExit := onExit) (pc := pc)
              (nextPc := pc + 4#64) (ea := ea) (insn := .ldrSimd .Q128 vt addr) (s := s)
              (rb' := rbWb.writeVReg128 vt v128) (dq := dq) (width := 16) (bs := bs)
              (tr := tr) (effs := [.memRead ea 16])
              hSpAlPure (by simp [AtomSep.evalMemReadAddr?, ea]) hBsLen
              rfl
              (by simp [AtomSep.Effects.evalMemReadEff?, ea])
              rfl rfl
            have hCred : arm64V4Arch.emitLeak lm (.memRead ea .w128) ⊢ modeCredits lm 16 :=
              emitLeak_memRead_to_credits lm ea .w128
            refine AtomSep.Entails.trans
              (AtomSep.sepConj_mono
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hCred)
                (AtomSep.Entails.refl _)) ?_
            refine AtomSep.Entails.trans (by sep_perm :
              ((((arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64ModeCtx lm ∗
                  arm64DecodedAt pc (.ldrSimd .Q128 vt addr) ∗
                  arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s) ∗
                  modeCredits lm 16) ∗
                (AtomSep.ptsTo ea dq bs ∗
                  (AtomSep.ptsTo ea dq bs -∗ k (.v128 v128 :: (pAddr ++ env))))) ⊢
              ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
                  arm64DecodedAt pc (.ldrSimd .Q128 vt addr) ∗
                  modeCredits lm 16 ∗
                  arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗ AtomSep.ptsTo ea dq bs) ∗
                (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                 retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                 (AtomSep.ptsTo ea dq bs -∗ k (.v128 v128 :: (pAddr ++ env)))))) ?_
            refine AtomSep.Entails.trans (AtomSep.sepConj_mono hStep (AtomSep.Entails.refl _)) ?_
            refine wpAtEffAt_frame_mono ?_
            let env' := .v128 v128 :: (pAddr ++ env)
            let s' := arm64ApplyRegs (rbWb.writeVReg128 vt v128) s
            let fs1 : FrameState Arm64Loc := { fs with spOffset := spOff1 }
            have hMatchShift : LocMap.EnvMatches Arm64Loc.readLoc
                (st.locMap.shift (res.pushed + 1)) env' s := by
              have hLen' : (Val.v128 v128 :: pAddr).length = res.pushed + 1 := by
                simp [hpLen]
              have hEqE : env' = (Val.v128 v128 :: pAddr) ++ env := rfl
              rw [hEqE, ← hLen']
              exact LocMap.envMatches_shift hMatch
            have hWbEnv' : ∀ wbV, res.wbVar?.map (· + 1) = some wbV →
                ∃ base newBase,
                  (evalAddrMode s addr).2 = some (base, newBase) ∧
                  envGet env' wbV = .int .w64 newBase := by
              intro wbV hMap
              cases hW : res.wbVar? with
              | none => simp [hW] at hMap
              | some wb0 =>
                simp only [hW, Option.map_some, Option.some.injEq] at hMap
                subst hMap
                obtain ⟨base, newBase, hE, hG⟩ := hWbAddr wb0 hW
                rw [evalAddrModePure_snd_eq] at hE
                exact ⟨base, newBase, hE, by rw [envGet_cons_succ]; exact hG⟩
            obtain ⟨hM1, hSp1, hTls1, hPm1, hRet1⟩ :=
              checkAddrWbUpdate_post (useTpidr := useTpidr) (fs := fs0) rfl hSpEq hWbChk hMatchShift hWbEnv'
            obtain ⟨hM2, hSp2, hTls2, hPm2, hRet2⟩ :=
              checkVRegWriteUpdate_regs (useTpidr := useTpidr) (fs := fs1) (v := v128) hVrChk hM1 (envGet_cons_zero _ _)
            refine AtomSep.Entails.trans (by sep_perm :
              ((arm64StateOwnOpt useTpidr s' ∗
                  (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ AsmCore.Effect.pc pc :: [.memRead ea 16]) ∗
                  AtomSep.ptsTo ea dq bs) ∗
                (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                 retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                 (AtomSep.ptsTo ea dq bs -∗ k env'))) ⊢
              (arm64StateOwnOpt useTpidr s' ∗
                (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ AsmCore.Effect.pc pc :: [.memRead ea 16]) ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                (AtomSep.ptsTo ea dq bs ∗ (AtomSep.ptsTo ea dq bs -∗ k env')))) ?_
            refine AtomSep.Entails.trans
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepImp_mp_symm _ _))))) ?_
            rw [← (hPm2.trans hPm1), ← (hRet2.trans hRet1)]
            exact l1Post_pack useTpidr lm cfg cc fs { st with locMap := lm2, spOffset := spOff1 } k
              s' env' (tr ++ AsmCore.Effect.pc pc :: [.memRead ea 16])
              hM2 (hSp2.trans hSp1) (hTls2.trans (hTls1.trans hTlsEq))
      · simp at hChk
    | some rid =>
      have hBC := hBitcast (by simp [hRid])
      have hScalar : ∃ w, simdScalarW? sz = some w := by
        cases sz <;> simp [v128FromRawId?] at hRid <;> exact ⟨_, rfl⟩
      rcases hScalar with ⟨w, hSw⟩
      simp only [hRid] at hChk
      split at hChk
      · rename_i hOpsEq
        rw [arm64OpsEq_iff] at hOpsEq
        cases hWbChk : checkAddrWbUpdate cc st addr (st.locMap.shift (res.pushed + 2))
            (res.wbVar?.map (· + 2)) with
        | none => simp [hWbChk] at hChk
        | some wbRes =>
          rcases wbRes with ⟨lm1, spOff1⟩
          simp only [hWbChk] at hChk
          cases hVrChk : checkVRegWriteUpdate cc st vt lm1 0 with
          | none => simp [hVrChk] at hChk
          | some lm2 =>
            simp only [hVrChk, Option.some.injEq] at hChk
            subst hChk
            rw [hOpsEq]
            simp only [wpOps]
            refine wpAtEffAt_wpOp_load_elim lm envCtx cfg fs.ab (simdMemW sz) res.eaVar ea
              (pAddr ++ env) _ hEa ?_
            refine sepConj_sepExists_elim fun dq => ?_
            refine sepConj_sepExists_elim fun bs => ?_
            refine sepConj_pure_sepConj_elim fun hBsLen => ?_
            have hBsLenSz : bs.length = sz.bytes := by rwa [simdMemW_bytes] at hBsLen
            obtain ⟨eff, hTab⟩ := hBC.fromTable sz rid hRid
            obtain ⟨vScalar, hDecEq, hExtEq⟩ := decodeLE_scalar_eq sz w bs hSw
            have hRel := hBC.fromRel cfg sz w rid vScalar hSw hRid
            rw [hDecEq]
            let v128 : BitVec 128 := vScalar.zeroExtend 128
            have hCastElim :
                (AtomSep.ptsTo ea dq bs -∗
                  wpOp arm64V4Arch lm envCtx cfg fs.ab onExit (.isaRaw rid [0])
                    (.int w vScalar :: (pAddr ++ env)) k) ⊢
                (AtomSep.ptsTo ea dq bs -∗ k (.v128 v128 :: .int w vScalar :: (pAddr ++ env))) := by
              refine wand_mono_r ?_
              exact wpOp_isaRaw_ditSafe_elim lm envCtx cfg fs.ab onExit rid eff .v128
                0 (.int w vScalar :: (pAddr ++ env)) (.v128 v128) k hTab
                (by simpa [envGetList] using hRel)
            have hStep := arm64_step_mem_read_wp_opt useTpidr lm (onExit := onExit) (pc := pc)
              (nextPc := pc + 4#64) (ea := ea) (insn := .ldrSimd sz vt addr) (s := s)
              (rb' := rbWb.writeVReg128 vt v128) (dq := dq) (width := sz.bytes) (bs := bs)
              (tr := tr) (effs := [.memRead ea sz.bytes])
              hSpAlPure (by simp [AtomSep.evalMemReadAddr?, ea]) hBsLenSz
              (by dsimp only [v128]; rw [hExtEq]; rfl)
              (by simp [AtomSep.Effects.evalMemReadEff?, ea])
              rfl rfl
            have hCred : arm64V4Arch.emitLeak lm (.memRead ea (simdMemW sz)) ⊢
                modeCredits lm sz.bytes := by
              simpa [simdMemW_bytes] using emitLeak_memRead_to_credits lm ea (simdMemW sz)
            refine AtomSep.Entails.trans
              (AtomSep.sepConj_mono
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hCred)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hCastElim)) ?_
            refine AtomSep.Entails.trans (by sep_perm :
              ((((arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64ModeCtx lm ∗
                  arm64DecodedAt pc (.ldrSimd sz vt addr) ∗
                  arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s) ∗
                  modeCredits lm sz.bytes) ∗
                (AtomSep.ptsTo ea dq bs ∗
                  (AtomSep.ptsTo ea dq bs -∗ k (.v128 v128 :: .int w vScalar :: (pAddr ++ env))))) ⊢
              ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
                  arm64DecodedAt pc (.ldrSimd sz vt addr) ∗
                  modeCredits lm sz.bytes ∗
                  arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗ AtomSep.ptsTo ea dq bs) ∗
                (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                 retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                 (AtomSep.ptsTo ea dq bs -∗ k (.v128 v128 :: .int w vScalar :: (pAddr ++ env)))))) ?_
            refine AtomSep.Entails.trans (AtomSep.sepConj_mono hStep (AtomSep.Entails.refl _)) ?_
            refine wpAtEffAt_frame_mono ?_
            let env' := .v128 v128 :: .int w vScalar :: (pAddr ++ env)
            let s' := arm64ApplyRegs (rbWb.writeVReg128 vt v128) s
            let fs1 : FrameState Arm64Loc := { fs with spOffset := spOff1 }
            have hMatchShift : LocMap.EnvMatches Arm64Loc.readLoc
                (st.locMap.shift (res.pushed + 2)) env' s := by
              have hLen' : (Val.v128 v128 :: Val.int w vScalar :: pAddr).length = res.pushed + 2 := by
                simp [hpLen]
              have hEqE : env' = (Val.v128 v128 :: Val.int w vScalar :: pAddr) ++ env := rfl
              rw [hEqE, ← hLen']
              exact LocMap.envMatches_shift hMatch
            have hWbEnv' : ∀ wbV, res.wbVar?.map (· + 2) = some wbV →
                ∃ base newBase,
                  (evalAddrMode s addr).2 = some (base, newBase) ∧
                  envGet env' wbV = .int .w64 newBase := by
              intro wbV hMap
              cases hW : res.wbVar? with
              | none => simp [hW] at hMap
              | some wb0 =>
                simp only [hW, Option.map_some, Option.some.injEq] at hMap
                subst hMap
                obtain ⟨base, newBase, hE, hG⟩ := hWbAddr wb0 hW
                rw [evalAddrModePure_snd_eq] at hE
                exact ⟨base, newBase, hE, by rw [envGet_cons_succ, envGet_cons_succ]; exact hG⟩
            obtain ⟨hM1, hSp1, hTls1, hPm1, hRet1⟩ :=
              checkAddrWbUpdate_post (useTpidr := useTpidr) (fs := fs0) rfl hSpEq hWbChk hMatchShift hWbEnv'
            obtain ⟨hM2, hSp2, hTls2, hPm2, hRet2⟩ :=
              checkVRegWriteUpdate_regs (useTpidr := useTpidr) (fs := fs1) (v := v128) hVrChk hM1 (envGet_cons_zero _ _)
            refine AtomSep.Entails.trans (by sep_perm :
              ((arm64StateOwnOpt useTpidr s' ∗
                  (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ AsmCore.Effect.pc pc :: [.memRead ea sz.bytes]) ∗
                  AtomSep.ptsTo ea dq bs) ∗
                (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                 retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                 (AtomSep.ptsTo ea dq bs -∗ k env'))) ⊢
              (arm64StateOwnOpt useTpidr s' ∗
                (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ AsmCore.Effect.pc pc :: [.memRead ea sz.bytes]) ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                (AtomSep.ptsTo ea dq bs ∗ (AtomSep.ptsTo ea dq bs -∗ k env')))) ?_
            refine AtomSep.Entails.trans
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepImp_mp_symm _ _))))) ?_
            rw [← (hPm2.trans hPm1), ← (hRet2.trans hRet1)]
            exact l1Post_pack useTpidr lm cfg cc fs { st with locMap := lm2, spOffset := spOff1 } k
              s' env' (tr ++ AsmCore.Effect.pc pc :: [.memRead ea sz.bytes])
              hM2 (hSp2.trans hSp1) (hTls2.trans (hTls1.trans hTlsEq))
      · simp at hChk

private theorem wpAtEffAt_bupd_elim {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {P Q : AtomSep.SepProp}
    (h : P ⊢ (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q) :
    (|==> P) ⊢ (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q := by
  refine AtomSep.Entails.trans (AtomSep.bupd_mono h) ?_
  simp only [L0Machine.wpAtEffAt, arm64L0MachineOpt_wpAtEff_eq]
  exact (AtomSep.Effects.instElimBupdWpAtEff onExit pc _).1

private theorem vreg_lookup_val {m : LocMap Arm64Loc} {env pAddr : List Val}
    {s : _root_.Arm64.State} {vt : VReg} {k : Nat} {vVar : VarId}
    (hMatch : LocMap.EnvMatches Arm64Loc.readLoc m env s)
    (hpLen : pAddr.length = k)
    (hLk : @LocMap.lookup Arm64Loc arm64LocDecEq (m.shift k) (Arm64Loc.ofVReg vt) = some vVar) :
    envGet (pAddr ++ env) vVar = .v128 (s.readVReg128 vt) := by
  have hDec : arm64LocDecEq = (inferInstance : DecidableEq Arm64Loc) := Subsingleton.elim _ _
  rw [hDec] at hLk
  have hShift : LocMap.EnvMatches Arm64Loc.readLoc (m.shift k) (pAddr ++ env) s := by
    rw [← hpLen]
    exact LocMap.envMatches_shift hMatch
  have hEq := hShift (Arm64Loc.ofVReg vt) vVar hLk
  rw [readLoc_ofVReg_eq] at hEq
  exact hEq.symm

private theorem eval_step_add_ops (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (ea step : BitVec 64) (eaIdx : VarId) (env : List Val) (rest : List Op)
    (k : List Val → AtomSep.SepProp) (hEa : envGet env eaIdx = .int .w64 ea) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit
      (Op.pure (.const .w64 step) [] :: Op.pure (.bin .add .w64) [eaIdx + 1, 0] :: rest) env k =
      wpOps arm64V4Arch lm envCtx cfg ab onExit rest
        (.int .w64 (ea + step) :: .int .w64 step :: env) k := by
  rw [wpOps_pure_cons (pop := .const .w64 step) rfl]
  rw [wpOps_pure_cons (pop := .bin .add .w64) rfl]
  simp only [evalCorePureOp, envGetList, List.map, argAt, List.getD_cons_zero,
    List.getD_cons_succ, hEa, Val.asInt_int, evalBinOp]

private theorem checkStrSimdInsn_sound_core {useTpidr : Bool} (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (sz : SimdMemSize) (vt : VReg) (addr : AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hBitcast : v128ToRawId? sz ≠ none → Arm64SimdBitcastOk)
    (hChk : checkStrSimdInsn cc sz vt addr st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.strSimd sz vt addr) st st' ops := by
  intro envCtx cfg fs onExit env tr s k
  let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
  simp only [checkStrSimdInsn] at hChk
  cases hAddr : checkAddrOps st addr (simdMemW sz) ops with
  | none => simp [hAddr] at hChk
  | some res =>
    simp only [hAddr] at hChk
    cases hLkV : @LocMap.lookup Arm64Loc arm64LocDecEq (st.locMap.shift res.pushed)
        (Arm64Loc.ofVReg vt) with
    | none => simp [hLkV] at hChk
    | some vVar =>
      simp only [hLkV] at hChk
      refine arm64InsnSim_prep useTpidr lm ctx envCtx cfg cc fs onExit pc (.strSimd sz vt addr) addr
        (simdMemW sz) st ops res env tr s k _ hAddr
        fun hMatch hSpEq hTlsEq pAddr hpLen hSpAl hEa hWbAddr => ?_
      have hSpAlPure : AtomSep.checkMemSPAligned (.strSimd sz vt addr)
          (AtomSep.MachineRegs.ofState s) = true := hSpAl
      have hVVal : envGet (pAddr ++ env) vVar = .v128 (s.readVReg128 vt) :=
        vreg_lookup_val hMatch hpLen hLkV
      let ea := (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1
      let rbWb := AtomSep.applyAddrWritebackPure (AtomSep.MachineRegs.ofState s)
        (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2
      let newBs := AtomSep.encodeSimdSizedPure sz (s.readVReg128 vt)
      have hNewBsLen : newBs.length = sz.bytes := encodeSimdSizedPure_length sz _
      cases hRid : v128ToRawId? sz with
      | none =>
        have hQ128 : sz = .Q128 := by cases sz <;> simp [v128ToRawId?] at hRid; rfl
        subst hQ128
        simp only [hRid] at hChk
        split at hChk
        · rename_i hOpsEq
          rw [arm64OpsEq_iff] at hOpsEq
          cases hWbChk : checkAddrWbUpdate cc st addr (st.locMap.shift res.pushed) res.wbVar? with
          | none => simp [hWbChk] at hChk
          | some wbRes =>
            rcases wbRes with ⟨lm1, spOff1⟩
            simp only [hWbChk, Option.some.injEq] at hChk
            subst hChk
            rw [hOpsEq]
            simp only [wpOps, simdMemW]
            rw [wpOp_store_arm64 lm envCtx cfg fs.ab onExit .w128 res.eaVar vVar ea
              (.v128 (s.readVReg128 vt)) (pAddr ++ env) k hEa hVVal]
            have hEnc : Val.encodeLE .w128 (.v128 (s.readVReg128 vt)) = newBs := rfl
            rw [hEnc]
            have hStep := arm64_step_mem_write_wp_opt useTpidr lm (onExit := onExit) (pc := pc)
              (nextPc := pc + 4#64) (ea := ea) (insn := .strSimd .Q128 vt addr) (s := s)
              (rb' := rbWb) (newBs := newBs) (tr := tr) (effs := [.memWrite ea 16])
              hSpAlPure
              (by simp [AtomSep.evalMemWrite?, ea, rbWb, newBs])
              (by simp [AtomSep.Effects.evalMemWriteEff?, ea])
              rfl
            have hCred : arm64V4Arch.emitLeak lm (.memWrite ea .w128) ⊢ modeCredits lm 16 :=
              emitLeak_memWrite_to_credits lm ea .w128
            refine AtomSep.Entails.trans (sepConj_assoc_mid _ _ _) ?_
            refine AtomSep.Entails.trans
              (AtomSep.sepConj_mono
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hCred)
                (AtomSep.Entails.refl _)) ?_
            refine AtomSep.Entails.trans (AtomSep.bupd_frame_l _ _) (wpAtEffAt_bupd_elim ?_)
            refine AtomSep.Entails.trans (by sep_perm :
              ((((arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64ModeCtx lm ∗
                  arm64DecodedAt pc (.strSimd .Q128 vt addr) ∗
                  arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s) ∗
                  modeCredits lm 16) ∗
                (wpWritable arm64V4Arch.logic ea 16 ∗
                  (AtomSep.ptsTo ea .full newBs -∗ k (pAddr ++ env)))) ⊢
              ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
                  arm64DecodedAt pc (.strSimd .Q128 vt addr) ∗
                  modeCredits lm 16 ∗
                  arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                  wpWritable arm64V4Arch.logic ea 16) ∗
                (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                 retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                 (AtomSep.ptsTo ea .full newBs -∗ k (pAddr ++ env))))) ?_
            have hStep' : (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
                arm64DecodedAt pc (.strSimd .Q128 vt addr) ∗
                modeCredits lm 16 ∗ arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                wpWritable arm64V4Arch.logic ea 16) ⊢
              (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
                (arm64StateOwnOpt useTpidr (arm64ApplyRegs rbWb s) ∗
                  (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ AsmCore.Effect.pc pc :: [.memWrite ea 16]) ∗
                  AtomSep.ptsTo ea .full newBs) := by
              dsimp only [modeCredits]
              rw [show (16 : Nat) = newBs.length from hNewBsLen.symm]
              exact hStep
            refine AtomSep.Entails.trans (AtomSep.sepConj_mono hStep' (AtomSep.Entails.refl _)) ?_
            refine wpAtEffAt_frame_mono ?_
            let env' := pAddr ++ env
            let s' := arm64ApplyRegs rbWb s
            have hMatchShift : LocMap.EnvMatches Arm64Loc.readLoc
                (st.locMap.shift res.pushed) env' s := by
              rw [← hpLen]; exact LocMap.envMatches_shift hMatch
            have hWbEnv' : ∀ wbV, res.wbVar? = some wbV →
                ∃ base newBase,
                  (evalAddrMode s addr).2 = some (base, newBase) ∧
                  envGet env' wbV = .int .w64 newBase := by
              intro wbV hW
              obtain ⟨base, newBase, hE, hG⟩ := hWbAddr wbV hW
              rw [evalAddrModePure_snd_eq] at hE
              exact ⟨base, newBase, hE, hG⟩
            obtain ⟨hM1, hSp1, hTls1, hPm1, hRet1⟩ :=
              checkAddrWbUpdate_post (useTpidr := useTpidr) (fs := fs0) rfl hSpEq hWbChk hMatchShift hWbEnv'
            refine AtomSep.Entails.trans (by sep_perm :
              ((arm64StateOwnOpt useTpidr s' ∗
                  (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ AsmCore.Effect.pc pc :: [.memWrite ea 16]) ∗
                  AtomSep.ptsTo ea .full newBs) ∗
                (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                 retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                 (AtomSep.ptsTo ea .full newBs -∗ k env'))) ⊢
              (arm64StateOwnOpt useTpidr s' ∗
                (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ AsmCore.Effect.pc pc :: [.memWrite ea 16]) ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                (AtomSep.ptsTo ea .full newBs ∗ (AtomSep.ptsTo ea .full newBs -∗ k env')))) ?_
            refine AtomSep.Entails.trans
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepImp_mp_symm _ _))))) ?_
            rw [← hPm1, ← hRet1]
            exact l1Post_pack useTpidr lm cfg cc fs { st with locMap := lm1, spOffset := spOff1 } k
              s' env' (tr ++ AsmCore.Effect.pc pc :: [.memWrite ea 16])
              hM1 hSp1 (hTls1.trans hTlsEq)
        · simp at hChk
      | some rid =>
        have hBC := hBitcast (by simp [hRid])
        have hScalar : ∃ w, simdScalarW? sz = some w := by
          cases sz <;> simp [v128ToRawId?] at hRid <;> exact ⟨_, rfl⟩
        rcases hScalar with ⟨w, hSw⟩
        simp only [hRid] at hChk
        split at hChk
        · rename_i hOpsEq
          rw [arm64OpsEq_iff] at hOpsEq
          cases hWbChk : checkAddrWbUpdate cc st addr (st.locMap.shift (res.pushed + 1))
              (res.wbVar?.map (· + 1)) with
          | none => simp [hWbChk] at hChk
          | some wbRes =>
            rcases wbRes with ⟨lm1, spOff1⟩
            simp only [hWbChk, Option.some.injEq] at hChk
            subst hChk
            rw [hOpsEq]
            simp only [wpOps]
            obtain ⟨eff, hTab⟩ := hBC.toTable sz w rid hSw hRid
            have hRel := hBC.toRel cfg sz w rid (s.readVReg128 vt) hSw hRid
            let sVal : Val := .int w ((s.readVReg128 vt).truncate w.bits)
            have hRaw := wpOp_isaRaw_ditSafe_elim lm envCtx cfg fs.ab onExit rid eff (.int w)
              vVar (pAddr ++ env) sVal
              (fun env' => wpOp arm64V4Arch lm envCtx cfg fs.ab onExit
                (.store (simdMemW sz) (res.eaVar + 1) 0) env' k)
              hTab (by simp only [hVVal]; exact hRel)
            refine AtomSep.Entails.trans (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hRaw) ?_
            rw [wpOp_store_arm64 lm envCtx cfg fs.ab onExit (simdMemW sz) (res.eaVar + 1) 0 ea sVal
              (sVal :: (pAddr ++ env)) k (by rw [envGet_cons_succ]; exact hEa) (envGet_cons_zero _ _)]
            have hEnc : Val.encodeLE (simdMemW sz) sVal = newBs :=
              encodeLE_scalar_eq sz w (s.readVReg128 vt) hSw
            rw [hEnc, simdMemW_bytes]
            have hStep := arm64_step_mem_write_wp_opt useTpidr lm (onExit := onExit) (pc := pc)
              (nextPc := pc + 4#64) (ea := ea) (insn := .strSimd sz vt addr) (s := s)
              (rb' := rbWb) (newBs := newBs) (tr := tr) (effs := [.memWrite ea sz.bytes])
              hSpAlPure
              (by simp [AtomSep.evalMemWrite?, ea, rbWb, newBs])
              (by simp [AtomSep.Effects.evalMemWriteEff?, ea])
              rfl
            have hCred : arm64V4Arch.emitLeak lm (.memWrite ea (simdMemW sz)) ⊢
                modeCredits lm sz.bytes := by
              simpa [simdMemW_bytes] using emitLeak_memWrite_to_credits lm ea (simdMemW sz)
            refine AtomSep.Entails.trans (sepConj_assoc_mid _ _ _) ?_
            refine AtomSep.Entails.trans
              (AtomSep.sepConj_mono
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hCred)
                (AtomSep.Entails.refl _)) ?_
            refine AtomSep.Entails.trans (AtomSep.bupd_frame_l _ _) (wpAtEffAt_bupd_elim ?_)
            refine AtomSep.Entails.trans (by sep_perm :
              ((((arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64ModeCtx lm ∗
                  arm64DecodedAt pc (.strSimd sz vt addr) ∗
                  arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s) ∗
                  modeCredits lm sz.bytes) ∗
                (wpWritable arm64V4Arch.logic ea sz.bytes ∗
                  (AtomSep.ptsTo ea .full newBs -∗ k (sVal :: (pAddr ++ env))))) ⊢
              ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
                  arm64DecodedAt pc (.strSimd sz vt addr) ∗
                  modeCredits lm sz.bytes ∗
                  arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                  wpWritable arm64V4Arch.logic ea sz.bytes) ∗
                (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                 retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                 (AtomSep.ptsTo ea .full newBs -∗ k (sVal :: (pAddr ++ env)))))) ?_
            have hStep' : (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
                arm64DecodedAt pc (.strSimd sz vt addr) ∗
                modeCredits lm sz.bytes ∗ arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                wpWritable arm64V4Arch.logic ea sz.bytes) ⊢
              (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
                (arm64StateOwnOpt useTpidr (arm64ApplyRegs rbWb s) ∗
                  (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ AsmCore.Effect.pc pc :: [.memWrite ea sz.bytes]) ∗
                  AtomSep.ptsTo ea .full newBs) := by
              dsimp only [modeCredits]
              rw [hNewBsLen] at hStep
              exact hStep
            refine AtomSep.Entails.trans (AtomSep.sepConj_mono hStep' (AtomSep.Entails.refl _)) ?_
            refine wpAtEffAt_frame_mono ?_
            let env' := sVal :: (pAddr ++ env)
            let s' := arm64ApplyRegs rbWb s
            have hMatchShift : LocMap.EnvMatches Arm64Loc.readLoc
                (st.locMap.shift (res.pushed + 1)) env' s := by
              have hLen' : (sVal :: pAddr).length = res.pushed + 1 := by simp [hpLen]
              have hEqE : env' = (sVal :: pAddr) ++ env := rfl
              rw [hEqE, ← hLen']
              exact LocMap.envMatches_shift hMatch
            have hWbEnv' : ∀ wbV, res.wbVar?.map (· + 1) = some wbV →
                ∃ base newBase,
                  (evalAddrMode s addr).2 = some (base, newBase) ∧
                  envGet env' wbV = .int .w64 newBase := by
              intro wbV hMap
              cases hW : res.wbVar? with
              | none => simp [hW] at hMap
              | some wb0 =>
                simp only [hW, Option.map_some, Option.some.injEq] at hMap
                subst hMap
                obtain ⟨base, newBase, hE, hG⟩ := hWbAddr wb0 hW
                rw [evalAddrModePure_snd_eq] at hE
                exact ⟨base, newBase, hE, by rw [envGet_cons_succ]; exact hG⟩
            obtain ⟨hM1, hSp1, hTls1, hPm1, hRet1⟩ :=
              checkAddrWbUpdate_post (useTpidr := useTpidr) (fs := fs0) rfl hSpEq hWbChk hMatchShift hWbEnv'
            refine AtomSep.Entails.trans (by sep_perm :
              ((arm64StateOwnOpt useTpidr s' ∗
                  (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ AsmCore.Effect.pc pc :: [.memWrite ea sz.bytes]) ∗
                  AtomSep.ptsTo ea .full newBs) ∗
                (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                 retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                 (AtomSep.ptsTo ea .full newBs -∗ k env'))) ⊢
              (arm64StateOwnOpt useTpidr s' ∗
                (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ AsmCore.Effect.pc pc :: [.memWrite ea sz.bytes]) ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                (AtomSep.ptsTo ea .full newBs ∗ (AtomSep.ptsTo ea .full newBs -∗ k env')))) ?_
            refine AtomSep.Entails.trans
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepImp_mp_symm _ _))))) ?_
            rw [← hPm1, ← hRet1]
            exact l1Post_pack useTpidr lm cfg cc fs { st with locMap := lm1, spOffset := spOff1 } k
              s' env' (tr ++ AsmCore.Effect.pc pc :: [.memWrite ea sz.bytes])
              hM1 hSp1 (hTls1.trans hTlsEq)
        · simp at hChk

private theorem checkLdpSimdInsn_sound_core {useTpidr : Bool} (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (sz : SimdMemSize) (vt1 vt2 : VReg)
    (addr : AddrMode) (st st' : Arm64StepState) (ops : List Op)
    (hBitcast : v128FromRawId? sz ≠ none → Arm64SimdBitcastOk)
    (hPair : Arm64PairMemHookOpt useTpidr lm)
    (hChk : checkLdpSimdInsn cc sz vt1 vt2 addr st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.ldpSimd sz vt1 vt2 addr) st st' ops := by
  intro envCtx cfg fs onExit env tr s k
  let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
  simp only [checkLdpSimdInsn] at hChk
  cases hAddr : checkAddrOps st addr (simdMemW sz) ops with
  | none => simp [hAddr] at hChk
  | some res =>
    simp only [hAddr] at hChk
    refine arm64InsnSim_prep useTpidr lm ctx envCtx cfg cc fs onExit pc (.ldpSimd sz vt1 vt2 addr) addr
      (simdMemW sz) st ops res env tr s k _ hAddr
      fun hMatch hSpEq hTlsEq pAddr hpLen hSpAl hEa hWbAddr => ?_
    have hSpAlPure : AtomSep.checkMemSPAligned (.ldpSimd sz vt1 vt2 addr)
        (AtomSep.MachineRegs.ofState s) = true := hSpAl
    let ea := (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1
    let step := BitVec.ofNat 64 sz.bytes
    let ea2 := ea + step
    let rbWb := AtomSep.applyAddrWritebackPure (AtomSep.MachineRegs.ofState s)
      (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2
    -- Shared pair-read step + double VReg postcondition finisher
    have hPairFinish :
        ∀ (kPush : Nat) (v1Idx : VarId) (lm1 lm2 lm3 : LocMap Arm64Loc) (spOff1 : Int)
          (dq1 : AtomSep.Dfrac) (bs1 : List (BitVec 8))
          (envOf : List (BitVec 8) → List Val),
        bs1.length = (simdMemW sz).bytes →
        checkAddrWbUpdate cc st addr (st.locMap.shift (res.pushed + kPush))
          (res.wbVar?.map (· + kPush)) = some (lm1, spOff1) →
        checkVRegWriteUpdate cc st vt1 lm1 v1Idx = some lm2 →
        checkVRegWriteUpdate cc st vt2 lm2 0 = some lm3 →
        (∀ bs2, bs2.length = (simdMemW sz).bytes →
          ∃ pfx : List Val,
            pfx.length = kPush ∧
            envOf bs2 = pfx ++ (pAddr ++ env) ∧
            envGet (envOf bs2) v1Idx = .v128 (AtomSep.decodeSimdSizedPure sz bs1 0) ∧
            envGet (envOf bs2) 0 = .v128 (AtomSep.decodeSimdSizedPure sz bs2 0)) →
        ((((arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64ModeCtx lm ∗
            arm64DecodedAt pc (.ldpSimd sz vt1 vt2 addr) ∗
            arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
            PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
            retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s) ∗
            arm64V4Arch.emitLeak lm (.memRead ea (simdMemW sz))) ∗
          (AtomSep.ptsTo ea dq1 bs1 ∗
            (AtomSep.ptsTo ea dq1 bs1 -∗
              arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 (simdMemW sz).bytes) (simdMemW sz)) ∗
              ((∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
                  ⌜bs2.length = (simdMemW sz).bytes⌝ ∗
                  AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW sz).bytes) dq2 bs2 ∗
                  (AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW sz).bytes) dq2 bs2 -∗
                    k (envOf bs2)))
               ∨ₛ
               (AtomSep.ptsToUninit (ea + BitVec.ofNat 64 (simdMemW sz).bytes) (simdMemW sz).bytes ∗
                  ∀ₛ bs2 : List (BitVec 8),
                    ⌜bs2.length = (simdMemW sz).bytes⌝ -∗
                      AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW sz).bytes) .full bs2 -∗
                        k (envOf bs2)))))) ⊢
        (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
          (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
            L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := spOff1 }
              lm3 st.savedMap st.retState env' tr' s' ∗ k env') := by
      intro kPush v1Idx lm1 lm2 lm3 spOff1 dq1 bs1 envOf hLen1 hWbChk hVr1 hVr2 hEnvSpec
      haveI := sepEffFrag_emitLeak_memRead lm (ea + BitVec.ofNat 64 (simdMemW sz).bytes) (simdMemW sz)
      have hle1 : bs1.length ≤ 2 ^ 64 := by
        have hSz : (simdMemW sz).bytes ≤ 16 := by cases sz <;> decide
        omega
      have hle2 : (simdMemW sz).bytes ≤ 2 ^ 64 := by cases sz <;> decide
      have hdisj : ∀ a : BitVec 64, (a - ea).toNat < bs1.length →
          ¬ (a - (ea + BitVec.ofNat 64 (simdMemW sz).bytes)).toNat < (simdMemW sz).bytes := by
        simpa [hLen1] using disjoint_ea_add_memW ea (simdMemW sz)
      refine wpAtEffAt_pair_load_or_elim hle1 hle2 hdisj ?_
      have hLen1Sz : bs1.length = sz.bytes := by rwa [simdMemW_bytes] at hLen1
      refine AtomSep.Entails.trans
        (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
          (hPair.load_wand_extract ea (simdMemW sz) dq1 bs1 (fun bs2 => k (envOf bs2)) hLen1)) ?_
      refine AtomSep.Entails.trans (sepConj_assoc_mid _ _ _) ?_
      refine sepConj_sepExists_elim fun dq2 => ?_
      refine sepConj_sepExists_elim fun bs2 => ?_
      refine sepConj_pure_sepConj_elim fun hLen2 => ?_
      have hLen2Sz : bs2.length = sz.bytes := by rwa [simdMemW_bytes] at hLen2
      obtain ⟨pfx, hPfxLen, hEnvEq, hV1Get, hV2Get⟩ := hEnvSpec bs2 hLen2
      let v1 := AtomSep.decodeSimdSizedPure sz bs1 0
      let v2 := AtomSep.decodeSimdSizedPure sz bs2 0
      let rb1 := rbWb.writeVReg128 vt1 v1
      let rb2 := rb1.writeVReg128 vt2 v2
      let effs : List (AsmCore.Effect RegWidth) := [.memRead ea sz.bytes, .memRead ea2 sz.bytes]
      have hTwo : bs1.length + bs2.length = 2 * sz.bytes := by omega
      have hReadAddr : AtomSep.evalMemReadAddr? pc (.ldpSimd sz vt1 vt2 addr)
          (AtomSep.MachineRegs.ofState s) = some (ea, bs1.length + bs2.length) := by
        rw [hTwo]; cases sz <;> simp [AtomSep.evalMemReadAddr?, ea]
      have hReadFin : AtomSep.evalMemReadFinish? pc (.ldpSimd sz vt1 vt2 addr)
          (AtomSep.MachineRegs.ofState s) (bs1 ++ bs2) = some (pc + 4#64, rb2) := by
        change some (pc + 4#64,
          (rbWb.writeVReg128 vt1 (AtomSep.decodeSimdSizedPure sz (bs1 ++ bs2) 0)).writeVReg128
            vt2 (AtomSep.decodeSimdSizedPure sz (bs1 ++ bs2) sz.bytes)) = some (pc + 4#64, rb2)
        rw [decodeSimdSizedPure_append_zero sz hLen1Sz,
            decodeSimdSizedPure_append_step sz hLen1Sz]
      have hReadEff : AtomSep.Effects.evalMemReadEff? pc (.ldpSimd sz vt1 vt2 addr)
          (AtomSep.MachineRegs.ofState s) = some effs := by
        simp [AtomSep.Effects.evalMemReadEff?, effs, ea, ea2, step]
      have hStep := hPair.step_mem_read_pair_wp (onExit := onExit) (pc := pc)
        (nextPc := pc + 4#64) (ea := ea) (insn := .ldpSimd sz vt1 vt2 addr) (s := s)
        (rb' := rb2) (dq1 := dq1) (dq2 := dq2) (bs1 := bs1) (bs2 := bs2)
        (tr := tr) (effs := effs)
        hSpAlPure hReadAddr hReadFin hReadEff rfl rfl
      have hCred :
          (arm64V4Arch.emitLeak lm (.memRead ea (simdMemW sz)) ∗
            arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 (simdMemW sz).bytes) (simdMemW sz))) ⊢
          modeCredits lm (bs1.length + bs2.length) := by
        simpa [hLen1, hLen2] using
          emitLeak_memRead_pair_to_credits lm ea (ea + BitVec.ofNat 64 (simdMemW sz).bytes) (simdMemW sz)
      have hEa2Eq : ea + BitVec.ofNat 64 (simdMemW sz).bytes = ea + BitVec.ofNat 64 bs1.length := by
        rw [hLen1]
      rw [hEa2Eq]
      refine AtomSep.Entails.trans (by sep_perm :
        ((((arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64ModeCtx lm ∗
            arm64DecodedAt pc (.ldpSimd sz vt1 vt2 addr) ∗
            arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
            PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
            retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s) ∗
            arm64V4Arch.emitLeak lm (.memRead ea (simdMemW sz))) ∗
            arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 bs1.length) (simdMemW sz))) ∗
          (AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2 ∗
            ((AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2) -∗
              k (envOf bs2))) ⊢
        ((arm64V4Arch.emitLeak lm (.memRead ea (simdMemW sz)) ∗
            arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 bs1.length) (simdMemW sz))) ∗
          (((arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64ModeCtx lm ∗
            arm64DecodedAt pc (.ldpSimd sz vt1 vt2 addr) ∗
            arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
            PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
            retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s) ∗
          AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2 ∗
          ((AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2) -∗
            k (envOf bs2))))) ?_
      have hCred' :
          (arm64V4Arch.emitLeak lm (.memRead ea (simdMemW sz)) ∗
            arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 bs1.length) (simdMemW sz))) ⊢
          modeCredits lm (bs1.length + bs2.length) := by
        simpa [hEa2Eq] using hCred
      refine AtomSep.Entails.trans (AtomSep.sepConj_mono hCred' (AtomSep.Entails.refl _)) ?_
      refine AtomSep.Entails.trans (by sep_perm :
        (modeCredits lm (bs1.length + bs2.length) ∗
          (((arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64ModeCtx lm ∗
            arm64DecodedAt pc (.ldpSimd sz vt1 vt2 addr) ∗
            arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
            PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
            retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s) ∗
          AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2 ∗
          ((AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2) -∗
            k (envOf bs2)))) ⊢
        ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
            arm64DecodedAt pc (.ldpSimd sz vt1 vt2 addr) ∗
            modeCredits lm (bs1.length + bs2.length) ∗
            arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
            AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2) ∗
          (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
            retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
            ((AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2) -∗
              k (envOf bs2))))) ?_
      have hStep' : (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
          arm64DecodedAt pc (.ldpSimd sz vt1 vt2 addr) ∗
          modeCredits lm (bs1.length + bs2.length) ∗
          arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
          AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2) ⊢
        (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
          (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb2 s) ∗
            (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ AsmCore.Effect.pc pc :: effs) ∗
            AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2) := by
        cases lm <;> simpa [modeCredits] using hStep
      refine AtomSep.Entails.trans (AtomSep.sepConj_mono hStep' (AtomSep.Entails.refl _)) ?_
      refine wpAtEffAt_frame_mono ?_
      let env' := envOf bs2
      let s' := arm64ApplyRegs rb2 s
      let fs1 : FrameState Arm64Loc := { fs with spOffset := spOff1 }
      have hMatchShift : LocMap.EnvMatches Arm64Loc.readLoc
          (st.locMap.shift (res.pushed + kPush)) env' s := by
        have hLenTot : (pfx ++ pAddr).length = res.pushed + kPush := by
          simp [hPfxLen, hpLen]; omega
        have hEqE : env' = (pfx ++ pAddr) ++ env := by
          dsimp only [env']; rw [hEnvEq, List.append_assoc]
        rw [hEqE, ← hLenTot]
        exact LocMap.envMatches_shift hMatch
      have hWbEnv' : ∀ wbV, res.wbVar?.map (· + kPush) = some wbV →
          ∃ base newBase,
            (evalAddrMode s addr).2 = some (base, newBase) ∧
            envGet env' wbV = .int .w64 newBase := by
        intro wbV hMap
        cases hW : res.wbVar? with
        | none => simp [hW] at hMap
        | some wb0 =>
          simp only [hW, Option.map_some, Option.some.injEq] at hMap
          subst hMap
          obtain ⟨base, newBase, hE, hG⟩ := hWbAddr wb0 hW
          rw [evalAddrModePure_snd_eq] at hE
          refine ⟨base, newBase, hE, ?_⟩
          dsimp only [env']
          rw [hEnvEq, ← hPfxLen, envGet_append_add]
          exact hG
      obtain ⟨hM1, hSp1, hTls1, hPm1, hRet1⟩ :=
        checkAddrWbUpdate_post (useTpidr := useTpidr) (fs := fs0) rfl hSpEq hWbChk hMatchShift hWbEnv'
      obtain ⟨hM2, hSp2, hTls2, hPm2, hRet2⟩ :=
        checkVRegWriteUpdate_regs (useTpidr := useTpidr) (fs := fs1) (v := v1) hVr1 hM1 hV1Get
      obtain ⟨hM3, hSp3, hTls3, hPm3, hRet3⟩ :=
        checkVRegWriteUpdate_regs (useTpidr := useTpidr) (fs := fs1) (v := v2) hVr2 hM2 hV2Get
      refine AtomSep.Entails.trans (by sep_perm :
        ((arm64StateOwnOpt useTpidr s' ∗
            (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ AsmCore.Effect.pc pc :: effs) ∗
            AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2) ∗
          (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
           retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
           ((AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2) -∗
             k env'))) ⊢
        (arm64StateOwnOpt useTpidr s' ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ AsmCore.Effect.pc pc :: effs) ∗
          PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
          retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
          ((AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2) ∗
           ((AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2) -∗
             k env')))) ?_
      refine AtomSep.Entails.trans
        (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
          (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
            (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
              (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                (AtomSep.sepImp_mp_symm _ _))))) ?_
      rw [← (hPm3.trans (hPm2.trans hPm1)), ← (hRet3.trans (hRet2.trans hRet1))]
      exact l1Post_pack useTpidr lm cfg cc fs { st with locMap := lm3, spOffset := spOff1 } k
        s' env' (tr ++ AsmCore.Effect.pc pc :: effs)
        hM3 (hSp3.trans (hSp2.trans hSp1)) (hTls3.trans (hTls2.trans (hTls1.trans hTlsEq)))
    -- Split on Q128 vs scalar bitcast (interleaved or batched)
    cases hRid : v128FromRawId? sz with
    | none =>
      have hQ128 : sz = .Q128 := by cases sz <;> simp [v128FromRawId?] at hRid; rfl
      subst hQ128
      simp only [hRid] at hChk
      split at hChk
      · rename_i hOpsEq
        rw [arm64OpsEq_iff] at hOpsEq
        cases hWbChk : checkAddrWbUpdate cc st addr (st.locMap.shift (res.pushed + 4))
            (res.wbVar?.map (· + 4)) with
        | none => simp [hWbChk] at hChk
        | some wbRes =>
          rcases wbRes with ⟨lm1, spOff1⟩
          simp only [hWbChk] at hChk
          cases hVr1 : checkVRegWriteUpdate cc st vt1 lm1 3 with
          | none => simp [hVr1] at hChk
          | some lm2 =>
            simp only [hVr1] at hChk
            cases hVr2 : checkVRegWriteUpdate cc st vt2 lm2 0 with
            | none => simp [hVr2] at hChk
            | some lm3 =>
              simp only [hVr2, Option.some.injEq] at hChk
              subst hChk
              rw [hOpsEq]
              simp only [wpOps]
              refine wpAtEffAt_wpOp_load_elim lm envCtx cfg fs.ab (simdMemW .Q128) res.eaVar ea
                (pAddr ++ env) _ hEa ?_
              refine sepConj_sepExists_elim fun dq1 => ?_
              refine sepConj_sepExists_elim fun bs1 => ?_
              refine sepConj_pure_sepConj_elim fun hLen1 => ?_
              let v1 := AtomSep.decodeSimdSizedPure .Q128 bs1 0
              have hDec1 : Val.decodeLE (simdMemW .Q128) bs1 = .v128 v1 := rfl
              rw [hDec1]
              have hInner :
                  wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                    [Op.pure (.const .w64 step) [],
                     Op.pure (.bin .add .w64) [res.eaVar + 2, 0],
                     Op.load (simdMemW .Q128) 0]
                    (.v128 v1 :: (pAddr ++ env)) k =
                  (arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 (simdMemW .Q128).bytes)
                      (simdMemW .Q128)) ∗
                    ((∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
                        ⌜bs2.length = (simdMemW .Q128).bytes⌝ ∗
                        AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW .Q128).bytes) dq2 bs2 ∗
                        (AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW .Q128).bytes) dq2 bs2 -∗
                          k (.v128 (AtomSep.decodeSimdSizedPure .Q128 bs2 0) ::
                             .int .w64 ea2 :: .int .w64 step :: .v128 v1 :: (pAddr ++ env))))
                     ∨ₛ
                     (AtomSep.ptsToUninit (ea + BitVec.ofNat 64 (simdMemW .Q128).bytes)
                        (simdMemW .Q128).bytes ∗
                        ∀ₛ bs2 : List (BitVec 8),
                          ⌜bs2.length = (simdMemW .Q128).bytes⌝ -∗
                            AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW .Q128).bytes) .full bs2 -∗
                              k (.v128 (AtomSep.decodeSimdSizedPure .Q128 bs2 0) ::
                                 .int .w64 ea2 :: .int .w64 step :: .v128 v1 :: (pAddr ++ env))))) := by
                rw [eval_step_add_ops lm envCtx cfg fs.ab onExit ea step (res.eaVar + 1)
                  (.v128 v1 :: (pAddr ++ env)) _ k (by rw [envGet_cons_succ]; exact hEa)]
                simp only [wpOps]
                rw [wpOp_load_arm64 lm envCtx cfg fs.ab onExit (simdMemW .Q128) 0 ea2 _ k
                  (envGet_cons_zero _ _)]
                rfl
              change (_ ∗ (AtomSep.ptsTo ea dq1 bs1 ∗
                (AtomSep.ptsTo ea dq1 bs1 -∗
                  wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                    [Op.pure (.const .w64 step) [],
                     Op.pure (.bin .add .w64) [res.eaVar + 2, 0],
                     Op.load (simdMemW .Q128) 0]
                    (.v128 v1 :: (pAddr ++ env)) k))) ⊢ _
              rw [hInner]
              exact hPairFinish 4 3 lm1 lm2 lm3 spOff1 dq1 bs1
                (fun bs2 => .v128 (AtomSep.decodeSimdSizedPure .Q128 bs2 0) ::
                  .int .w64 ea2 :: .int .w64 step :: .v128 v1 :: (pAddr ++ env))
                hLen1 hWbChk hVr1 hVr2 (fun bs2 _ =>
                  ⟨[.v128 (AtomSep.decodeSimdSizedPure .Q128 bs2 0),
                    .int .w64 ea2, .int .w64 step, .v128 v1], rfl, rfl, rfl, rfl⟩)
      · simp at hChk
    | some rid =>
      have hBC := hBitcast (by simp [hRid])
      have hScalar : ∃ w, simdScalarW? sz = some w := by
        cases sz <;> simp [v128FromRawId?] at hRid <;> exact ⟨_, rfl⟩
      rcases hScalar with ⟨w, hSw⟩
      obtain ⟨eff, hTab⟩ := hBC.fromTable sz rid hRid
      simp only [hRid] at hChk
      by_cases hInter : arm64OpsEq res.restOps
          [Op.load (simdMemW sz) res.eaVar,
           Op.isaRaw rid [0],
           Op.pure (.const .w64 (BitVec.ofNat 64 sz.bytes)) [],
           Op.pure (.bin .add .w64) [res.eaVar + 3, 0],
           Op.load (simdMemW sz) 0,
           Op.isaRaw rid [0]] = true
      · simp only [hInter, ↓reduceIte] at hChk
        rw [arm64OpsEq_iff] at hInter
        cases hWbChk : checkAddrWbUpdate cc st addr (st.locMap.shift (res.pushed + 6))
            (res.wbVar?.map (· + 6)) with
        | none => simp [hWbChk] at hChk
        | some wbRes =>
          rcases wbRes with ⟨lm1, spOff1⟩
          simp only [hWbChk] at hChk
          cases hVr1 : checkVRegWriteUpdate cc st vt1 lm1 4 with
          | none => simp [hVr1] at hChk
          | some lm2 =>
            simp only [hVr1] at hChk
            cases hVr2 : checkVRegWriteUpdate cc st vt2 lm2 0 with
            | none => simp [hVr2] at hChk
            | some lm3 =>
              simp only [hVr2, Option.some.injEq] at hChk
              subst hChk
              rw [hInter]
              simp only [wpOps]
              refine wpAtEffAt_wpOp_load_elim lm envCtx cfg fs.ab (simdMemW sz) res.eaVar ea
                (pAddr ++ env) _ hEa ?_
              refine sepConj_sepExists_elim fun dq1 => ?_
              refine sepConj_sepExists_elim fun bs1 => ?_
              refine sepConj_pure_sepConj_elim fun hLen1 => ?_
              obtain ⟨vS1, hDec1, hExt1⟩ := decodeLE_scalar_eq sz w bs1 hSw
              have hRel1 := hBC.fromRel cfg sz w rid vS1 hSw hRid
              rw [hDec1]
              let v1 := AtomSep.decodeSimdSizedPure sz bs1 0
              have hV1Eq : vS1.zeroExtend 128 = v1 := hExt1
              let envOf : List (BitVec 8) → List Val := fun bs2 =>
                let s2 := Val.decodeLE (simdMemW sz) bs2
                .v128 (AtomSep.decodeSimdSizedPure sz bs2 0) :: s2 ::
                  .int .w64 ea2 :: .int .w64 step :: .v128 v1 :: .int w vS1 :: (pAddr ++ env)
              have hWandReduce :
                  (AtomSep.ptsTo ea dq1 bs1 -∗
                    wpOp arm64V4Arch lm envCtx cfg fs.ab onExit (.isaRaw rid [0])
                      (.int w vS1 :: (pAddr ++ env))
                      (fun e1 => wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                        [Op.pure (.const .w64 step) [],
                         Op.pure (.bin .add .w64) [res.eaVar + 3, 0],
                         Op.load (simdMemW sz) 0,
                         Op.isaRaw rid [0]] e1 k)) ⊢
                  (AtomSep.ptsTo ea dq1 bs1 -∗
                    arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 (simdMemW sz).bytes) (simdMemW sz)) ∗
                    ((∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
                        ⌜bs2.length = (simdMemW sz).bytes⌝ ∗
                        AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW sz).bytes) dq2 bs2 ∗
                        (AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW sz).bytes) dq2 bs2 -∗
                          k (envOf bs2)))
                     ∨ₛ
                     (AtomSep.ptsToUninit (ea + BitVec.ofNat 64 (simdMemW sz).bytes) (simdMemW sz).bytes ∗
                        ∀ₛ bs2 : List (BitVec 8),
                          ⌜bs2.length = (simdMemW sz).bytes⌝ -∗
                            AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW sz).bytes) .full bs2 -∗
                              k (envOf bs2)))) := by
                refine wand_mono_r ?_
                refine AtomSep.Entails.trans
                  (wpOp_isaRaw_ditSafe_elim lm envCtx cfg fs.ab onExit rid eff .v128
                    0 (.int w vS1 :: (pAddr ++ env)) (.v128 v1) _ hTab
                    (by simpa [envGetList, hV1Eq] using hRel1)) ?_
                rw [eval_step_add_ops lm envCtx cfg fs.ab onExit ea step (res.eaVar + 2)
                  (.v128 v1 :: .int w vS1 :: (pAddr ++ env)) _ k
                  (by rw [envGet_cons_succ, envGet_cons_succ]; exact hEa)]
                simp only [wpOps]
                rw [wpOp_load_arm64 lm envCtx cfg fs.ab onExit (simdMemW sz) 0 ea2 _ _
                  (envGet_cons_zero _ _)]
                have hEa2S : ea2 = ea + BitVec.ofNat 64 (simdMemW sz).bytes := by
                  simp [ea2, step, simdMemW_bytes]
                rw [hEa2S]
                refine AtomSep.sepConj_mono (AtomSep.Entails.refl _) ?_
                refine wpLoadBody_mono fun bs2 _hLen2 => ?_
                obtain ⟨vS2, hDec2, hExt2⟩ := decodeLE_scalar_eq sz w bs2 hSw
                have hRel2 := hBC.fromRel cfg sz w rid vS2 hSw hRid
                have hRaw2 := wpOp_isaRaw_ditSafe_elim lm envCtx cfg fs.ab onExit rid eff .v128
                  0 (Val.decodeLE (simdMemW sz) bs2 :: .int .w64 ea2 :: .int .w64 step ::
                    .v128 v1 :: .int w vS1 :: (pAddr ++ env))
                  (.v128 (AtomSep.decodeSimdSizedPure sz bs2 0)) k hTab
                  (by simpa [envGetList, hDec2, hExt2] using hRel2)
                rw [← hEa2S]
                exact hRaw2
              refine AtomSep.Entails.trans
                (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hWandReduce)) ?_
              exact hPairFinish 6 4 lm1 lm2 lm3 spOff1 dq1 bs1 envOf
                hLen1 hWbChk hVr1 hVr2 (fun bs2 _ =>
                  ⟨[.v128 (AtomSep.decodeSimdSizedPure sz bs2 0),
                    Val.decodeLE (simdMemW sz) bs2,
                    .int .w64 ea2, .int .w64 step, .v128 v1, .int w vS1], rfl, rfl, rfl, rfl⟩)
      · by_cases hBatch : arm64OpsEq res.restOps
            [Op.load (simdMemW sz) res.eaVar,
             Op.pure (.const .w64 (BitVec.ofNat 64 sz.bytes)) [],
             Op.pure (.bin .add .w64) [res.eaVar + 2, 0],
             Op.load (simdMemW sz) 0,
             Op.isaRaw rid [3],
             Op.isaRaw rid [1]] = true
        · simp only [hInter, hBatch, Bool.false_eq_true, ↓reduceIte] at hChk
          rw [arm64OpsEq_iff] at hBatch
          cases hWbChk : checkAddrWbUpdate cc st addr (st.locMap.shift (res.pushed + 6))
              (res.wbVar?.map (· + 6)) with
          | none => simp [hWbChk] at hChk
          | some wbRes =>
            rcases wbRes with ⟨lm1, spOff1⟩
            simp only [hWbChk] at hChk
            cases hVr1 : checkVRegWriteUpdate cc st vt1 lm1 1 with
            | none => simp [hVr1] at hChk
            | some lm2 =>
              simp only [hVr1] at hChk
              cases hVr2 : checkVRegWriteUpdate cc st vt2 lm2 0 with
              | none => simp [hVr2] at hChk
              | some lm3 =>
                simp only [hVr2, Option.some.injEq] at hChk
                subst hChk
                rw [hBatch]
                simp only [wpOps]
                refine wpAtEffAt_wpOp_load_elim lm envCtx cfg fs.ab (simdMemW sz) res.eaVar ea
                  (pAddr ++ env) _ hEa ?_
                refine sepConj_sepExists_elim fun dq1 => ?_
                refine sepConj_sepExists_elim fun bs1 => ?_
                refine sepConj_pure_sepConj_elim fun hLen1 => ?_
                obtain ⟨vS1, hDec1, hExt1⟩ := decodeLE_scalar_eq sz w bs1 hSw
                have hRel1 := hBC.fromRel cfg sz w rid vS1 hSw hRid
                rw [hDec1]
                let v1 := AtomSep.decodeSimdSizedPure sz bs1 0
                have hV1Eq : vS1.zeroExtend 128 = v1 := hExt1
                let envOf : List (BitVec 8) → List Val := fun bs2 =>
                  let s2 := Val.decodeLE (simdMemW sz) bs2
                  .v128 (AtomSep.decodeSimdSizedPure sz bs2 0) :: .v128 v1 :: s2 ::
                    .int .w64 ea2 :: .int .w64 step :: .int w vS1 :: (pAddr ++ env)
                have hWandReduce :
                    (AtomSep.ptsTo ea dq1 bs1 -∗
                      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                        [Op.pure (.const .w64 step) [],
                         Op.pure (.bin .add .w64) [res.eaVar + 2, 0],
                         Op.load (simdMemW sz) 0,
                         Op.isaRaw rid [3],
                         Op.isaRaw rid [1]]
                        (.int w vS1 :: (pAddr ++ env)) k) ⊢
                    (AtomSep.ptsTo ea dq1 bs1 -∗
                      arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 (simdMemW sz).bytes) (simdMemW sz)) ∗
                      ((∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
                          ⌜bs2.length = (simdMemW sz).bytes⌝ ∗
                          AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW sz).bytes) dq2 bs2 ∗
                          (AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW sz).bytes) dq2 bs2 -∗
                            k (envOf bs2)))
                       ∨ₛ
                       (AtomSep.ptsToUninit (ea + BitVec.ofNat 64 (simdMemW sz).bytes) (simdMemW sz).bytes ∗
                          ∀ₛ bs2 : List (BitVec 8),
                            ⌜bs2.length = (simdMemW sz).bytes⌝ -∗
                              AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW sz).bytes) .full bs2 -∗
                                k (envOf bs2)))) := by
                  refine wand_mono_r ?_
                  rw [eval_step_add_ops lm envCtx cfg fs.ab onExit ea step (res.eaVar + 1)
                    (.int w vS1 :: (pAddr ++ env)) _ k (by rw [envGet_cons_succ]; exact hEa)]
                  simp only [wpOps]
                  rw [wpOp_load_arm64 lm envCtx cfg fs.ab onExit (simdMemW sz) 0 ea2 _ _
                    (envGet_cons_zero _ _)]
                  have hEa2S : ea2 = ea + BitVec.ofNat 64 (simdMemW sz).bytes := by
                    simp [ea2, step, simdMemW_bytes]
                  rw [hEa2S]
                  refine AtomSep.sepConj_mono (AtomSep.Entails.refl _) ?_
                  refine wpLoadBody_mono fun bs2 _hLen2 => ?_
                  obtain ⟨vS2, hDec2, hExt2⟩ := decodeLE_scalar_eq sz w bs2 hSw
                  have hRel2 := hBC.fromRel cfg sz w rid vS2 hSw hRid
                  rw [← hEa2S]
                  refine AtomSep.Entails.trans
                    (wpOp_isaRaw_ditSafe_elim lm envCtx cfg fs.ab onExit rid eff .v128
                      3 (Val.decodeLE (simdMemW sz) bs2 :: .int .w64 ea2 :: .int .w64 step ::
                        .int w vS1 :: (pAddr ++ env)) (.v128 v1) _ hTab
                      (by simpa [envGetList, hV1Eq] using hRel1)) ?_
                  exact wpOp_isaRaw_ditSafe_elim lm envCtx cfg fs.ab onExit rid eff .v128
                    1 (.v128 v1 :: Val.decodeLE (simdMemW sz) bs2 :: .int .w64 ea2 ::
                      .int .w64 step :: .int w vS1 :: (pAddr ++ env))
                    (.v128 (AtomSep.decodeSimdSizedPure sz bs2 0)) k hTab
                    (by simpa [envGetList, hDec2, hExt2] using hRel2)
                change (_ ∗ (AtomSep.ptsTo ea dq1 bs1 ∗
                  (AtomSep.ptsTo ea dq1 bs1 -∗
                    wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                      [Op.pure (.const .w64 step) [],
                       Op.pure (.bin .add .w64) [res.eaVar + 2, 0],
                       Op.load (simdMemW sz) 0,
                       Op.isaRaw rid [3],
                       Op.isaRaw rid [1]]
                      (.int w vS1 :: (pAddr ++ env)) k))) ⊢ _
                refine AtomSep.Entails.trans
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hWandReduce)) ?_
                exact hPairFinish 6 1 lm1 lm2 lm3 spOff1 dq1 bs1 envOf
                  hLen1 hWbChk hVr1 hVr2 (fun bs2 _ =>
                    ⟨[.v128 (AtomSep.decodeSimdSizedPure sz bs2 0), .v128 v1,
                      Val.decodeLE (simdMemW sz) bs2, .int .w64 ea2, .int .w64 step, .int w vS1],
                      rfl, rfl, rfl, rfl⟩)
        · simp [hInter, hBatch] at hChk

private theorem checkStpSimdInsn_sound_core {useTpidr : Bool} (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (sz : SimdMemSize) (vt1 vt2 : VReg)
    (addr : AddrMode) (st st' : Arm64StepState) (ops : List Op)
    (hBitcast : v128ToRawId? sz ≠ none → Arm64SimdBitcastOk)
    (hPair : Arm64PairMemHookOpt useTpidr lm)
    (hChk : checkStpSimdInsn cc sz vt1 vt2 addr st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.stpSimd sz vt1 vt2 addr) st st' ops := by
  intro envCtx cfg fs onExit env tr s k
  let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
  simp only [checkStpSimdInsn] at hChk
  cases hAddr : checkAddrOps st addr (simdMemW sz) ops with
  | none => simp [hAddr] at hChk
  | some res =>
    simp only [hAddr] at hChk
    cases hLk1 : @LocMap.lookup Arm64Loc arm64LocDecEq (st.locMap.shift res.pushed)
        (Arm64Loc.ofVReg vt1) with
    | none => simp [hLk1] at hChk
    | some v1Var =>
      cases hLk2 : @LocMap.lookup Arm64Loc arm64LocDecEq (st.locMap.shift res.pushed)
          (Arm64Loc.ofVReg vt2) with
      | none => simp [hLk1, hLk2] at hChk
      | some v2Var =>
        simp only [hLk1, hLk2] at hChk
        refine arm64InsnSim_prep useTpidr lm ctx envCtx cfg cc fs onExit pc (.stpSimd sz vt1 vt2 addr) addr
          (simdMemW sz) st ops res env tr s k _ hAddr
          fun hMatch hSpEq hTlsEq pAddr hpLen hSpAl hEa hWbAddr => ?_
        have hSpAlPure : AtomSep.checkMemSPAligned (.stpSimd sz vt1 vt2 addr)
            (AtomSep.MachineRegs.ofState s) = true := hSpAl
        have hV1Val : envGet (pAddr ++ env) v1Var = .v128 (s.readVReg128 vt1) :=
          vreg_lookup_val hMatch hpLen hLk1
        have hV2Val : envGet (pAddr ++ env) v2Var = .v128 (s.readVReg128 vt2) :=
          vreg_lookup_val hMatch hpLen hLk2
        let ea := (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1
        let step := BitVec.ofNat 64 sz.bytes
        let ea2 := ea + step
        let rbWb := AtomSep.applyAddrWritebackPure (AtomSep.MachineRegs.ofState s)
          (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2
        let newBs1 := AtomSep.encodeSimdSizedPure sz (s.readVReg128 vt1)
        let newBs2 := AtomSep.encodeSimdSizedPure sz (s.readVReg128 vt2)
        have hLen1 : newBs1.length = (simdMemW sz).bytes := by
          rw [simdMemW_bytes]; exact encodeSimdSizedPure_length sz _
        have hLen2 : newBs2.length = (simdMemW sz).bytes := by
          rw [simdMemW_bytes]; exact encodeSimdSizedPure_length sz _
        have hLen1Sz : newBs1.length = sz.bytes := encodeSimdSizedPure_length sz _
        have hLen2Sz : newBs2.length = sz.bytes := encodeSimdSizedPure_length sz _
        -- Shared pair-write step finisher using existing arm64_step_mem_write_wp + ptsTo_append
        have hPairStoreFinish :
            ∀ (kPush : Nat) (lm1 : LocMap Arm64Loc) (spOff1 : Int) (pfx : List Val),
            pfx.length = kPush →
            checkAddrWbUpdate cc st addr (st.locMap.shift (res.pushed + kPush))
              (res.wbVar?.map (· + kPush)) = some (lm1, spOff1) →
            ((((arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64ModeCtx lm ∗
                arm64DecodedAt pc (.stpSimd sz vt1 vt2 addr) ∗
                arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s) ∗
                arm64V4Arch.emitLeak lm (.memWrite ea (simdMemW sz))) ∗
              |==> (wpWritable arm64V4Arch.logic ea (simdMemW sz).bytes ∗
                (AtomSep.ptsTo ea .full newBs1 -∗
                  arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 (simdMemW sz).bytes) (simdMemW sz)) ∗
                  |==> (wpWritable arm64V4Arch.logic (ea + BitVec.ofNat 64 (simdMemW sz).bytes) (simdMemW sz).bytes ∗
                    (AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW sz).bytes) .full newBs2 -∗
                      k (pfx ++ (pAddr ++ env))))))) ⊢
            (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
              (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := spOff1 }
                  lm1 st.savedMap st.retState env' tr' s' ∗ k env') := by
          intro kPush lm1 spOff1 pfx hPfxLen hWbChk
          refine AtomSep.Entails.trans (AtomSep.bupd_frame_l _ _) (wpAtEffAt_bupd_elim ?_)
          refine AtomSep.Entails.trans ?_
            (hPair.store_wand_extract ea (simdMemW sz) newBs1 newBs2
              (k (pfx ++ (pAddr ++ env))) hLen1 hLen2)
          refine AtomSep.Entails.trans
            (by sep_perm :
              ((((arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64ModeCtx lm ∗
                  arm64DecodedAt pc (.stpSimd sz vt1 vt2 addr) ∗
                  arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s) ∗
                  arm64V4Arch.emitLeak lm (.memWrite ea (simdMemW sz))) ∗
                (wpWritable arm64V4Arch.logic ea (simdMemW sz).bytes ∗
                  (AtomSep.ptsTo ea .full newBs1 -∗
                    arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 (simdMemW sz).bytes) (simdMemW sz)) ∗
                    |==> (wpWritable arm64V4Arch.logic (ea + BitVec.ofNat 64 (simdMemW sz).bytes) (simdMemW sz).bytes ∗
                      (AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW sz).bytes) .full newBs2 -∗
                        k (pfx ++ (pAddr ++ env))))))) ⊢
              (wpWritable arm64V4Arch.logic ea (simdMemW sz).bytes ∗
                (AtomSep.ptsTo ea .full newBs1 -∗
                  arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 (simdMemW sz).bytes) (simdMemW sz)) ∗
                  |==> (wpWritable arm64V4Arch.logic (ea + BitVec.ofNat 64 (simdMemW sz).bytes) (simdMemW sz).bytes ∗
                    (AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW sz).bytes) .full newBs2 -∗
                      k (pfx ++ (pAddr ++ env))))) ∗
                (((arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64ModeCtx lm ∗
                  arm64DecodedAt pc (.stpSimd sz vt1 vt2 addr) ∗
                  arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s) ∗
                  arm64V4Arch.emitLeak lm (.memWrite ea (simdMemW sz)))))
            (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepImp_intro ?_)))
          have hSumLe : (simdMemW sz).bytes + (simdMemW sz).bytes ≤ 2 ^ 64 := by
            cases sz <;> decide
          have hComb := wpWritable_pair_to_combined ea (simdMemW sz).bytes (simdMemW sz).bytes hSumLe
          have hCred := emitLeak_memWrite_pair_to_credits lm ea
            (ea + BitVec.ofNat 64 (simdMemW sz).bytes) (simdMemW sz)
          refine AtomSep.Entails.trans (by sep_perm :
            ((((arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64ModeCtx lm ∗
                arm64DecodedAt pc (.stpSimd sz vt1 vt2 addr) ∗
                arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s) ∗
                arm64V4Arch.emitLeak lm (.memWrite ea (simdMemW sz))) ∗
              (arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 (simdMemW sz).bytes) (simdMemW sz)) ∗
                wpWritable arm64V4Arch.logic ea (simdMemW sz).bytes ∗
                wpWritable arm64V4Arch.logic (ea + BitVec.ofNat 64 (simdMemW sz).bytes) (simdMemW sz).bytes ∗
                ((AtomSep.ptsTo ea .full newBs1 ∗
                  AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW sz).bytes) .full newBs2) -∗
                  |==> k (pfx ++ (pAddr ++ env))))) ⊢
            ((arm64V4Arch.emitLeak lm (.memWrite ea (simdMemW sz)) ∗
                arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 (simdMemW sz).bytes) (simdMemW sz))) ∗
              ((wpWritable arm64V4Arch.logic ea (simdMemW sz).bytes ∗
                  wpWritable arm64V4Arch.logic (ea + BitVec.ofNat 64 (simdMemW sz).bytes) (simdMemW sz).bytes) ∗
                (((arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64ModeCtx lm ∗
                  arm64DecodedAt pc (.stpSimd sz vt1 vt2 addr) ∗
                  arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s) ∗
                ((AtomSep.ptsTo ea .full newBs1 ∗
                  AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW sz).bytes) .full newBs2) -∗
                  |==> k (pfx ++ (pAddr ++ env))))))) ?_
          refine AtomSep.Entails.trans
            (AtomSep.sepConj_mono hCred (AtomSep.sepConj_mono hComb (AtomSep.Entails.refl _))) ?_
          refine AtomSep.Entails.trans
            (AtomSep.sepConj_mono (AtomSep.Entails.refl _) (AtomSep.bupd_frame_r _ _)) ?_
          refine AtomSep.Entails.trans (AtomSep.bupd_frame_l _ _) ?_
          refine wpAtEffAt_bupd_elim ?_
          let effs : List (AsmCore.Effect RegWidth) := [.memWrite ea sz.bytes, .memWrite ea2 sz.bytes]
          have hStep := arm64_step_mem_write_wp_opt useTpidr lm (onExit := onExit) (pc := pc)
            (nextPc := pc + 4#64) (ea := ea) (insn := .stpSimd sz vt1 vt2 addr) (s := s)
            (rb' := rbWb) (newBs := newBs1 ++ newBs2) (tr := tr) (effs := effs)
            hSpAlPure
            (by simp [AtomSep.evalMemWrite?, ea, rbWb, newBs1, newBs2])
            (by simp [AtomSep.Effects.evalMemWriteEff?, effs, ea, ea2, step])
            rfl
          have hLenApp : (newBs1 ++ newBs2).length = (simdMemW sz).bytes + (simdMemW sz).bytes := by
            simp [hLen1, hLen2]
          refine AtomSep.Entails.trans (by sep_perm :
            (modeCredits lm ((simdMemW sz).bytes + (simdMemW sz).bytes) ∗
              (wpWritable arm64V4Arch.logic ea ((simdMemW sz).bytes + (simdMemW sz).bytes) ∗
                (((arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64ModeCtx lm ∗
                  arm64DecodedAt pc (.stpSimd sz vt1 vt2 addr) ∗
                  arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s) ∗
                ((AtomSep.ptsTo ea .full newBs1 ∗
                  AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW sz).bytes) .full newBs2) -∗
                  |==> k (pfx ++ (pAddr ++ env)))))) ⊢
            ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
                arm64DecodedAt pc (.stpSimd sz vt1 vt2 addr) ∗
                modeCredits lm ((simdMemW sz).bytes + (simdMemW sz).bytes) ∗
                arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                wpWritable arm64V4Arch.logic ea ((simdMemW sz).bytes + (simdMemW sz).bytes)) ∗
              (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                ((AtomSep.ptsTo ea .full newBs1 ∗
                  AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW sz).bytes) .full newBs2) -∗
                  |==> k (pfx ++ (pAddr ++ env)))))) ?_
          have hStep' : (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
              arm64DecodedAt pc (.stpSimd sz vt1 vt2 addr) ∗
              modeCredits lm ((simdMemW sz).bytes + (simdMemW sz).bytes) ∗
              arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
              wpWritable arm64V4Arch.logic ea ((simdMemW sz).bytes + (simdMemW sz).bytes)) ⊢
            (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
              (arm64StateOwnOpt useTpidr (arm64ApplyRegs rbWb s) ∗
                (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ AsmCore.Effect.pc pc :: effs) ∗
                AtomSep.ptsTo ea .full (newBs1 ++ newBs2)) := by
            cases lm <;> simpa [modeCredits, hLenApp] using hStep
          refine AtomSep.Entails.trans (AtomSep.sepConj_mono hStep' (AtomSep.Entails.refl _)) ?_
          refine wpAtEffAt_frame_mono_bupd ?_
          have hSplit : AtomSep.ptsTo ea .full (newBs1 ++ newBs2) =
              (AtomSep.ptsTo ea .full newBs1 ∗
                AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW sz).bytes) .full newBs2) := by
            rw [AtomSep.ptsTo_append (by rw [hLen1, hLen2]; exact hSumLe), hLen1]
          rw [hSplit]
          let env' := pfx ++ (pAddr ++ env)
          let s' := arm64ApplyRegs rbWb s
          have hMatchShift : LocMap.EnvMatches Arm64Loc.readLoc
              (st.locMap.shift (res.pushed + kPush)) env' s := by
            have hLenTot : (pfx ++ pAddr).length = res.pushed + kPush := by
              simp [hPfxLen, hpLen]; omega
            have hEqE : env' = (pfx ++ pAddr) ++ env := by simp [env', List.append_assoc]
            rw [hEqE, ← hLenTot]
            exact LocMap.envMatches_shift hMatch
          have hWbEnv' : ∀ wbV, res.wbVar?.map (· + kPush) = some wbV →
              ∃ base newBase,
                (evalAddrMode s addr).2 = some (base, newBase) ∧
                envGet env' wbV = .int .w64 newBase := by
            intro wbV hMap
            cases hW : res.wbVar? with
            | none => simp [hW] at hMap
            | some wb0 =>
              simp only [hW, Option.map_some, Option.some.injEq] at hMap
              subst hMap
              obtain ⟨base, newBase, hE, hG⟩ := hWbAddr wb0 hW
              rw [evalAddrModePure_snd_eq] at hE
              refine ⟨base, newBase, hE, ?_⟩
              rw [← hPfxLen, envGet_append_add]
              exact hG
          obtain ⟨hM1, hSp1, hTls1, hPm1, hRet1⟩ :=
            checkAddrWbUpdate_post (useTpidr := useTpidr) (fs := fs0) rfl hSpEq hWbChk hMatchShift hWbEnv'
          refine AtomSep.Entails.trans (by sep_perm :
            ((arm64StateOwnOpt useTpidr s' ∗
                (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ AsmCore.Effect.pc pc :: effs) ∗
                AtomSep.ptsTo ea .full newBs1 ∗
                AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW sz).bytes) .full newBs2) ∗
              (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
               retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
               ((AtomSep.ptsTo ea .full newBs1 ∗
                 AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW sz).bytes) .full newBs2) -∗
                 |==> k env'))) ⊢
            ((arm64StateOwnOpt useTpidr s' ∗
              (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ AsmCore.Effect.pc pc :: effs) ∗
              PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
              retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s) ∗
              ((AtomSep.ptsTo ea .full newBs1 ∗
                AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW sz).bytes) .full newBs2) ∗
               ((AtomSep.ptsTo ea .full newBs1 ∗
                 AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW sz).bytes) .full newBs2) -∗
                 |==> k env')))) ?_
          refine AtomSep.Entails.trans
            (AtomSep.sepConj_mono (AtomSep.Entails.refl _) (AtomSep.sepImp_mp_symm _ _)) ?_
          refine AtomSep.Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
          refine AtomSep.Entails.trans (by sep_perm) ?_
          rw [← hPm1, ← hRet1]
          exact l1Post_pack useTpidr lm cfg cc fs { st with locMap := lm1, spOffset := spOff1 } k
            s' env' (tr ++ AsmCore.Effect.pc pc :: effs)
            hM1 hSp1 (hTls1.trans hTlsEq)
        -- Split on Q128 vs scalar bitcast (interleaved or batched)
        cases hRid : v128ToRawId? sz with
        | none =>
          have hQ128 : sz = .Q128 := by cases sz <;> simp [v128ToRawId?] at hRid; rfl
          subst hQ128
          simp only [hRid] at hChk
          split at hChk
          · rename_i hOpsEq
            rw [arm64OpsEq_iff] at hOpsEq
            cases hWbChk : checkAddrWbUpdate cc st addr (st.locMap.shift (res.pushed + 2))
                (res.wbVar?.map (· + 2)) with
            | none => simp [hWbChk] at hChk
            | some wbRes =>
              rcases wbRes with ⟨lm1, spOff1⟩
              simp only [hWbChk, Option.some.injEq] at hChk
              subst hChk
              rw [hOpsEq]
              simp only [wpOps]
              rw [wpOp_store_arm64 lm envCtx cfg fs.ab onExit (simdMemW .Q128) res.eaVar v1Var ea
                (.v128 (s.readVReg128 vt1)) (pAddr ++ env) _ hEa hV1Val]
              have hEnc1 : Val.encodeLE (simdMemW .Q128) (.v128 (s.readVReg128 vt1)) = newBs1 := rfl
              rw [hEnc1]
              have hInner :
                  wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                    [Op.pure (.const .w64 step) [],
                     Op.pure (.bin .add .w64) [res.eaVar + 1, 0],
                     Op.store (simdMemW .Q128) 0 (v2Var + 2)]
                    (pAddr ++ env) k =
                  (arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 (simdMemW .Q128).bytes)
                      (simdMemW .Q128)) ∗
                    |==> (wpWritable arm64V4Arch.logic (ea + BitVec.ofNat 64 (simdMemW .Q128).bytes)
                        (simdMemW .Q128).bytes ∗
                      (AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW .Q128).bytes) .full newBs2 -∗
                        k ([.int .w64 ea2, .int .w64 step] ++ (pAddr ++ env))))) := by
                rw [eval_step_add_ops lm envCtx cfg fs.ab onExit ea step res.eaVar
                  (pAddr ++ env) _ k hEa]
                simp only [wpOps]
                rw [wpOp_store_arm64 lm envCtx cfg fs.ab onExit (simdMemW .Q128) 0 (v2Var + 2) ea2
                  (.v128 (s.readVReg128 vt2)) _ k (envGet_cons_zero _ _)
                  (by rw [envGet_cons_succ, envGet_cons_succ]; exact hV2Val)]
                rfl
              change (_ ∗ (arm64V4Arch.emitLeak lm (.memWrite ea (simdMemW .Q128)) ∗
                |==> (wpWritable arm64V4Arch.logic ea (simdMemW .Q128).bytes ∗
                  (AtomSep.ptsTo ea .full newBs1 -∗
                    wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                      [Op.pure (.const .w64 step) [],
                       Op.pure (.bin .add .w64) [res.eaVar + 1, 0],
                       Op.store (simdMemW .Q128) 0 (v2Var + 2)]
                      (pAddr ++ env) k)))) ⊢ _
              rw [hInner]
              refine AtomSep.Entails.trans (sepConj_assoc_mid _ _ _) ?_
              exact hPairStoreFinish 2 lm1 spOff1 [.int .w64 ea2, .int .w64 step] rfl hWbChk
          · simp at hChk
        | some rid =>
          have hBC := hBitcast (by simp [hRid])
          have hScalar : ∃ w, simdScalarW? sz = some w := by
            cases sz <;> simp [v128ToRawId?] at hRid <;> exact ⟨_, rfl⟩
          rcases hScalar with ⟨w, hSw⟩
          obtain ⟨eff, hTab⟩ := hBC.toTable sz w rid hSw hRid
          have hRel1 := hBC.toRel cfg sz w rid (s.readVReg128 vt1) hSw hRid
          have hRel2 := hBC.toRel cfg sz w rid (s.readVReg128 vt2) hSw hRid
          let sVal1 : Val := .int w ((s.readVReg128 vt1).truncate w.bits)
          let sVal2 : Val := .int w ((s.readVReg128 vt2).truncate w.bits)
          have hEnc1 : Val.encodeLE (simdMemW sz) sVal1 = newBs1 :=
            encodeLE_scalar_eq sz w (s.readVReg128 vt1) hSw
          have hEnc2 : Val.encodeLE (simdMemW sz) sVal2 = newBs2 :=
            encodeLE_scalar_eq sz w (s.readVReg128 vt2) hSw
          have hEa2S : ea2 = ea + BitVec.ofNat 64 (simdMemW sz).bytes := by
            simp [ea2, step, simdMemW_bytes]
          simp only [hRid] at hChk
          split at hChk
          · rename_i hOr
            cases hWbChk : checkAddrWbUpdate cc st addr (st.locMap.shift (res.pushed + 4))
                (res.wbVar?.map (· + 4)) with
            | none => simp [hWbChk] at hChk
            | some wbRes =>
              rcases wbRes with ⟨lm1, spOff1⟩
              simp only [hWbChk, Option.some.injEq] at hChk
              subst hChk
              simp only [Bool.or_eq_true, arm64OpsEq_iff] at hOr
              rcases hOr with hInter | hBatch
              · rw [hInter]
                simp only [wpOps]
                refine AtomSep.Entails.trans
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (wpOp_isaRaw_ditSafe_elim lm envCtx cfg fs.ab onExit rid eff (.int w)
                      v1Var (pAddr ++ env) sVal1 _ hTab (by simp only [hV1Val]; exact hRel1))) ?_
                rw [wpOp_store_arm64 lm envCtx cfg fs.ab onExit (simdMemW sz) (res.eaVar + 1) 0 ea
                  sVal1 (sVal1 :: (pAddr ++ env)) _
                  (by rw [envGet_cons_succ]; exact hEa) (envGet_cons_zero _ _)]
                rw [hEnc1]
                refine AtomSep.Entails.trans (sepConj_assoc_mid _ _ _) ?_
                let pfx := [sVal2, .int .w64 ea2, .int .w64 step, sVal1]
                have hWandReduce :
                    (AtomSep.ptsTo ea .full newBs1 -∗
                      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                        [Op.pure (.const .w64 step) [],
                         Op.pure (.bin .add .w64) [res.eaVar + 2, 0],
                         Op.isaRaw rid [v2Var + 3],
                         Op.store (simdMemW sz) 1 0]
                        (sVal1 :: (pAddr ++ env)) k) ⊢
                    (AtomSep.ptsTo ea .full newBs1 -∗
                      arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 (simdMemW sz).bytes) (simdMemW sz)) ∗
                      |==> (wpWritable arm64V4Arch.logic (ea + BitVec.ofNat 64 (simdMemW sz).bytes) (simdMemW sz).bytes ∗
                        (AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW sz).bytes) .full newBs2 -∗
                          k (pfx ++ (pAddr ++ env))))) := by
                  refine wand_mono_r ?_
                  rw [eval_step_add_ops lm envCtx cfg fs.ab onExit ea step (res.eaVar + 1)
                    (sVal1 :: (pAddr ++ env)) _ k (by rw [envGet_cons_succ]; exact hEa)]
                  simp only [wpOps]
                  refine AtomSep.Entails.trans
                    (wpOp_isaRaw_ditSafe_elim lm envCtx cfg fs.ab onExit rid eff (.int w)
                      (v2Var + 3) (.int .w64 ea2 :: .int .w64 step :: sVal1 :: (pAddr ++ env))
                      sVal2 _ hTab
                      (by
                        have hG : envGet (.int .w64 ea2 :: .int .w64 step :: sVal1 :: (pAddr ++ env))
                            (v2Var + 3) = .v128 (s.readVReg128 vt2) := by
                          rw [envGet_cons_succ, envGet_cons_succ, envGet_cons_succ]; exact hV2Val
                        rw [hG]; exact hRel2)) ?_
                  change wpOp arm64V4Arch lm envCtx cfg fs.ab onExit (.store (simdMemW sz) 1 0)
                    (pfx ++ (pAddr ++ env)) k ⊢ _
                  rw [wpOp_store_arm64 lm envCtx cfg fs.ab onExit (simdMemW sz) 1 0 ea2 sVal2
                    (pfx ++ (pAddr ++ env)) k rfl rfl]
                  rw [hEnc2, hEa2S]
                  exact AtomSep.Entails.refl _
                change (_ ∗ |==> (wpWritable arm64V4Arch.logic ea (simdMemW sz).bytes ∗
                  (AtomSep.ptsTo ea .full newBs1 -∗
                    wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                      [Op.pure (.const .w64 step) [],
                       Op.pure (.bin .add .w64) [res.eaVar + 2, 0],
                       Op.isaRaw rid [v2Var + 3],
                       Op.store (simdMemW sz) 1 0]
                      (sVal1 :: (pAddr ++ env)) k))) ⊢ _
                refine AtomSep.Entails.trans
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (AtomSep.bupd_mono (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hWandReduce))) ?_
                exact hPairStoreFinish 4 lm1 spOff1 pfx rfl hWbChk
              · rw [hBatch]
                simp only [wpOps]
                refine AtomSep.Entails.trans
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (wpOp_isaRaw_ditSafe_elim lm envCtx cfg fs.ab onExit rid eff (.int w)
                      v1Var (pAddr ++ env) sVal1 _ hTab (by simp only [hV1Val]; exact hRel1))) ?_
                refine AtomSep.Entails.trans
                  (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                    (wpOp_isaRaw_ditSafe_elim lm envCtx cfg fs.ab onExit rid eff (.int w)
                      (v2Var + 1) (sVal1 :: (pAddr ++ env)) sVal2 _ hTab
                      (by
                        have hG : envGet (sVal1 :: (pAddr ++ env)) (v2Var + 1) =
                            .v128 (s.readVReg128 vt2) := by
                          rw [envGet_cons_succ]; exact hV2Val
                        rw [hG]; exact hRel2))) ?_
                rw [wpOp_store_arm64 lm envCtx cfg fs.ab onExit (simdMemW sz) (res.eaVar + 2) 1 ea
                  sVal1 (sVal2 :: sVal1 :: (pAddr ++ env)) _
                  (by rw [envGet_cons_succ, envGet_cons_succ]; exact hEa)
                  (by rw [envGet_cons_succ]; exact envGet_cons_zero _ _)]
                rw [hEnc1]
                refine AtomSep.Entails.trans (sepConj_assoc_mid _ _ _) ?_
                let pfx := [.int .w64 ea2, .int .w64 step, sVal2, sVal1]
                have hInner :
                    wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                      [Op.pure (.const .w64 step) [],
                       Op.pure (.bin .add .w64) [res.eaVar + 3, 0],
                       Op.store (simdMemW sz) 0 2]
                      (sVal2 :: sVal1 :: (pAddr ++ env)) k =
                    (arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 (simdMemW sz).bytes) (simdMemW sz)) ∗
                      |==> (wpWritable arm64V4Arch.logic (ea + BitVec.ofNat 64 (simdMemW sz).bytes) (simdMemW sz).bytes ∗
                        (AtomSep.ptsTo (ea + BitVec.ofNat 64 (simdMemW sz).bytes) .full newBs2 -∗
                          k (pfx ++ (pAddr ++ env))))) := by
                  rw [eval_step_add_ops lm envCtx cfg fs.ab onExit ea step (res.eaVar + 2)
                    (sVal2 :: sVal1 :: (pAddr ++ env)) _ k
                    (by rw [envGet_cons_succ, envGet_cons_succ]; exact hEa)]
                  simp only [wpOps]
                  change wpOp arm64V4Arch lm envCtx cfg fs.ab onExit (.store (simdMemW sz) 0 2)
                    (pfx ++ (pAddr ++ env)) k = _
                  rw [wpOp_store_arm64 lm envCtx cfg fs.ab onExit (simdMemW sz) 0 2 ea2 sVal2
                    (pfx ++ (pAddr ++ env)) k rfl rfl]
                  rw [hEnc2, hEa2S]
                change (_ ∗ |==> (wpWritable arm64V4Arch.logic ea (simdMemW sz).bytes ∗
                  (AtomSep.ptsTo ea .full newBs1 -∗
                    wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                      [Op.pure (.const .w64 step) [],
                       Op.pure (.bin .add .w64) [res.eaVar + 3, 0],
                       Op.store (simdMemW sz) 0 2]
                      (sVal2 :: sVal1 :: (pAddr ++ env)) k))) ⊢ _
                rw [hInner]
                exact hPairStoreFinish 4 lm1 spOff1 pfx rfl hWbChk
          · simp at hChk

-- ============================================================================
-- Section 3: Public Soundness Theorems
-- ============================================================================

public section

/-- `L0 → L1` soundness for 128-bit `LDR Qt, addr` (`checkLdrSimdInsn` at `.Q128`): requires
    zero bitcast or pair-memory hypotheses in both `.erased` and `.traced` leak modes. -/
theorem checkLdrSimdQ128_sound (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (vt : VReg) (addr : AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkLdrSimdInsn cc .Q128 vt addr st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) (.ldrSimd .Q128 vt addr) st st' ops :=
  checkLdrSimdInsn_sound_core (useTpidr := true) lm ctx cc pc .Q128 vt addr st st' ops
    (fun h => absurd rfl h) hChk

/-- `L0 → L1` soundness for 128-bit `STR Qt, addr` (`checkStrSimdInsn` at `.Q128`): requires
    zero bitcast or pair-memory hypotheses in both `.erased` and `.traced` leak modes. -/
theorem checkStrSimdQ128_sound (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (vt : VReg) (addr : AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkStrSimdInsn cc .Q128 vt addr st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) (.strSimd .Q128 vt addr) st st' ops :=
  checkStrSimdInsn_sound_core (useTpidr := true) lm ctx cc pc .Q128 vt addr st st' ops
    (fun h => absurd rfl h) hChk

/-- Parameterized `L0 → L1` soundness for `LDR Bt/Ht/St/Dt/Qt, addr` (`checkLdrSimdInsn`)
    over `arm64L0MachineOpt useTpidr`. -/
theorem checkLdrSimdInsn_soundOpt (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (sz : SimdMemSize) (vt : VReg) (addr : AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hBitcast : Arm64SimdBitcastOk)
    (hChk : checkLdrSimdInsn cc sz vt addr st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.ldrSimd sz vt addr) st st' ops :=
  checkLdrSimdInsn_sound_core (useTpidr := useTpidr) lm ctx cc pc sz vt addr st st' ops
    (fun _ => hBitcast) hChk

/-- `L0 → L1` soundness for `LDR Bt/Ht/St/Dt/Qt, addr` (`checkLdrSimdInsn`) across all widths,
    parameterized by `Arm64SimdBitcastOk` for sub-128-bit `.ditSafe` bitcast `RawId`s. -/
theorem checkLdrSimdInsn_sound (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (sz : SimdMemSize) (vt : VReg) (addr : AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hBitcast : Arm64SimdBitcastOk)
    (hChk : checkLdrSimdInsn cc sz vt addr st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) (.ldrSimd sz vt addr) st st' ops :=
  checkLdrSimdInsn_soundOpt true lm ctx cc pc sz vt addr st st' ops hBitcast hChk

/-- Parameterized `L0 → L1` soundness for `STR Bt/Ht/St/Dt/Qt, addr` (`checkStrSimdInsn`)
    over `arm64L0MachineOpt useTpidr`. -/
theorem checkStrSimdInsn_soundOpt (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (sz : SimdMemSize) (vt : VReg) (addr : AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hBitcast : Arm64SimdBitcastOk)
    (hChk : checkStrSimdInsn cc sz vt addr st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.strSimd sz vt addr) st st' ops :=
  checkStrSimdInsn_sound_core (useTpidr := useTpidr) lm ctx cc pc sz vt addr st st' ops
    (fun _ => hBitcast) hChk

/-- `L0 → L1` soundness for `STR Bt/Ht/St/Dt/Qt, addr` (`checkStrSimdInsn`) across all widths,
    parameterized by `Arm64SimdBitcastOk` for sub-128-bit `.ditSafe` bitcast `RawId`s. -/
theorem checkStrSimdInsn_sound (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (sz : SimdMemSize) (vt : VReg) (addr : AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hBitcast : Arm64SimdBitcastOk)
    (hChk : checkStrSimdInsn cc sz vt addr st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) (.strSimd sz vt addr) st st' ops :=
  checkStrSimdInsn_soundOpt true lm ctx cc pc sz vt addr st st' ops hBitcast hChk

/-- `L0 → L1` soundness for 128-bit `LDP Qt1, Qt2, addr` (`checkLdpSimdInsn` at `.Q128`),
    requiring zero bitcast hypotheses and parameterized only by `Arm64PairMemHook lm`. -/
theorem checkLdpSimdQ128_sound_withHook (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (vt1 vt2 : VReg) (addr : AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hPair : Arm64PairMemHook lm)
    (hChk : checkLdpSimdInsn cc .Q128 vt1 vt2 addr st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) (.ldpSimd .Q128 vt1 vt2 addr) st st' ops :=
  checkLdpSimdInsn_sound_core (useTpidr := true) lm ctx cc pc .Q128 vt1 vt2 addr st st' ops
    (fun h => absurd rfl h) hPair hChk

/-- `L0 → L1` soundness for 128-bit `STP Qt1, Qt2, addr` (`checkStpSimdInsn` at `.Q128`),
    requiring zero bitcast hypotheses and parameterized only by `Arm64PairMemHook lm`. -/
theorem checkStpSimdQ128_sound_withHook (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (vt1 vt2 : VReg) (addr : AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hPair : Arm64PairMemHook lm)
    (hChk : checkStpSimdInsn cc .Q128 vt1 vt2 addr st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) (.stpSimd .Q128 vt1 vt2 addr) st st' ops :=
  checkStpSimdInsn_sound_core (useTpidr := true) lm ctx cc pc .Q128 vt1 vt2 addr st st' ops
    (fun h => absurd rfl h) hPair hChk

/-- `L0 → L1` soundness for `LDP St1/Dt1/Qt1, ..., addr` (`checkLdpSimdInsn`) across all
    widths, parameterized by `Arm64SimdBitcastOk` and `Arm64PairMemHook lm`. -/
theorem checkLdpSimdInsn_sound_withHook (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (sz : SimdMemSize) (vt1 vt2 : VReg)
    (addr : AddrMode) (st st' : Arm64StepState) (ops : List Op)
    (hBitcast : Arm64SimdBitcastOk) (hPair : Arm64PairMemHook lm)
    (hChk : checkLdpSimdInsn cc sz vt1 vt2 addr st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) (.ldpSimd sz vt1 vt2 addr) st st' ops :=
  checkLdpSimdInsn_sound_core (useTpidr := true) lm ctx cc pc sz vt1 vt2 addr st st' ops
    (fun _ => hBitcast) hPair hChk

/-- `L0 → L1` soundness for `STP St1/Dt1/Qt1, ..., addr` (`checkStpSimdInsn`) across all
    widths, parameterized by `Arm64SimdBitcastOk` and `Arm64PairMemHook lm`. -/
theorem checkStpSimdInsn_sound_withHook (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (sz : SimdMemSize) (vt1 vt2 : VReg)
    (addr : AddrMode) (st st' : Arm64StepState) (ops : List Op)
    (hBitcast : Arm64SimdBitcastOk) (hPair : Arm64PairMemHook lm)
    (hChk : checkStpSimdInsn cc sz vt1 vt2 addr st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) (.stpSimd sz vt1 vt2 addr) st st' ops :=
  checkStpSimdInsn_sound_core (useTpidr := true) lm ctx cc pc sz vt1 vt2 addr st st' ops
    (fun _ => hBitcast) hPair hChk

private theorem sepEffFrag_emitLeak_memWrite (lm : LeakModel) (a : BitVec 64) (w : MemW) :
    AtomSep.SepEffFrag (arm64V4Arch.emitLeak lm (.memWrite a w)) := by
  cases lm
  · change AtomSep.SepEffFrag AtomSep.emp; infer_instance
  · change AtomSep.SepEffFrag (AtomSep.memCredits w.bytes ∗ AtomSep.ditOwn .discarded true)
    infer_instance

private theorem arm64_wpAtEffAt_of_reachesEffAt_local {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {P Q R Q' : AtomSep.SepProp}
    (hstep : AtomSep.ReachesEff onExit pc P (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (hpost : (Q ∗ R) ⊢ Q') :
    (P ∗ R) ⊢ (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q' := by
  unfold L0Machine.wpAtEffAt
  rw [arm64L0MachineOpt_wpAtEff_eq]
  refine AtomSep.Entails.trans
    (AtomSep.Effects.wpAtEff_of_reachesEff (AtomSep.ReachesEff.frame R hstep))
    (AtomSep.Effects.wpAtEff_mono fun pc' => ?_)
  change ((⌜pc' = nextPc⌝ ∗ Q) ∗ R) ⊢ (⌜pc' = nextPc⌝ ∗ Q')
  refine AtomSep.Entails.trans (by sep_perm) (AtomSep.sepConj_mono_right _ hpost)

/-- Zero-assumption proof of `Arm64PairMemHookOpt useTpidr lm` for both `.erased` and `.traced`
    modes. -/
theorem arm64PairMemHook_proofOpt (useTpidr : Bool) (lm : LeakModel) :
    Arm64PairMemHookOpt useTpidr lm where
  load_wand_extract ea w dq1 bs1 K hlen1 := by
    haveI := sepEffFrag_emitLeak_memRead lm (ea + BitVec.ofNat 64 w.bytes) w
    have hle : w.bytes ≤ 2 ^ 64 := by cases w <;> decide
    have hle1 : bs1.length ≤ 2 ^ 64 := by omega
    have hdisj : ∀ a : BitVec 64, (a - ea).toNat < bs1.length →
        ¬ (a - (ea + BitVec.ofNat 64 w.bytes)).toNat < w.bytes := by
      simpa [hlen1] using disjoint_ea_add_memW ea w
    have hEx := AtomSep.ptsTo_disjoint_wand_extract_exists
      (ea1 := ea) (ea2 := ea + BitVec.ofNat 64 w.bytes) (dq1 := dq1) (bs1 := bs1)
      (len2 := w.bytes) (R2 := arm64V4Arch.emitLeak lm (.memRead (ea + BitVec.ofNat 64 w.bytes) w))
      (Q := fun dq2 bs2 => AtomSep.ptsTo (ea + BitVec.ofNat 64 w.bytes) dq2 bs2 -∗ K bs2)
      hle1 hle hdisj
    refine AtomSep.Entails.trans hEx ?_
    refine AtomSep.Entails.trans (by sep_perm) (AtomSep.sepConj_mono_right _ ?_)
    rw [AtomSep.sepExists_sepConj_right]; apply AtomSep.sepExists_elim; intro dq2
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ dq2)
    rw [AtomSep.sepExists_sepConj_right]; apply AtomSep.sepExists_elim; intro bs2
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bs2)
    refine AtomSep.Entails.trans (by sep_perm :
      (AtomSep.ptsTo ea dq1 bs1 ∗ ⌜bs2.length = w.bytes⌝ ∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 w.bytes) dq2 bs2 ∗
        (AtomSep.ptsTo ea dq1 bs1 -∗
          AtomSep.ptsTo (ea + BitVec.ofNat 64 w.bytes) dq2 bs2 -∗ K bs2)) ⊢
      (⌜bs2.length = w.bytes⌝ ∗ AtomSep.ptsTo ea dq1 bs1 ∗
        AtomSep.ptsTo (ea + BitVec.ofNat 64 w.bytes) dq2 bs2 ∗
        (AtomSep.ptsTo ea dq1 bs1 -∗
          AtomSep.ptsTo (ea + BitVec.ofNat 64 w.bytes) dq2 bs2 -∗ K bs2)))
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_)))
    refine AtomSep.sepImp_intro ?_
    refine AtomSep.Entails.trans
      (by sep_perm :
        ((AtomSep.ptsTo ea dq1 bs1 -∗
            AtomSep.ptsTo (ea + BitVec.ofNat 64 w.bytes) dq2 bs2 -∗ K bs2) ∗
          (AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 w.bytes) dq2 bs2)) ⊢
        (((AtomSep.ptsTo ea dq1 bs1 -∗
            AtomSep.ptsTo (ea + BitVec.ofNat 64 w.bytes) dq2 bs2 -∗ K bs2) ∗
          AtomSep.ptsTo ea dq1 bs1) ∗
          AtomSep.ptsTo (ea + BitVec.ofNat 64 w.bytes) dq2 bs2))
      (AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ (AtomSep.sepImp_mp _ _))
        (AtomSep.sepImp_mp _ _))
  store_wand_extract {onExit pc nextPc Qpost} ea w newBs1 newBs2 K hlen1 _hlen2 := by
    haveI := sepEffFrag_emitLeak_memWrite lm (ea + BitVec.ofNat 64 w.bytes) w
    have hle : w.bytes ≤ 2 ^ 64 := by cases w <;> decide
    have hdisj := disjoint_ea_add_memW ea w
    unfold L0Machine.wpAtEffAt
    rw [arm64L0MachineOpt_wpAtEff_eq]
    have hEx := AtomSep.Effects.wpAtEff_ptsToWritable_disjoint_wand_extract_bupd
      (onExit := onExit) (pc := pc) (ea1 := ea) (ea2 := ea + BitVec.ofNat 64 w.bytes)
      (len1 := w.bytes) (len2 := w.bytes) (newBs1 := newBs1)
      (R2 := arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 w.bytes) w))
      (Q := AtomSep.ptsTo (ea + BitVec.ofNat 64 w.bytes) .full newBs2 -∗ K)
      (post := fun pc' => ⌜pc' = nextPc⌝ ∗ Qpost)
      hlen1 hle hle hdisj
    refine AtomSep.Entails.trans ?_ hEx
    change (AtomSep.ptsToWritable ea w.bytes ∗
        (AtomSep.ptsTo ea .full newBs1 -∗
          arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 w.bytes) w) ∗
          |==> (AtomSep.ptsToWritable (ea + BitVec.ofNat 64 w.bytes) w.bytes ∗
            (AtomSep.ptsTo (ea + BitVec.ofNat 64 w.bytes) .full newBs2 -∗ K))) ∗
        ((arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 w.bytes) w) ∗
          AtomSep.ptsToWritable ea w.bytes ∗
          AtomSep.ptsToWritable (ea + BitVec.ofNat 64 w.bytes) w.bytes ∗
          ((AtomSep.ptsTo ea .full newBs1 ∗
            AtomSep.ptsTo (ea + BitVec.ofNat 64 w.bytes) .full newBs2) -∗ |==> K)) -∗
          AtomSep.Effects.WpAtEff onExit pc fun pc' => ⌜pc' = nextPc⌝ ∗ Qpost)) ⊢ _
    refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_)
    refine AtomSep.sepImp_intro ?_
    refine AtomSep.Entails.trans
      (by sep_perm :
        (((arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 w.bytes) w) ∗
            AtomSep.ptsToWritable ea w.bytes ∗
            AtomSep.ptsToWritable (ea + BitVec.ofNat 64 w.bytes) w.bytes ∗
            ((AtomSep.ptsTo ea .full newBs1 ∗
              AtomSep.ptsTo (ea + BitVec.ofNat 64 w.bytes) .full newBs2) -∗ |==> K)) -∗
            AtomSep.Effects.WpAtEff onExit pc fun pc' => ⌜pc' = nextPc⌝ ∗ Qpost) ∗
          (AtomSep.ptsToWritable ea w.bytes ∗
            arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 w.bytes) w) ∗
            AtomSep.ptsToWritable (ea + BitVec.ofNat 64 w.bytes) w.bytes ∗
            (AtomSep.ptsTo ea .full newBs1 -∗
              |==> (AtomSep.ptsTo (ea + BitVec.ofNat 64 w.bytes) .full newBs2 -∗ K)))) ⊢
        (((arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 w.bytes) w) ∗
            AtomSep.ptsToWritable ea w.bytes ∗
            AtomSep.ptsToWritable (ea + BitVec.ofNat 64 w.bytes) w.bytes ∗
            ((AtomSep.ptsTo ea .full newBs1 ∗
              AtomSep.ptsTo (ea + BitVec.ofNat 64 w.bytes) .full newBs2) -∗ |==> K)) -∗
            AtomSep.Effects.WpAtEff onExit pc fun pc' => ⌜pc' = nextPc⌝ ∗ Qpost) ∗
          (arm64V4Arch.emitLeak lm (.memWrite (ea + BitVec.ofNat 64 w.bytes) w) ∗
            AtomSep.ptsToWritable ea w.bytes ∗
            AtomSep.ptsToWritable (ea + BitVec.ofNat 64 w.bytes) w.bytes ∗
            (AtomSep.ptsTo ea .full newBs1 -∗
              |==> (AtomSep.ptsTo (ea + BitVec.ofNat 64 w.bytes) .full newBs2 -∗ K)))))
      (AtomSep.Entails.trans (AtomSep.sepConj_mono_right _
        (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_))))
        (AtomSep.sepImp_mp _ _))
    refine AtomSep.sepImp_intro ?_
    refine AtomSep.Entails.trans
      (by sep_perm :
        ((AtomSep.ptsTo ea .full newBs1 -∗
            |==> (AtomSep.ptsTo (ea + BitVec.ofNat 64 w.bytes) .full newBs2 -∗ K)) ∗
          (AtomSep.ptsTo ea .full newBs1 ∗
            AtomSep.ptsTo (ea + BitVec.ofNat 64 w.bytes) .full newBs2)) ⊢
        (((AtomSep.ptsTo ea .full newBs1 -∗
            |==> (AtomSep.ptsTo (ea + BitVec.ofNat 64 w.bytes) .full newBs2 -∗ K)) ∗
          AtomSep.ptsTo ea .full newBs1) ∗
          AtomSep.ptsTo (ea + BitVec.ofNat 64 w.bytes) .full newBs2))
      (AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ (AtomSep.sepImp_mp _ _))
        (AtomSep.Entails.trans (AtomSep.bupd_frame_r _ _)
          (AtomSep.bupd_mono (AtomSep.sepImp_mp _ _))))
  step_mem_read_pair_wp {onExit pc nextPc ea insn s rb' dq1 dq2 bs1 bs2 tr effs}
      hSp hAddr hFin hEff hDit hCt := by
    have hLenApp : (bs1 ++ bs2).length = bs1.length + bs2.length := List.length_append
    cases lm with
    | erased =>
      simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt,
        arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased,
        arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
      refine AtomSep.Entails.trans
        (by sep_perm :
          ((AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.syscallTraceIgnored ∗
              AtomSep.memCreditsUnbounded) ∗ AtomSep.emp ∗
            (∃ₛ word, ⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some insn ∧
                (insn = .system false 0#16 → word = AtomSep.svc0InstrWord)⌝ ∗
              AtomSep.codeAt pc (AsmCore.leBytes32 word)) ∗
            AtomSep.emp ∗ (AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗
              arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗ AtomSep.emp ∗
            AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2) ⊢
          ((∃ₛ word, ⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some insn ∧
              (insn = .system false 0#16 → word = AtomSep.svc0InstrWord)⌝ ∗
            AtomSep.codeAt pc (AsmCore.leBytes32 word)) ∗
            AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memCreditsUnbounded ∗
            AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗
            AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2 ∗
            arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗ AtomSep.syscallTraceIgnored)) ?_
      rw [AtomSep.sepExists_sepConj_left]; apply AtomSep.sepExists_elim; intro word
      rw [AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hAl, hDec, _⟩ => ?_
      have hstep := AtomSep.Effects.step_mem_read_pair_mem_spend (onExit := onExit)
        (dq1 := dq1) (dq2 := dq2) hAl hDec hSp hAddr hLenApp hFin hEff
      refine AtomSep.Entails.trans
        (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
          (AtomSep.sepConj_mono_left _ (AtomSep.memCreditsUnbounded_mint (bs1.length + bs2.length)))))) ?_
      refine AtomSep.Entails.trans (by sep_perm)
        (arm64_wpAtEffAt_of_reachesEffAt_local (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗ AtomSep.syscallTraceIgnored) hstep ?_)
      refine AtomSep.Entails.trans
        (by sep_perm :
          (((AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗
              AtomSep.memSpent (bs1.length + bs2.length)) ∗
            (AtomSep.regsOwn rb' ∗ AtomSep.ptsTo ea dq1 bs1 ∗
              AtomSep.ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2)) ∗
            (arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗ AtomSep.syscallTraceIgnored)) ⊢
          (((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗ AtomSep.emp ∗
              AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2) ∗
            (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗
              AtomSep.memSpent (bs1.length + bs2.length) ∗ AtomSep.syscallTraceIgnored)))
        (AtomSep.sepConj_elim_left _ _)
    | traced =>
      simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt, arm64LeakInv,
        arm64L0MachineOpt_ditCtx_traced, arm64L0MachineOpt_leakRes_traced,
        arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
      refine AtomSep.Entails.trans
        (by sep_perm :
          (AtomSep.effectsIgnored ∗ AtomSep.ditOwn .discarded true ∗
            (∃ₛ word, ⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some insn ∧
                (insn = .system false 0#16 → word = AtomSep.svc0InstrWord)⌝ ∗
              AtomSep.codeAt pc (AsmCore.leBytes32 word)) ∗
            AtomSep.memCredits (bs1.length + bs2.length) ∗
            (AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗
              arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
            (AtomSep.ctTraceOwn tr ∗ ⌜AsmCore.ctTrace? tr = some tr⌝) ∗
            AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2) ⊢
          ((∃ₛ word, ⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some insn ∧
              (insn = .system false 0#16 → word = AtomSep.svc0InstrWord)⌝ ∗
            AtomSep.codeAt pc (AsmCore.leBytes32 word)) ∗
            ⌜AsmCore.ctTrace? tr = some tr⌝ ∗
            AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗
            AtomSep.ditOwn .discarded true ∗ AtomSep.memCredits (bs1.length + bs2.length) ∗
            AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗
            AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2 ∗
            arm64TpidrOwnOpt useTpidr s.tpidrEl0)) ?_
      rw [AtomSep.sepExists_sepConj_left]; apply AtomSep.sepExists_elim; intro word
      rw [AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hAl, hDec, _⟩ => ?_
      refine AtomSep.Entails.trans (by sep_perm :
        (AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
          ⌜AsmCore.ctTrace? tr = some tr⌝ ∗
          AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗
          AtomSep.ditOwn .discarded true ∗ AtomSep.memCredits (bs1.length + bs2.length) ∗
          AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗
          AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2 ∗
          arm64TpidrOwnOpt useTpidr s.tpidrEl0) ⊢
        (⌜AsmCore.ctTrace? tr = some tr⌝ ∗
          AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
          AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗
          AtomSep.ditOwn .discarded true ∗ AtomSep.memCredits (bs1.length + bs2.length) ∗
          AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗
          AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2 ∗
          arm64TpidrOwnOpt useTpidr s.tpidrEl0))
        (AtomSep.pure_sepConj_elim_left fun hTr => ?_)
      have hstep := AtomSep.Effects.step_mem_read_pair_ct_spend (onExit := onExit)
        (dq1 := dq1) (dq2 := dq2) (dqDit := .discarded) (ct0 := tr)
        hAl hDec hSp hAddr hLenApp hFin hEff hDit
      refine AtomSep.Entails.trans (by sep_perm)
        (arm64_wpAtEffAt_of_reachesEffAt_local (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep ?_)
      have hTrPost : AsmCore.ctTrace? (tr ++ AsmCore.Effect.pc pc :: effs) =
          some (tr ++ AsmCore.Effect.pc pc :: effs) := by
        have hEffAll : AsmCore.ctTrace? (AsmCore.Effect.pc pc :: effs) =
            some (AsmCore.Effect.pc pc :: effs) :=
          AtomSep.Effects.ctTrace?_append_some
            (rfl : AsmCore.ctTrace? [AsmCore.Effect.pc pc] = some [AsmCore.Effect.pc pc]) hCt
        exact AtomSep.Effects.ctTrace?_append_some hTr hEffAll
      refine AtomSep.Entails.trans
        (by sep_perm :
          (((AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ AsmCore.Effect.pc pc :: effs) ∗
              AtomSep.ditOwn .discarded true ∗ AtomSep.memSpent (bs1.length + bs2.length)) ∗
            (AtomSep.regsOwn rb' ∗ AtomSep.ptsTo ea dq1 bs1 ∗
              AtomSep.ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2)) ∗
            arm64TpidrOwnOpt useTpidr s.tpidrEl0) ⊢
          (((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
              AtomSep.ctTraceOwn (tr ++ AsmCore.Effect.pc pc :: effs) ∗
              AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2) ∗
            (AtomSep.effectsIgnored ∗ AtomSep.ditOwn .discarded true ∗
              AtomSep.memSpent (bs1.length + bs2.length))))
        (AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _)
          (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _
            (AtomSep.pure_sepConj_intro_right hTrPost (AtomSep.Entails.refl _)))))

/-- Zero-assumption proof of `Arm64PairMemHook lm` for both `.erased` and `.traced` modes. -/
theorem arm64PairMemHook_proof (lm : LeakModel) : Arm64PairMemHook lm :=
  arm64PairMemHook_proofOpt true lm

/-- Parameterized zero-hook `L0 → L1` soundness for `LDP St1/Dt1/Qt1, ..., addr`
    (`checkLdpSimdInsn`) over `arm64L0MachineOpt useTpidr`. -/
theorem checkLdpSimdInsn_soundOpt (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (sz : SimdMemSize) (vt1 vt2 : VReg)
    (addr : AddrMode) (st st' : Arm64StepState) (ops : List Op)
    (hBitcast : Arm64SimdBitcastOk)
    (hChk : checkLdpSimdInsn cc sz vt1 vt2 addr st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.ldpSimd sz vt1 vt2 addr) st st' ops :=
  checkLdpSimdInsn_sound_core (useTpidr := useTpidr) lm ctx cc pc sz vt1 vt2 addr st st' ops
    (fun _ => hBitcast) (arm64PairMemHook_proofOpt useTpidr lm) hChk

/-- Parameterized zero-hook `L0 → L1` soundness for `STP St1/Dt1/Qt1, ..., addr`
    (`checkStpSimdInsn`) over `arm64L0MachineOpt useTpidr`. -/
theorem checkStpSimdInsn_soundOpt (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (sz : SimdMemSize) (vt1 vt2 : VReg)
    (addr : AddrMode) (st st' : Arm64StepState) (ops : List Op)
    (hBitcast : Arm64SimdBitcastOk)
    (hChk : checkStpSimdInsn cc sz vt1 vt2 addr st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.stpSimd sz vt1 vt2 addr) st st' ops :=
  checkStpSimdInsn_sound_core (useTpidr := useTpidr) lm ctx cc pc sz vt1 vt2 addr st st' ops
    (fun _ => hBitcast) (arm64PairMemHook_proofOpt useTpidr lm) hChk

/-- Zero-hook `L0 → L1` soundness for `LDP St1/Dt1/Qt1, ..., addr` (`checkLdpSimdInsn`). -/
theorem checkLdpSimdInsn_sound (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (sz : SimdMemSize) (vt1 vt2 : VReg)
    (addr : AddrMode) (st st' : Arm64StepState) (ops : List Op)
    (hBitcast : Arm64SimdBitcastOk)
    (hChk : checkLdpSimdInsn cc sz vt1 vt2 addr st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) (.ldpSimd sz vt1 vt2 addr) st st' ops :=
  checkLdpSimdInsn_soundOpt true lm ctx cc pc sz vt1 vt2 addr st st' ops hBitcast hChk

/-- Zero-hook `L0 → L1` soundness for `STP St1/Dt1/Qt1, ..., addr` (`checkStpSimdInsn`). -/
theorem checkStpSimdInsn_sound (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (sz : SimdMemSize) (vt1 vt2 : VReg)
    (addr : AddrMode) (st st' : Arm64StepState) (ops : List Op)
    (hBitcast : Arm64SimdBitcastOk)
    (hChk : checkStpSimdInsn cc sz vt1 vt2 addr st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) (.stpSimd sz vt1 vt2 addr) st st' ops :=
  checkStpSimdInsn_soundOpt true lm ctx cc pc sz vt1 vt2 addr st st' ops hBitcast hChk

end -- public section

-- ============================================================================
-- Section 4: `LD4 {Vt..Vt+3}.2D, [Rn]` Soundness (`checkSimdLd4Insn_sound_withHook`)
-- ============================================================================

private theorem wpOp_isaRaw_ditSafe2_elim (lm : LeakModel) (envCtx : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (r : RawId) (eff : RawEffect) (retTy : Ty) (arg1 arg2 : VarId) (env : List Val)
    (outVal : Val) (k : List Val → AtomSep.SepProp)
    (hTab : arm64RawTable r = some (eff, .ditSafe, [retTy]))
    (hRel : arm64RawRel cfg r [envGet env arg1, envGet env arg2] [outVal]) :
    wpOp arm64V4Arch lm envCtx cfg ab onExit (.isaRaw r [arg1, arg2]) env k ⊢
      k (outVal :: env) := by
  have hwp :
      wpOp arm64V4Arch lm envCtx cfg ab onExit (.isaRaw r [arg1, arg2]) env k =
        (∀ₛ outs : List Val,
          ⌜arm64RawRel cfg r [envGet env arg1, envGet env arg2] outs ∧ outs.length = 1⌝ -∗
            k (outs.reverse ++ env)) := by
    cases lm <;> simp only [wpOp, arm64V4Arch, arm64IslandSpec_table, arm64IslandSpec_rawRel,
      hTab, envGetList, List.map, List.length_singleton] <;>
      exact AtomSep.emp_sepConj _
  rw [hwp]
  refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ [outVal]) ?_
  have hPure : arm64RawRel cfg r [envGet env arg1, envGet env arg2] [outVal] ∧
      ([outVal] : List Val).length = 1 := ⟨hRel, rfl⟩
  have hEmp :
      (⌜arm64RawRel cfg r [envGet env arg1, envGet env arg2] [outVal] ∧
          ([outVal] : List Val).length = 1⌝ -∗ k ([outVal].reverse ++ env)) ⊢
        (⌜arm64RawRel cfg r [envGet env arg1, envGet env arg2] [outVal] ∧
          ([outVal] : List Val).length = 1⌝ ∗
        (⌜arm64RawRel cfg r [envGet env arg1, envGet env arg2] [outVal] ∧
          ([outVal] : List Val).length = 1⌝ -∗ k ([outVal].reverse ++ env))) :=
    AtomSep.pure_sepConj_intro_left hPure (AtomSep.Entails.refl _)
  exact AtomSep.Entails.trans hEmp (AtomSep.sepImp_mp_symm _ _)

private theorem decodeSimdSizedPure_q128_append_prefix {pfx rest : List (BitVec 8)}
    {n : Nat} (hp : pfx.length = n) :
    AtomSep.decodeSimdSizedPure .Q128 (pfx ++ rest) n =
      AtomSep.decodeSimdSizedPure .Q128 rest 0 := by
  subst hp
  have hg : ∀ j : Nat, (pfx ++ rest)[pfx.length + j]? = rest[j]? :=
    getElem?_append_right_add
  have h0 : (pfx ++ rest)[pfx.length]? = rest[0]? := by simpa using hg 0
  simp [AtomSep.decodeSimdSizedPure, AsmCore.word128OfBytesLE, AsmCore.word64OfBytesLE,
    AsmCore.word32OfBytesLE, Nat.add_assoc, h0, hg]

private theorem decodeSimdSizedPure_q128_quad_0 {bs0 bs1 bs2 bs3 : List (BitVec 8)}
    (h0 : bs0.length = 16) :
    AtomSep.decodeSimdSizedPure .Q128 (bs0 ++ bs1 ++ bs2 ++ bs3) 0 =
      AtomSep.decodeSimdSizedPure .Q128 bs0 0 := by
  rw [List.append_assoc, List.append_assoc]
  exact decodeSimdSizedPure_append_zero .Q128 h0

private theorem decodeSimdSizedPure_q128_quad_1 {bs0 bs1 bs2 bs3 : List (BitVec 8)}
    (h0 : bs0.length = 16) (h1 : bs1.length = 16) :
    AtomSep.decodeSimdSizedPure .Q128 (bs0 ++ bs1 ++ bs2 ++ bs3) 16 =
      AtomSep.decodeSimdSizedPure .Q128 bs1 0 := by
  have hEq : bs0 ++ bs1 ++ bs2 ++ bs3 = bs0 ++ (bs1 ++ (bs2 ++ bs3)) := by
    simp [List.append_assoc]
  rw [hEq, decodeSimdSizedPure_q128_append_prefix h0]
  exact decodeSimdSizedPure_append_zero .Q128 h1

private theorem decodeSimdSizedPure_q128_quad_2 {bs0 bs1 bs2 bs3 : List (BitVec 8)}
    (h0 : bs0.length = 16) (h1 : bs1.length = 16) (h2 : bs2.length = 16) :
    AtomSep.decodeSimdSizedPure .Q128 (bs0 ++ bs1 ++ bs2 ++ bs3) 32 =
      AtomSep.decodeSimdSizedPure .Q128 bs2 0 := by
  have hEq : bs0 ++ bs1 ++ bs2 ++ bs3 = (bs0 ++ bs1) ++ (bs2 ++ bs3) := by
    simp [List.append_assoc]
  rw [hEq, decodeSimdSizedPure_q128_append_prefix (by simp [h0, h1])]
  exact decodeSimdSizedPure_append_zero .Q128 h2

private theorem decodeSimdSizedPure_q128_quad_3 {bs0 bs1 bs2 bs3 : List (BitVec 8)}
    (h0 : bs0.length = 16) (h1 : bs1.length = 16) (h2 : bs2.length = 16) :
    AtomSep.decodeSimdSizedPure .Q128 (bs0 ++ bs1 ++ bs2 ++ bs3) 48 =
      AtomSep.decodeSimdSizedPure .Q128 bs3 0 :=
  decodeSimdSizedPure_q128_append_prefix (by simp [h0, h1, h2])

private theorem emitLeak_memRead_quad_to_credits (lm : LeakModel)
    (ea0 ea1 ea2 ea3 : BitVec 64) :
    (arm64V4Arch.emitLeak lm (.memRead ea0 .w128) ∗
     arm64V4Arch.emitLeak lm (.memRead ea1 .w128) ∗
     arm64V4Arch.emitLeak lm (.memRead ea2 .w128) ∗
     arm64V4Arch.emitLeak lm (.memRead ea3 .w128)) ⊢
      modeCredits lm 64 := by
  cases lm
  · simp only [arm64V4Arch_emitLeak_erased, modeCredits]; sep_perm
  · simp only [arm64V4Arch_emitLeak_traced_memRead, modeCredits, MemW.bytes]
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono (AtomSep.sepConj_elim_left _ _)
        (AtomSep.sepConj_mono (AtomSep.sepConj_elim_left _ _)
          (AtomSep.sepConj_mono (AtomSep.sepConj_elim_left _ _)
            (AtomSep.sepConj_elim_left _ _)))) ?_
    rw [← AtomSep.memCredits_add, ← AtomSep.memCredits_add, ← AtomSep.memCredits_add]
    exact AtomSep.Entails.refl _

private theorem ld4Zip1_table :
    arm64RawTable ld4Zip1RawId = some (.pureDet, .ditSafe, [.v128]) := rfl

private theorem ld4Zip2_table :
    arm64RawTable ld4Zip2RawId = some (.pureDet, .ditSafe, [.v128]) := rfl

private theorem ld4Zip1_rel (cfg : Arm64CallCfg) (a b : BitVec 128) :
    arm64RawRel cfg ld4Zip1RawId [.v128 a, .v128 b]
      [.v128 (AtomSep.evalSimdPermuteVal true 3#2 0b011#3 a b)] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr
    (arm64RawSimdRel_permute true 3#2 0b011#3 a b rfl)

private theorem ld4Zip2_rel (cfg : Arm64CallCfg) (a b : BitVec 128) :
    arm64RawRel cfg ld4Zip2RawId [.v128 a, .v128 b]
      [.v128 (AtomSep.evalSimdPermuteVal true 3#2 0b111#3 a b)] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr
    (arm64RawSimdRel_permute true 3#2 0b111#3 a b rfl)

private theorem simdDeinterleaveReg_ld4_2d_0 (c0 c1 c2 c3 : BitVec 128) :
    AsmCore.simdDeinterleaveReg true 3#2 4 0 c0 c1 c2 c3 =
      AtomSep.evalSimdPermuteVal true 3#2 0b011#3 c0 c2 := rfl

private theorem simdDeinterleaveReg_ld4_2d_1 (c0 c1 c2 c3 : BitVec 128) :
    AsmCore.simdDeinterleaveReg true 3#2 4 1 c0 c1 c2 c3 =
      AtomSep.evalSimdPermuteVal true 3#2 0b111#3 c0 c2 := rfl

private theorem simdDeinterleaveReg_ld4_2d_2 (c0 c1 c2 c3 : BitVec 128) :
    AsmCore.simdDeinterleaveReg true 3#2 4 2 c0 c1 c2 c3 =
      AtomSep.evalSimdPermuteVal true 3#2 0b011#3 c1 c3 := rfl

private theorem simdDeinterleaveReg_ld4_2d_3 (c0 c1 c2 c3 : BitVec 128) :
    AsmCore.simdDeinterleaveReg true 3#2 4 3 c0 c1 c2 c3 =
      AtomSep.evalSimdPermuteVal true 3#2 0b111#3 c1 c3 := rfl

private theorem evalMemReadFinish?_ld4_2d (pc : BitVec 64) (idx : BitVec 5) (rm vt : VReg)
    (rb0 : AtomSep.MachineRegs) (bs : List (BitVec 8)) :
    AtomSep.evalMemReadFinish? pc (.simdLdStMulti true true 3#2 4 (.gpr idx) false rm vt) rb0 bs =
      let c0 := AtomSep.decodeSimdSizedPure .Q128 bs 0
      let c1 := AtomSep.decodeSimdSizedPure .Q128 bs 16
      let c2 := AtomSep.decodeSimdSizedPure .Q128 bs 32
      let c3 := AtomSep.decodeSimdSizedPure .Q128 bs 48
      some (pc + 4#64,
        (((rb0.writeVReg128 vt (AsmCore.simdDeinterleaveReg true 3#2 4 0 c0 c1 c2 c3)).writeVReg128
          (vt + 1#5) (AsmCore.simdDeinterleaveReg true 3#2 4 1 c0 c1 c2 c3)).writeVReg128
          (vt + 2#5) (AsmCore.simdDeinterleaveReg true 3#2 4 2 c0 c1 c2 c3)).writeVReg128
          (vt + 3#5) (AsmCore.simdDeinterleaveReg true 3#2 4 3 c0 c1 c2 c3)) := rfl

private theorem l1Sim_enter (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (st : Arm64StepState) (insn : _root_.Arm64.Instr) (ops : List Op)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp) (Q : AtomSep.SepProp)
    (hBody :
      LocMap.EnvMatches Arm64Loc.readLoc st.locMap env s →
      s.sp = ({ fs with spOffset := st.spOffset } : FrameState Arm64Loc).currentSp →
      s.tpidrEl0 = cfg.tlsBase →
      (((arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
        arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
        PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s) ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢ Q) :
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢ Q := by
  let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono (l1Ctx_to_ditCtx useTpidr lm ctx)
      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
        (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
          (AtomSep.sepConj_mono (l1StepRel_unpack useTpidr lm cfg cc fs st env tr s) (AtomSep.Entails.refl _))))) ?_
  refine AtomSep.Entails.trans (by sep_perm :
    ((arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      (⌜LocMap.EnvMatches Arm64Loc.readLoc st.locMap env s ∧
          s.sp = fs0.currentSp ∧ s.tpidrEl0 = cfg.tlsBase⌝ ∗
        arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
        PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s) ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
    (⌜LocMap.EnvMatches Arm64Loc.readLoc st.locMap env s ∧
        s.sp = fs0.currentSp ∧ s.tpidrEl0 = cfg.tlsBase⌝ ∗
      (((arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
        arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
        PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s) ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k))) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_
  exact hBody hMatch hSpEq hTlsEq

private theorem disjoint_ea_delta16 (ea d : BitVec 64) (hd : 16 ≤ d.toNat ∧ d.toNat ≤ 48) :
    ∀ a : BitVec 64, (a - ea).toNat < 16 → ¬ (a - (ea + d)).toNat < 16 := by
  intro a h1 h2
  have hSub : a - (ea + d) = (a - ea) - d := by bv_omega
  rw [hSub] at h2
  bv_omega

private theorem ptsTo_lift_uninit_or
    {ea1 eaU : BitVec 64} {dq1 : AtomSep.Dfrac} {bs1 : List (BitVec 8)} {nU : Nat}
    {R1 Ru P_init Q_un : AtomSep.SepProp}
    [AtomSep.SepEffFrag R1] [AtomSep.SepEffFrag Ru]
    (hlen1_le : bs1.length ≤ 2 ^ 64) (hlenU_le : nU ≤ 2 ^ 64)
    (hdisj : ∀ a : BitVec 64, (a - ea1).toNat < bs1.length → ¬ (a - eaU).toNat < nU) :
    (AtomSep.ptsTo ea1 dq1 bs1 ∗
      (AtomSep.ptsTo ea1 dq1 bs1 -∗
        (R1 ∗ (P_init ∨ₛ (Ru ∗ AtomSep.ptsToUninit eaU nU ∗ Q_un))))) ⊢
    ((AtomSep.ptsTo ea1 dq1 bs1 ∗ (AtomSep.ptsTo ea1 dq1 bs1 -∗ R1 ∗ P_init))
     ∨ₛ
     ((R1 ∗ Ru) ∗ AtomSep.ptsToUninit eaU nU ∗
       (AtomSep.ptsTo ea1 dq1 bs1 ∗ (AtomSep.ptsTo ea1 dq1 bs1 -∗ Q_un)))) := by
  rw [AtomSep.sepOr_sepConj_right]
  refine AtomSep.Entails.trans AtomSep.ptsTo_wand_sepOr ?_
  refine AtomSep.sepOr_elim (AtomSep.sepOr_intro_left _ _) ?_
  refine AtomSep.Entails.trans ?_ (AtomSep.sepOr_intro_right _ _)
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono_right _
      (AtomSep.sepImp_mono (AtomSep.Entails.refl _)
        (by sep_perm :
          (R1 ∗ (Ru ∗ AtomSep.ptsToUninit eaU nU ∗ Q_un)) ⊢
          ((R1 ∗ Ru) ∗ AtomSep.ptsToUninit eaU nU ∗ Q_un)))) ?_
  refine AtomSep.Entails.trans
    (AtomSep.ptsTo_disjoint_wand_extract_uninit hlen1_le hlenU_le hdisj) ?_
  sep_perm

private theorem ptsTo_push_back {P1 R1 B Q_un Q_init : AtomSep.SepProp}
    (hInner : (B ∗ Q_un) ⊢ Q_init) :
    ((R1 ∗ B) ∗ (P1 ∗ (P1 -∗ Q_un))) ⊢ (P1 ∗ (P1 -∗ R1 ∗ Q_init)) := by
  refine AtomSep.Entails.trans
    (by sep_perm : ((R1 ∗ B) ∗ (P1 ∗ (P1 -∗ Q_un))) ⊢ (P1 ∗ (R1 ∗ B ∗ (P1 -∗ Q_un)))) ?_
  refine AtomSep.sepConj_mono_right _ ?_
  refine AtomSep.sepImp_intro ?_
  refine AtomSep.Entails.trans
    (by sep_perm : ((R1 ∗ B ∗ (P1 -∗ Q_un)) ∗ P1) ⊢ (R1 ∗ (B ∗ ((P1 -∗ Q_un) ∗ P1)))) ?_
  refine AtomSep.sepConj_mono_right _ ?_
  exact AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ (AtomSep.sepImp_mp _ _)) hInner

private theorem exists_pure_lift_uninit_or {eaU : BitVec 64} {n nU : Nat}
    {Ru : AtomSep.SepProp}
    {P_init Q_un : AtomSep.Dfrac → List (BitVec 8) → AtomSep.SepProp} :
    (∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ ∗
      (P_init dq bs ∨ₛ (Ru ∗ AtomSep.ptsToUninit eaU nU ∗ Q_un dq bs))) ⊢
    ((∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ ∗ P_init dq bs)
     ∨ₛ
     (Ru ∗ AtomSep.ptsToUninit eaU nU ∗
       ∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ ∗ Q_un dq bs)) := by
  refine AtomSep.sepExists_elim fun dq => AtomSep.sepExists_elim fun bs =>
    AtomSep.pure_sepConj_elim_left fun hLen => ?_
  refine AtomSep.sepOr_elim ?_ ?_
  · refine AtomSep.Entails.trans ?_ (AtomSep.sepOr_intro_left _ _)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ dq)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bs)
    exact AtomSep.pure_sepConj_intro_left hLen (AtomSep.Entails.refl _)
  · refine AtomSep.Entails.trans ?_ (AtomSep.sepOr_intro_right _ _)
    refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ dq)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bs)
    exact AtomSep.pure_sepConj_intro_left hLen (AtomSep.Entails.refl _)

private theorem exists_pure_push_back {n : Nat} {B : AtomSep.SepProp}
    {Q_un Q_init : AtomSep.Dfrac → List (BitVec 8) → AtomSep.SepProp}
    (hInner : ∀ dq bs, bs.length = n → (B ∗ Q_un dq bs) ⊢ Q_init dq bs) :
    (B ∗ ∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ ∗ Q_un dq bs) ⊢
    (∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ ∗ Q_init dq bs) := by
  rw [AtomSep.sepExists_sepConj_right]
  refine AtomSep.sepExists_elim fun dq => ?_
  rw [AtomSep.sepExists_sepConj_right]
  refine AtomSep.sepExists_elim fun bs => ?_
  refine AtomSep.Entails.trans
    (by sep_perm : (B ∗ (⌜bs.length = n⌝ ∗ Q_un dq bs)) ⊢ (⌜bs.length = n⌝ ∗ (B ∗ Q_un dq bs))) ?_
  refine AtomSep.pure_sepConj_elim_left fun hLen => ?_
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ dq)
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bs)
  exact AtomSep.pure_sepConj_intro_left hLen (hInner dq bs hLen)

private theorem load_uninit_to_init {eaU : BitVec 64} {nU : Nat}
    {bsU : List (BitVec 8)} {K : List (BitVec 8) → AtomSep.SepProp}
    (hLen : bsU.length = nU) :
    ((AtomSep.emp ∗ AtomSep.ptsTo eaU .full bsU) ∗
      ∀ₛ bs : List (BitVec 8), ⌜bs.length = nU⌝ -∗ AtomSep.ptsTo eaU .full bs -∗ K bs) ⊢
    (∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8),
      ⌜bs.length = nU⌝ ∗ AtomSep.ptsTo eaU dq bs ∗ (AtomSep.ptsTo eaU dq bs -∗ K bs)) := by
  refine AtomSep.Entails.trans (by sep_perm :
    ((AtomSep.emp ∗ AtomSep.ptsTo eaU .full bsU) ∗
      ∀ₛ bs : List (BitVec 8), ⌜bs.length = nU⌝ -∗ AtomSep.ptsTo eaU .full bs -∗ K bs) ⊢
    (AtomSep.ptsTo eaU .full bsU ∗
      ∀ₛ bs : List (BitVec 8), ⌜bs.length = nU⌝ -∗ AtomSep.ptsTo eaU .full bs -∗ K bs)) ?_
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ AtomSep.Dfrac.full)
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bsU)
  refine AtomSep.pure_sepConj_intro_left hLen ?_
  refine AtomSep.sepConj_mono_right _ ?_
  refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ bsU) ?_
  refine AtomSep.Entails.trans
    (AtomSep.pure_sepConj_intro_right hLen (AtomSep.Entails.refl _)) ?_
  exact AtomSep.sepImp_mp _ _

private theorem wpAtEffAt_uninit_or_elim {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc eaU : BitVec 64} {nU : Nat}
    {P Ru P_init Q_un Q : AtomSep.SepProp}
    (hFold : ∀ bsU : List (BitVec 8), bsU.length = nU →
      (Ru ∗ AtomSep.ptsTo eaU .full bsU ∗ Q_un) ⊢ P_init)
    (hInit : (P ∗ P_init) ⊢ (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q) :
    (P ∗ (P_init ∨ₛ (Ru ∗ AtomSep.ptsToUninit eaU nU ∗ Q_un))) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q := by
  rw [AtomSep.sepOr_sepConj_right]
  refine AtomSep.sepOr_elim hInit ?_
  refine AtomSep.Entails.trans
    (by sep_perm : (P ∗ (Ru ∗ AtomSep.ptsToUninit eaU nU ∗ Q_un)) ⊢
      (AtomSep.ptsToUninit eaU nU ∗ (P ∗ Ru ∗ Q_un))) ?_
  unfold L0Machine.wpAtEffAt
  rw [arm64L0MachineOpt_wpAtEff_eq]
  refine AtomSep.Effects.WpAtEff.materialize_uninit eaU nU fun bsU hLenU => ?_
  refine AtomSep.Entails.trans ?_ hInit
  refine AtomSep.Entails.trans
    (by sep_perm : (AtomSep.ptsTo eaU .full bsU ∗ (P ∗ Ru ∗ Q_un)) ⊢
      (P ∗ (Ru ∗ AtomSep.ptsTo eaU .full bsU ∗ Q_un))) ?_
  exact AtomSep.sepConj_mono_right _ (hFold bsU hLenU)

private abbrev wpLoadBody16 (ea : BitVec 64) (K : List (BitVec 8) → AtomSep.SepProp) :
    AtomSep.SepProp :=
  (∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8),
    ⌜bs.length = 16⌝ ∗ AtomSep.ptsTo ea dq bs ∗ (AtomSep.ptsTo ea dq bs -∗ K bs))
  ∨ₛ
  (AtomSep.ptsToUninit ea 16 ∗
    ∀ₛ bs : List (BitVec 8), ⌜bs.length = 16⌝ -∗ AtomSep.ptsTo ea .full bs -∗ K bs)

private theorem wpAtEffAt_quad_load_or_elim {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea : BitVec 64} {dq0 : AtomSep.Dfrac} {bs0 : List (BitVec 8)}
    {P R1 R2 R3 Q : AtomSep.SepProp}
    [AtomSep.SepEffFrag R1] [AtomSep.SepEffFrag R2] [AtomSep.SepEffFrag R3]
    {K : List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → AtomSep.SepProp}
    (hLen0 : bs0.length = 16)
    (hInit :
      (P ∗
        (AtomSep.ptsTo ea dq0 bs0 ∗
          (AtomSep.ptsTo ea dq0 bs0 -∗
            R1 ∗ ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
              ⌜bs1.length = 16⌝ ∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
              (AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
                R2 ∗ ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
                  ⌜bs2.length = 16⌝ ∗ AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
                  (AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗
                    R3 ∗ ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
                      ⌜bs3.length = 16⌝ ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
                      (AtomSep.ptsTo (ea + 48#64) dq3 bs3 -∗ K bs1 bs2 bs3)))))) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q) :
    (P ∗
      (AtomSep.ptsTo ea dq0 bs0 ∗
        (AtomSep.ptsTo ea dq0 bs0 -∗
          R1 ∗ wpLoadBody16 (ea + 16#64) fun bs1 =>
            R2 ∗ wpLoadBody16 (ea + 32#64) fun bs2 =>
              R3 ∗ wpLoadBody16 (ea + 48#64) fun bs3 => K bs1 bs2 bs3))) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q := by
  have hle16 : (16 : Nat) ≤ 2 ^ 64 := by decide
  have hle0 : bs0.length ≤ 2 ^ 64 := by omega
  have hD01 : ∀ a : BitVec 64, (a - ea).toNat < bs0.length → ¬ (a - (ea + 16#64)).toNat < 16 := by
    simpa [hLen0] using disjoint_ea_delta16 ea 16#64 (by decide)
  have hD02 : ∀ a : BitVec 64, (a - ea).toNat < bs0.length → ¬ (a - (ea + 32#64)).toNat < 16 := by
    simpa [hLen0] using disjoint_ea_delta16 ea 32#64 (by decide)
  have hD03 : ∀ a : BitVec 64, (a - ea).toNat < bs0.length → ¬ (a - (ea + 48#64)).toNat < 16 := by
    simpa [hLen0] using disjoint_ea_delta16 ea 48#64 (by decide)
  have hD12 : ∀ a : BitVec 64, (a - (ea + 16#64)).toNat < 16 → ¬ (a - (ea + 32#64)).toNat < 16 := by
    have hEq : ea + 32#64 = (ea + 16#64) + 16#64 := by bv_omega
    rw [hEq]; exact disjoint_ea_delta16 (ea + 16#64) 16#64 (by decide)
  have hD13 : ∀ a : BitVec 64, (a - (ea + 16#64)).toNat < 16 → ¬ (a - (ea + 48#64)).toNat < 16 := by
    have hEq : ea + 48#64 = (ea + 16#64) + 32#64 := by bv_omega
    rw [hEq]; exact disjoint_ea_delta16 (ea + 16#64) 32#64 (by decide)
  have hD23 : ∀ a : BitVec 64, (a - (ea + 32#64)).toNat < 16 → ¬ (a - (ea + 48#64)).toNat < 16 := by
    have hEq : ea + 48#64 = (ea + 32#64) + 16#64 := by bv_omega
    rw [hEq]; exact disjoint_ea_delta16 (ea + 32#64) 16#64 (by decide)
  -- Step 1: eliminate uninit disjunct on load 1 (ea + 16)
  refine wpAtEffAt_pair_load_or_elim hle0 hle16 hD01 ?_
  -- Step 2: lift and eliminate uninit disjunct on load 2 (ea + 32)
  have hLift2 :
      (AtomSep.ptsTo ea dq0 bs0 ∗
        (AtomSep.ptsTo ea dq0 bs0 -∗
          R1 ∗ ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
            ⌜bs1.length = 16⌝ ∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
            (AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
              R2 ∗ wpLoadBody16 (ea + 32#64) fun bs2 =>
                R3 ∗ wpLoadBody16 (ea + 48#64) fun bs3 => K bs1 bs2 bs3))) ⊢
      ((AtomSep.ptsTo ea dq0 bs0 ∗
        (AtomSep.ptsTo ea dq0 bs0 -∗
          R1 ∗ ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
            ⌜bs1.length = 16⌝ ∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
            (AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
              R2 ∗ ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
                ⌜bs2.length = 16⌝ ∗ AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
                (AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗
                  R3 ∗ wpLoadBody16 (ea + 48#64) fun bs3 => K bs1 bs2 bs3))))
       ∨ₛ
       ((R1 ∗ (R2 ∗ AtomSep.emp)) ∗ AtomSep.ptsToUninit (ea + 32#64) 16 ∗
         (AtomSep.ptsTo ea dq0 bs0 ∗
           (AtomSep.ptsTo ea dq0 bs0 -∗
             ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
               ⌜bs1.length = 16⌝ ∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
               (AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
                 ∀ₛ bs2 : List (BitVec 8), ⌜bs2.length = 16⌝ -∗ AtomSep.ptsTo (ea + 32#64) .full bs2 -∗
                   R3 ∗ wpLoadBody16 (ea + 48#64) fun bs3 => K bs1 bs2 bs3))))) := by
    refine AtomSep.Entails.trans ?_ (ptsTo_lift_uninit_or hle0 hle16 hD02)
    refine AtomSep.sepConj_mono_right _ (AtomSep.sepImp_mono (AtomSep.Entails.refl _)
      (AtomSep.sepConj_mono_right _ ?_))
    refine AtomSep.Entails.trans ?_ exists_pure_lift_uninit_or
    refine AtomSep.sepExists_mono fun dq1 => AtomSep.sepExists_mono fun bs1 =>
      AtomSep.pure_sepConj_elim_left fun hLen1 => AtomSep.pure_sepConj_intro_left hLen1 ?_
    have hle1 : bs1.length ≤ 2 ^ 64 := by omega
    have hD12' : ∀ a : BitVec 64, (a - (ea + 16#64)).toNat < bs1.length → ¬ (a - (ea + 32#64)).toNat < 16 := by
      simpa [hLen1] using hD12
    refine AtomSep.Entails.trans ?_ (ptsTo_lift_uninit_or (Ru := AtomSep.emp) hle1 hle16 hD12')
    refine AtomSep.sepConj_mono_right _ (AtomSep.sepImp_mono (AtomSep.Entails.refl _)
      (AtomSep.sepConj_mono_right _ ?_))
    refine AtomSep.sepOr_elim (AtomSep.sepOr_intro_left _ _) ?_
    refine AtomSep.Entails.trans ?_ (AtomSep.sepOr_intro_right _ _)
    sep_perm
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ hLift2) ?_
  refine wpAtEffAt_uninit_or_elim (fun bs2 hLen2 => ?_) ?_
  · refine AtomSep.Entails.trans
      (by sep_perm :
        ((R1 ∗ (R2 ∗ AtomSep.emp)) ∗ AtomSep.ptsTo (ea + 32#64) .full bs2 ∗ _) ⊢
        ((R1 ∗ (R2 ∗ (AtomSep.emp ∗ AtomSep.ptsTo (ea + 32#64) .full bs2))) ∗ _)) ?_
    refine ptsTo_push_back (exists_pure_push_back fun dq1 bs1 _ => ?_)
    exact ptsTo_push_back (load_uninit_to_init hLen2)
  -- Step 3: lift and eliminate uninit disjunct on load 3 (ea + 48)
  have hLift3 :
      (AtomSep.ptsTo ea dq0 bs0 ∗
        (AtomSep.ptsTo ea dq0 bs0 -∗
          R1 ∗ ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
            ⌜bs1.length = 16⌝ ∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
            (AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
              R2 ∗ ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
                ⌜bs2.length = 16⌝ ∗ AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
                (AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗
                  R3 ∗ wpLoadBody16 (ea + 48#64) fun bs3 => K bs1 bs2 bs3)))) ⊢
      ((AtomSep.ptsTo ea dq0 bs0 ∗
        (AtomSep.ptsTo ea dq0 bs0 -∗
          R1 ∗ ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
            ⌜bs1.length = 16⌝ ∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
            (AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
              R2 ∗ ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
                ⌜bs2.length = 16⌝ ∗ AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
                (AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗
                  R3 ∗ ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
                    ⌜bs3.length = 16⌝ ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
                    (AtomSep.ptsTo (ea + 48#64) dq3 bs3 -∗ K bs1 bs2 bs3)))))
       ∨ₛ
       ((R1 ∗ (R2 ∗ (R3 ∗ AtomSep.emp))) ∗ AtomSep.ptsToUninit (ea + 48#64) 16 ∗
         (AtomSep.ptsTo ea dq0 bs0 ∗
           (AtomSep.ptsTo ea dq0 bs0 -∗
             ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
               ⌜bs1.length = 16⌝ ∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
               (AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
                 ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
                   ⌜bs2.length = 16⌝ ∗ AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
                   (AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗
                     ∀ₛ bs3 : List (BitVec 8), ⌜bs3.length = 16⌝ -∗ AtomSep.ptsTo (ea + 48#64) .full bs3 -∗
                       K bs1 bs2 bs3)))))) := by
    refine AtomSep.Entails.trans ?_ (ptsTo_lift_uninit_or hle0 hle16 hD03)
    refine AtomSep.sepConj_mono_right _ (AtomSep.sepImp_mono (AtomSep.Entails.refl _)
      (AtomSep.sepConj_mono_right _ ?_))
    refine AtomSep.Entails.trans ?_ exists_pure_lift_uninit_or
    refine AtomSep.sepExists_mono fun dq1 => AtomSep.sepExists_mono fun bs1 =>
      AtomSep.pure_sepConj_elim_left fun hLen1 => AtomSep.pure_sepConj_intro_left hLen1 ?_
    have hle1 : bs1.length ≤ 2 ^ 64 := by omega
    have hD13' : ∀ a : BitVec 64, (a - (ea + 16#64)).toNat < bs1.length → ¬ (a - (ea + 48#64)).toNat < 16 := by
      simpa [hLen1] using hD13
    refine AtomSep.Entails.trans ?_ (ptsTo_lift_uninit_or hle1 hle16 hD13')
    refine AtomSep.sepConj_mono_right _ (AtomSep.sepImp_mono (AtomSep.Entails.refl _)
      (AtomSep.sepConj_mono_right _ ?_))
    refine AtomSep.Entails.trans ?_ exists_pure_lift_uninit_or
    refine AtomSep.sepExists_mono fun dq2 => AtomSep.sepExists_mono fun bs2 =>
      AtomSep.pure_sepConj_elim_left fun hLen2 => AtomSep.pure_sepConj_intro_left hLen2 ?_
    have hle2 : bs2.length ≤ 2 ^ 64 := by omega
    have hD23' : ∀ a : BitVec 64, (a - (ea + 32#64)).toNat < bs2.length → ¬ (a - (ea + 48#64)).toNat < 16 := by
      simpa [hLen2] using hD23
    refine AtomSep.Entails.trans ?_ (ptsTo_lift_uninit_or (Ru := AtomSep.emp) hle2 hle16 hD23')
    refine AtomSep.sepConj_mono_right _ (AtomSep.sepImp_mono (AtomSep.Entails.refl _)
      (AtomSep.sepConj_mono_right _ ?_))
    refine AtomSep.sepOr_elim (AtomSep.sepOr_intro_left _ _) ?_
    refine AtomSep.Entails.trans ?_ (AtomSep.sepOr_intro_right _ _)
    sep_perm
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ hLift3) ?_
  refine wpAtEffAt_uninit_or_elim (fun bs3 hLen3 => ?_) hInit
  refine AtomSep.Entails.trans
    (by sep_perm :
      ((R1 ∗ (R2 ∗ (R3 ∗ AtomSep.emp))) ∗ AtomSep.ptsTo (ea + 48#64) .full bs3 ∗ _) ⊢
      ((R1 ∗ (R2 ∗ (R3 ∗ (AtomSep.emp ∗ AtomSep.ptsTo (ea + 48#64) .full bs3)))) ∗ _)) ?_
  refine ptsTo_push_back (exists_pure_push_back fun dq1 bs1 _ => ?_)
  refine ptsTo_push_back (exists_pure_push_back fun dq2 bs2 _ => ?_)
  exact ptsTo_push_back (load_uninit_to_init hLen3)

public section

/-- `L0 → L1` soundness for `LD4 {Vt.2D, Vt+1.2D, Vt+2.2D, Vt+3.2D}, [Rn]`
    (`checkSimdLd4Insn`), parameterized by `Arm64QuadMemHook lm`. -/
theorem checkSimdLd4Insn_sound_withHookOpt (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64)
    (isLoad q : Bool) (size : BitVec 2) (selem : Nat) (rn : Reg) (postIdx : Bool)
    (rm vt : VReg) (st st' : Arm64StepState) (ops : List Op)
    (hQuad : Arm64QuadMemHookOpt useTpidr lm)
    (hChk : checkSimdLd4Insn cc isLoad q size selem rn postIdx vt st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64)
      (.simdLdStMulti isLoad q size selem rn postIdx rm vt) st st' ops := by
  unfold checkSimdLd4Insn at hChk
  split at hChk
  · rename_i hHdr
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hHdr
    rcases hHdr with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    cases hGpr : arm64GprLoc? rn with
    | none => simp [hGpr] at hChk
    | some rnLoc =>
      simp only [hGpr] at hChk
      cases hLk : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap rnLoc with
      | none => simp [hLk] at hChk
      | some eaVar =>
        simp only [hLk] at hChk
        split at hChk
        · rename_i hOpsEq
          rw [arm64OpsEq_iff] at hOpsEq
          let lm0 := st.locMap.shift 14
          cases hVr0 : checkVRegWriteUpdate cc st vt lm0 3 with
          | none => simp [lm0, hVr0] at hChk
          | some lm1 =>
            have hVr0' := hVr0; dsimp only [lm0] at hVr0'; rw [hVr0'] at hChk; dsimp only at hChk
            cases hVr1 : checkVRegWriteUpdate cc st (vt + 1#5) lm1 2 with
            | none => simp [hVr1] at hChk
            | some lm2 =>
              simp only [hVr1] at hChk
              cases hVr2 : checkVRegWriteUpdate cc st (vt + 2#5) lm2 1 with
              | none => simp [hVr2] at hChk
              | some lm3 =>
                simp only [hVr2] at hChk
                cases hVr3 : checkVRegWriteUpdate cc st (vt + 3#5) lm3 0 with
                | none => simp [hVr3] at hChk
                | some lm4 =>
                  simp only [hVr3, Option.some.injEq] at hChk
                  subst hChk
                  have hRnGpr : ∃ (idx : BitVec 5) (hlt : idx.toNat < 31),
                      rn = .gpr idx ∧ rnLoc = .x ⟨idx.toNat, hlt⟩ := by
                    cases rn with
                    | gpr idx =>
                      simp only [arm64GprLoc?] at hGpr
                      split at hGpr
                      · rename_i hlt; cases hGpr; exact ⟨idx, hlt, rfl, rfl⟩
                      · cases hGpr
                    | sp | xzr => simp [arm64GprLoc?] at hGpr
                  rcases hRnGpr with ⟨idx, hlt, rfl, rfl⟩
                  intro envCtx cfg fs onExit env tr s k
                  let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
                  let insn : _root_.Arm64.Instr := .simdLdStMulti true true 3#2 4 (.gpr idx) false rm vt
                  refine l1Sim_enter useTpidr lm ctx envCtx cfg cc fs onExit pc st insn ops env tr s k _ ?_
                  intro hMatch hSpEq hTlsEq
                  let ea : BitVec 64 := s.readReg64 (.gpr idx)
                  have hEa : envGet env eaVar = .int .w64 ea := by
                    have hLk' : LocMap.lookup st.locMap (.x ⟨idx.toNat, hlt⟩) = some eaVar := by
                      have hEq : @LocMap.lookup Arm64Loc _ st.locMap (.x ⟨idx.toNat, hlt⟩) =
                          @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap (.x ⟨idx.toNat, hlt⟩) := by
                        congr 1
                      exact hEq.trans hLk
                    have hM := (hMatch (.x ⟨idx.toNat, hlt⟩) eaVar hLk').symm
                    have hBit : BitVec.ofNat 5 idx.toNat = idx := by
                      apply BitVec.eq_of_toNat_eq; simp
                    have hNe31 : idx ≠ 31#5 := by
                      intro hEq; subst hEq; exact absurd hlt (by decide)
                    simpa [Arm64Loc.readLoc, CpuState.readReg64, hBit, hNe31, ea] using hM
                  rw [hOpsEq]
                  simp only [wpOps]
                  refine wpAtEffAt_wpOp_load_elim lm envCtx cfg fs.ab .w128 eaVar ea env _ hEa ?_
                  refine sepConj_sepExists_elim fun dq0 => ?_
                  refine sepConj_sepExists_elim fun bs0 => ?_
                  refine sepConj_pure_sepConj_elim fun hLen0 => ?_
                  have hLen0' : bs0.length = 16 := hLen0
                  let c0 := AtomSep.decodeSimdSizedPure .Q128 bs0 0
                  have hDec0 : Val.decodeLE .w128 bs0 = .v128 c0 := rfl
                  rw [hDec0]
                  let env1 : List Val := .v128 c0 :: env
                  let envOf (bs1 bs2 bs3 : List (BitVec 8)) : List Val :=
                    let c1 := AtomSep.decodeSimdSizedPure .Q128 bs1 0
                    let c2 := AtomSep.decodeSimdSizedPure .Q128 bs2 0
                    let c3 := AtomSep.decodeSimdSizedPure .Q128 bs3 0
                    let v0 := AtomSep.evalSimdPermuteVal true 3#2 0b011#3 c0 c2
                    let v1 := AtomSep.evalSimdPermuteVal true 3#2 0b111#3 c0 c2
                    let v2 := AtomSep.evalSimdPermuteVal true 3#2 0b011#3 c1 c3
                    let v3 := AtomSep.evalSimdPermuteVal true 3#2 0b111#3 c1 c3
                    [.v128 v3, .v128 v2, .v128 v1, .v128 v0,
                     .v128 c3, .int .w64 (ea + 48#64), .int .w64 48#64,
                     .v128 c2, .int .w64 (ea + 32#64), .int .w64 32#64,
                     .v128 c1, .int .w64 (ea + 16#64), .int .w64 16#64,
                     .v128 c0] ++ env
                  have hTailZips : ∀ (bs1 bs2 bs3 : List (BitVec 8)),
                      let c1 := AtomSep.decodeSimdSizedPure .Q128 bs1 0
                      let c2 := AtomSep.decodeSimdSizedPure .Q128 bs2 0
                      let c3 := AtomSep.decodeSimdSizedPure .Q128 bs3 0
                      let e10 : List Val :=
                        .v128 c3 :: .int .w64 (ea + 48#64) :: .int .w64 48#64 ::
                        .v128 c2 :: .int .w64 (ea + 32#64) :: .int .w64 32#64 ::
                        .v128 c1 :: .int .w64 (ea + 16#64) :: .int .w64 16#64 :: env1
                      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                        [Op.isaRaw ld4Zip1RawId [9, 3],
                         Op.isaRaw ld4Zip2RawId [10, 4],
                         Op.isaRaw ld4Zip1RawId [8, 2],
                         Op.isaRaw ld4Zip2RawId [9, 3]] e10 k ⊢
                        k (envOf bs1 bs2 bs3) := by
                    intro bs1 bs2 bs3 c1 c2 c3 e10
                    simp only [wpOps]
                    refine AtomSep.Entails.trans
                      (wpOp_isaRaw_ditSafe2_elim lm envCtx cfg fs.ab onExit ld4Zip1RawId .pureDet .v128
                        9 3 e10 (.v128 (AtomSep.evalSimdPermuteVal true 3#2 0b011#3 c0 c2)) _
                        ld4Zip1_table (ld4Zip1_rel cfg c0 c2)) ?_
                    refine AtomSep.Entails.trans
                      (wpOp_isaRaw_ditSafe2_elim lm envCtx cfg fs.ab onExit ld4Zip2RawId .pureDet .v128
                        10 4 _ (.v128 (AtomSep.evalSimdPermuteVal true 3#2 0b111#3 c0 c2)) _
                        ld4Zip2_table (ld4Zip2_rel cfg c0 c2)) ?_
                    refine AtomSep.Entails.trans
                      (wpOp_isaRaw_ditSafe2_elim lm envCtx cfg fs.ab onExit ld4Zip1RawId .pureDet .v128
                        8 2 _ (.v128 (AtomSep.evalSimdPermuteVal true 3#2 0b011#3 c1 c3)) _
                        ld4Zip1_table (ld4Zip1_rel cfg c1 c3)) ?_
                    exact wpOp_isaRaw_ditSafe2_elim lm envCtx cfg fs.ab onExit ld4Zip2RawId .pureDet .v128
                      9 3 _ (.v128 (AtomSep.evalSimdPermuteVal true 3#2 0b111#3 c1 c3)) k
                      ld4Zip2_table (ld4Zip2_rel cfg c1 c3)
                  have hCollapse :
                      (AtomSep.ptsTo ea dq0 bs0 -∗
                        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                          [Op.pure (.const .w64 16#64) [],
                           Op.pure (.bin .add .w64) [eaVar + 2, 0],
                           Op.load .w128 0,
                           Op.pure (.const .w64 32#64) [],
                           Op.pure (.bin .add .w64) [eaVar + 5, 0],
                           Op.load .w128 0,
                           Op.pure (.const .w64 48#64) [],
                           Op.pure (.bin .add .w64) [eaVar + 8, 0],
                           Op.load .w128 0,
                           Op.isaRaw ld4Zip1RawId [9, 3],
                           Op.isaRaw ld4Zip2RawId [10, 4],
                           Op.isaRaw ld4Zip1RawId [8, 2],
                           Op.isaRaw ld4Zip2RawId [9, 3]] env1 k) ⊢
                      (AtomSep.ptsTo ea dq0 bs0 -∗
                        arm64V4Arch.emitLeak lm (.memRead (ea + 16#64) .w128) ∗
                        wpLoadBody16 (ea + 16#64) fun bs1 =>
                          arm64V4Arch.emitLeak lm (.memRead (ea + 32#64) .w128) ∗
                          wpLoadBody16 (ea + 32#64) fun bs2 =>
                            arm64V4Arch.emitLeak lm (.memRead (ea + 48#64) .w128) ∗
                            wpLoadBody16 (ea + 48#64) fun bs3 =>
                              k (envOf bs1 bs2 bs3)) := by
                    refine AtomSep.sepImp_mono (AtomSep.Entails.refl _) ?_
                    rw [eval_step_add_ops lm envCtx cfg fs.ab onExit ea 16#64 (eaVar + 1) env1 _ k
                      (by rw [envGet_cons_succ]; exact hEa)]
                    change wpOp arm64V4Arch lm envCtx cfg fs.ab onExit (.load .w128 0) _
                        (fun env' => wpOps arm64V4Arch lm envCtx cfg fs.ab onExit _ env' k) ⊢ _
                    rw [wpOp_load_arm64 lm envCtx cfg fs.ab onExit .w128 0 (ea + 16#64) _ _
                      (envGet_cons_zero _ _)]
                    refine AtomSep.sepConj_mono (AtomSep.Entails.refl _) ?_
                    refine wpLoadBody_mono fun bs1 _ => ?_
                    rw [eval_step_add_ops lm envCtx cfg fs.ab onExit ea 32#64 (eaVar + 4) _ _ k
                      (by simp only [envGet_cons_succ, env1]; exact hEa)]
                    change wpOp arm64V4Arch lm envCtx cfg fs.ab onExit (.load .w128 0) _
                        (fun env' => wpOps arm64V4Arch lm envCtx cfg fs.ab onExit _ env' k) ⊢ _
                    rw [wpOp_load_arm64 lm envCtx cfg fs.ab onExit .w128 0 (ea + 32#64) _ _
                      (envGet_cons_zero _ _)]
                    refine AtomSep.sepConj_mono (AtomSep.Entails.refl _) ?_
                    refine wpLoadBody_mono fun bs2 _ => ?_
                    rw [eval_step_add_ops lm envCtx cfg fs.ab onExit ea 48#64 (eaVar + 7) _ _ k
                      (by simp only [envGet_cons_succ, env1]; exact hEa)]
                    change wpOp arm64V4Arch lm envCtx cfg fs.ab onExit (.load .w128 0) _
                        (fun env' => wpOps arm64V4Arch lm envCtx cfg fs.ab onExit _ env' k) ⊢ _
                    rw [wpOp_load_arm64 lm envCtx cfg fs.ab onExit .w128 0 (ea + 48#64) _ _
                      (envGet_cons_zero _ _)]
                    refine AtomSep.sepConj_mono (AtomSep.Entails.refl _) ?_
                    refine wpLoadBody_mono fun bs3 _ => ?_
                    exact hTailZips bs1 bs2 bs3
                  haveI := sepEffFrag_emitLeak_memRead lm (ea + 16#64) .w128
                  haveI := sepEffFrag_emitLeak_memRead lm (ea + 32#64) .w128
                  haveI := sepEffFrag_emitLeak_memRead lm (ea + 48#64) .w128
                  refine AtomSep.Entails.trans
                    (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ hCollapse)) ?_
                  refine wpAtEffAt_quad_load_or_elim hLen0' ?_
                  refine AtomSep.Entails.trans
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (hQuad.quad_load_wand_extract ea dq0 bs0
                        (fun bs1 bs2 bs3 => k (envOf bs1 bs2 bs3)) hLen0')) ?_
                  refine AtomSep.Entails.trans (by sep_perm :
                    ((((arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
                        arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                        PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                        retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s) ∗
                        arm64V4Arch.emitLeak lm (.memRead ea .w128)) ∗
                      (arm64V4Arch.emitLeak lm (.memRead (ea + 16#64) .w128) ∗
                       arm64V4Arch.emitLeak lm (.memRead (ea + 32#64) .w128) ∗
                       arm64V4Arch.emitLeak lm (.memRead (ea + 48#64) .w128) ∗
                       ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
                       ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
                       ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
                         ⌜bs1.length = 16 ∧ bs2.length = 16 ∧ bs3.length = 16⌝ ∗
                         AtomSep.ptsTo ea dq0 bs0 ∗
                         AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
                         AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
                         AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
                         ((AtomSep.ptsTo ea dq0 bs0 ∗
                           AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
                           AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
                           AtomSep.ptsTo (ea + 48#64) dq3 bs3) -∗
                           k (envOf bs1 bs2 bs3)))) ⊢
                    ((((arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
                        arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                        PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                        retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s) ∗
                      (arm64V4Arch.emitLeak lm (.memRead ea .w128) ∗
                       arm64V4Arch.emitLeak lm (.memRead (ea + 16#64) .w128) ∗
                       arm64V4Arch.emitLeak lm (.memRead (ea + 32#64) .w128) ∗
                       arm64V4Arch.emitLeak lm (.memRead (ea + 48#64) .w128))) ∗
                      (∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
                       ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
                       ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
                         ⌜bs1.length = 16 ∧ bs2.length = 16 ∧ bs3.length = 16⌝ ∗
                         AtomSep.ptsTo ea dq0 bs0 ∗
                         AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
                         AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
                         AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
                         ((AtomSep.ptsTo ea dq0 bs0 ∗
                           AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
                           AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
                           AtomSep.ptsTo (ea + 48#64) dq3 bs3) -∗
                           k (envOf bs1 bs2 bs3))))) ?_
                  refine sepConj_sepExists_elim fun dq1 => ?_
                  refine sepConj_sepExists_elim fun bs1 => ?_
                  refine sepConj_sepExists_elim fun dq2 => ?_
                  refine sepConj_sepExists_elim fun bs2 => ?_
                  refine sepConj_sepExists_elim fun dq3 => ?_
                  refine sepConj_sepExists_elim fun bs3 => ?_
                  refine sepConj_pure_sepConj_elim fun ⟨hLen1, hLen2, hLen3⟩ => ?_
                  let c1 := AtomSep.decodeSimdSizedPure .Q128 bs1 0
                  let c2 := AtomSep.decodeSimdSizedPure .Q128 bs2 0
                  let c3 := AtomSep.decodeSimdSizedPure .Q128 bs3 0
                  let v0 := AtomSep.evalSimdPermuteVal true 3#2 0b011#3 c0 c2
                  let v1 := AtomSep.evalSimdPermuteVal true 3#2 0b111#3 c0 c2
                  let v2 := AtomSep.evalSimdPermuteVal true 3#2 0b011#3 c1 c3
                  let v3 := AtomSep.evalSimdPermuteVal true 3#2 0b111#3 c1 c3
                  let rb0 := AtomSep.MachineRegs.ofState s
                  let rb1 := rb0.writeVReg128 vt v0
                  let rb2 := rb1.writeVReg128 (vt + 1#5) v1
                  let rb3 := rb2.writeVReg128 (vt + 2#5) v2
                  let rb4 := rb3.writeVReg128 (vt + 3#5) v3
                  have hReadAddr : AtomSep.evalMemReadAddr? pc insn rb0 = some (ea, 64) := by
                    simp [AtomSep.evalMemReadAddr?, insn, rb0, ea,
                      AtomSep.MachineRegs.readReg64_ofState, SimdMemSize.ofQ, SimdMemSize.bytes]
                  have hReadFin : AtomSep.evalMemReadFinish? pc insn rb0
                      (bs0 ++ bs1 ++ bs2 ++ bs3) = some (pc + 4#64, rb4) := by
                    rw [evalMemReadFinish?_ld4_2d]
                    dsimp only
                    rw [decodeSimdSizedPure_q128_quad_0 hLen0',
                        decodeSimdSizedPure_q128_quad_1 hLen0' hLen1,
                        decodeSimdSizedPure_q128_quad_2 hLen0' hLen1 hLen2,
                        decodeSimdSizedPure_q128_quad_3 hLen0' hLen1 hLen2,
                        simdDeinterleaveReg_ld4_2d_0,
                        simdDeinterleaveReg_ld4_2d_1,
                        simdDeinterleaveReg_ld4_2d_2,
                        simdDeinterleaveReg_ld4_2d_3]
                  have hEffBase : ∀ s0 : _root_.Arm64.State,
                      s0.status = .Running → s0.pc = pc →
                      AtomSep.MachineRegs.ofState s0 = rb0 →
                      s0.mem.canRead ea 64 = true →
                      _root_.Arm64.instEffectsBase s0 (_root_.Arm64.execInstPure insn s0) insn =
                        [AsmCore.Effect.memRead ea 64] := by
                    intro s0 _ _ hRbEq hCan
                    have hEa0 : s0.readReg64 (.gpr idx) = ea := by
                      rw [← AtomSep.MachineRegs.readReg64_ofState, hRbEq]
                      exact AtomSep.MachineRegs.readReg64_ofState s (.gpr idx)
                    simp [insn, _root_.Arm64.instEffectsBase, _root_.Arm64.checkRegSPAligned,
                      SimdMemSize.ofQ, SimdMemSize.bytes, hEa0, hCan]
                  have hStep := hQuad.step_mem_read_quad_wp (onExit := onExit) (pc := pc)
                    (nextPc := pc + 4#64) (ea := ea) (insn := insn) (s := s) (rb' := rb4)
                    (dq0 := dq0) (dq1 := dq1) (dq2 := dq2) (dq3 := dq3)
                    (bs0 := bs0) (bs1 := bs1) (bs2 := bs2) (bs3 := bs3) (tr := tr)
                    rfl hReadAddr hLen0' hLen1 hLen2 hLen3 hReadFin rfl hEffBase
                  have hStep' : (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
                      arm64DecodedAt pc insn ∗ modeCredits lm 64 ∗
                      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                      AtomSep.ptsTo ea dq0 bs0 ∗
                      AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
                      AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
                      AtomSep.ptsTo (ea + 48#64) dq3 bs3) ⊢
                    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
                      (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb4 s) ∗
                       (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [AsmCore.Effect.pc pc, AsmCore.Effect.memRead ea 64]) ∗
                       AtomSep.ptsTo ea dq0 bs0 ∗
                       AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
                       AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
                       AtomSep.ptsTo (ea + 48#64) dq3 bs3) := by
                    cases lm <;> simpa [modeCredits] using hStep
                  have hCred := emitLeak_memRead_quad_to_credits lm ea (ea + 16#64) (ea + 32#64) (ea + 48#64)
                  refine AtomSep.Entails.trans
                    (AtomSep.sepConj_mono
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hCred)
                      (AtomSep.Entails.refl _)) ?_
                  refine AtomSep.Entails.trans (by sep_perm :
                    ((((arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
                        arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                        PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                        retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s) ∗
                        modeCredits lm 64) ∗
                      (AtomSep.ptsTo ea dq0 bs0 ∗
                       AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
                       AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
                       AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
                       ((AtomSep.ptsTo ea dq0 bs0 ∗
                         AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
                         AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
                         AtomSep.ptsTo (ea + 48#64) dq3 bs3) -∗
                         k (envOf bs1 bs2 bs3)))) ⊢
                    ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
                        modeCredits lm 64 ∗ arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                        AtomSep.ptsTo ea dq0 bs0 ∗
                        AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
                        AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
                        AtomSep.ptsTo (ea + 48#64) dq3 bs3) ∗
                      (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                       retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                       ((AtomSep.ptsTo ea dq0 bs0 ∗
                         AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
                         AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
                         AtomSep.ptsTo (ea + 48#64) dq3 bs3) -∗
                         k (envOf bs1 bs2 bs3))))) ?_
                  refine AtomSep.Entails.trans (AtomSep.sepConj_mono hStep' (AtomSep.Entails.refl _)) ?_
                  refine wpAtEffAt_frame_mono ?_
                  let env' := envOf bs1 bs2 bs3
                  let s' := arm64ApplyRegs rb4 s
                  have hMatchShift : LocMap.EnvMatches Arm64Loc.readLoc lm0 env'
                      (arm64ApplyRegs rb0 s) := by
                    have hShift : LocMap.EnvMatches Arm64Loc.readLoc lm0 env' s := by
                      dsimp only [lm0, env', envOf]
                      exact LocMap.envMatches_shift (vs := [.v128 v3, .v128 v2, .v128 v1, .v128 v0,
                        .v128 c3, .int .w64 (ea + 48#64), .int .w64 48#64,
                        .v128 c2, .int .w64 (ea + 32#64), .int .w64 32#64,
                        .v128 c1, .int .w64 (ea + 16#64), .int .w64 16#64, .v128 c0]) hMatch
                    exact envMatches_ofState_regs hShift
                  have hSp0 : (arm64ApplyRegs rb0 s).sp = fs0.currentSp := by
                    rw [arm64ApplyRegs_sp]; exact hSpEq
                  have hTls0 : (arm64ApplyRegs rb0 s).tpidrEl0 = cfg.tlsBase := by
                    rw [arm64ApplyRegs_tpidr]; exact hTlsEq
                  have hPm0 : PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap (arm64ApplyRegs rb0 s) =
                      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s := by
                    apply preservedMap_interp_congr
                    intro l _
                    rw [arm64ApplyRegs_readLoc, Arm64Loc.readMachineRegs_ofState]
                  have hRet0 : retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState (arm64ApplyRegs rb0 s) =
                      retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s := by
                    apply retAddrRes_congr
                    intro _ _
                    rw [arm64ApplyRegs_readLoc, Arm64Loc.readMachineRegs_ofState]
                  obtain ⟨hM1, hSp1, hTls1, hPm1, hRet1⟩ :=
                    checkVRegWriteUpdate_regs (fs := fs0) (v := v0) hVr0 hMatchShift rfl
                  obtain ⟨hM2, hSp2, hTls2, hPm2, hRet2⟩ :=
                    checkVRegWriteUpdate_regs (fs := fs0) (v := v1) hVr1 hM1 rfl
                  obtain ⟨hM3, hSp3, hTls3, hPm3, hRet3⟩ :=
                    checkVRegWriteUpdate_regs (fs := fs0) (v := v2) hVr2 hM2 rfl
                  obtain ⟨hM4, hSp4, hTls4, hPm4, hRet4⟩ :=
                    checkVRegWriteUpdate_regs (fs := fs0) (v := v3) hVr3 hM3 rfl
                  refine AtomSep.Entails.trans (by sep_perm :
                    ((arm64StateOwnOpt useTpidr s' ∗
                        (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [AsmCore.Effect.pc pc, AsmCore.Effect.memRead ea 64]) ∗
                        AtomSep.ptsTo ea dq0 bs0 ∗
                        AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
                        AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
                        AtomSep.ptsTo (ea + 48#64) dq3 bs3) ∗
                      (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                       retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                       ((AtomSep.ptsTo ea dq0 bs0 ∗
                         AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
                         AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
                         AtomSep.ptsTo (ea + 48#64) dq3 bs3) -∗
                         k env'))) ⊢
                    (arm64StateOwnOpt useTpidr s' ∗
                      (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [AsmCore.Effect.pc pc, AsmCore.Effect.memRead ea 64]) ∗
                      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                      retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                      ((AtomSep.ptsTo ea dq0 bs0 ∗
                        AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
                        AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
                        AtomSep.ptsTo (ea + 48#64) dq3 bs3) ∗
                       ((AtomSep.ptsTo ea dq0 bs0 ∗
                         AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
                         AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
                         AtomSep.ptsTo (ea + 48#64) dq3 bs3) -∗
                         k env')))) ?_
                  refine AtomSep.Entails.trans
                    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                        (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                          (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
                            (AtomSep.sepImp_mp_symm _ _))))) ?_
                  rw [← (hPm4.trans (hPm3.trans (hPm2.trans (hPm1.trans hPm0)))),
                      ← (hRet4.trans (hRet3.trans (hRet2.trans (hRet1.trans hRet0))))]
                  exact l1Post_pack useTpidr lm cfg cc fs { st with locMap := lm4 } k
                    s' env' (tr ++ [AsmCore.Effect.pc pc, AsmCore.Effect.memRead ea 64])
                    hM4 (hSp4.trans (hSp3.trans (hSp2.trans (hSp1.trans hSp0))))
                    (hTls4.trans (hTls3.trans (hTls2.trans (hTls1.trans hTls0))))
        · simp at hChk
  · simp at hChk

private theorem disjoint_ea_off16 (ea off1 off2 : BitVec 64)
    (hlt : off1.toNat + 16 ≤ off2.toNat) (hbnd : off2.toNat ≤ 48) :
    ∀ a : BitVec 64, (a - (ea + off1)).toNat < 16 →
      ¬ (a - (ea + off2)).toNat < 16 := by
  intro a h1 h2
  have hSub : a - (ea + off2) = (a - (ea + off1)) - (off2 - off1) := by bv_omega
  rw [hSub] at h2
  bv_omega

private theorem ptsTo_disjoint_wand_extract_16 (lm : LeakModel)
    {ea1 ea2 : BitVec 64} {dq1 : AtomSep.Dfrac} {bs1 : List (BitVec 8)}
    {Q : AtomSep.Dfrac → List (BitVec 8) → AtomSep.SepProp}
    (hlen1 : bs1.length = 16)
    (hdisj : ∀ a : BitVec 64, (a - ea1).toNat < 16 → ¬ (a - ea2).toNat < 16) :
    (AtomSep.ptsTo ea1 dq1 bs1 ∗
      (AtomSep.ptsTo ea1 dq1 bs1 -∗
        arm64V4Arch.emitLeak lm (.memRead ea2 .w128) ∗
        ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
          ⌜bs2.length = 16⌝ ∗ AtomSep.ptsTo ea2 dq2 bs2 ∗ Q dq2 bs2)) ⊢
    (arm64V4Arch.emitLeak lm (.memRead ea2 .w128) ∗
      ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
        ⌜bs2.length = 16⌝ ∗ AtomSep.ptsTo ea2 dq2 bs2 ∗
        (AtomSep.ptsTo ea1 dq1 bs1 ∗ (AtomSep.ptsTo ea1 dq1 bs1 -∗ Q dq2 bs2))) := by
  haveI := sepEffFrag_emitLeak_memRead lm ea2 .w128
  have hEx := AtomSep.ptsTo_disjoint_wand_extract_exists
    (ea1 := ea1) (ea2 := ea2) (dq1 := dq1) (bs1 := bs1)
    (len2 := 16) (R2 := arm64V4Arch.emitLeak lm (.memRead ea2 .w128)) (Q := Q)
    (by omega) (by decide) (by simpa [hlen1] using hdisj)
  refine AtomSep.Entails.trans hEx ?_
  refine AtomSep.Entails.trans (by sep_perm) (AtomSep.sepConj_mono_right _ ?_)
  rw [AtomSep.sepExists_sepConj_right]; apply AtomSep.sepExists_elim; intro dq2
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ dq2)
  rw [AtomSep.sepExists_sepConj_right]; apply AtomSep.sepExists_elim; intro bs2
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bs2)
  sep_perm

/-- Zero-assumption proof of `Arm64QuadMemHook lm` for both `.erased` and `.traced` modes,
    using `ptsTo_disjoint_wand_extract_exists` and `ReachesEff.step_mem_read_quad_eff`. -/
theorem arm64QuadMemHook_defaultOpt (useTpidr : Bool) (lm : LeakModel) : Arm64QuadMemHookOpt useTpidr lm where
  quad_load_wand_extract ea dq0 bs0 K hlen0 := by
    have hd01 : ∀ a : BitVec 64, (a - ea).toNat < 16 → ¬ (a - (ea + 16#64)).toNat < 16 := by
      simpa using disjoint_ea_off16 ea 0#64 16#64 (by decide) (by decide)
    have hd02 : ∀ a : BitVec 64, (a - ea).toNat < 16 → ¬ (a - (ea + 32#64)).toNat < 16 := by
      simpa using disjoint_ea_off16 ea 0#64 32#64 (by decide) (by decide)
    have hd03 : ∀ a : BitVec 64, (a - ea).toNat < 16 → ¬ (a - (ea + 48#64)).toNat < 16 := by
      simpa using disjoint_ea_off16 ea 0#64 48#64 (by decide) (by decide)
    have hd12 : ∀ a : BitVec 64, (a - (ea + 16#64)).toNat < 16 →
        ¬ (a - (ea + 32#64)).toNat < 16 :=
      disjoint_ea_off16 ea 16#64 32#64 (by decide) (by decide)
    have hd13 : ∀ a : BitVec 64, (a - (ea + 16#64)).toNat < 16 →
        ¬ (a - (ea + 48#64)).toNat < 16 :=
      disjoint_ea_off16 ea 16#64 48#64 (by decide) (by decide)
    have hd23 : ∀ a : BitVec 64, (a - (ea + 32#64)).toNat < 16 →
        ¬ (a - (ea + 48#64)).toNat < 16 :=
      disjoint_ea_off16 ea 32#64 48#64 (by decide) (by decide)
    -- Inner pass 1: extract P3 from under P2; then extract P2 and P3 from under P1.
    have hInner1 :
        (AtomSep.ptsTo ea dq0 bs0 -∗
          arm64V4Arch.emitLeak lm (.memRead (ea + 16#64) .w128) ∗
          ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
            ⌜bs1.length = 16⌝ ∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
            (AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
              arm64V4Arch.emitLeak lm (.memRead (ea + 32#64) .w128) ∗
              ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
                ⌜bs2.length = 16⌝ ∗ AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
                (AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗
                  arm64V4Arch.emitLeak lm (.memRead (ea + 48#64) .w128) ∗
                  ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
                    ⌜bs3.length = 16⌝ ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
                    (AtomSep.ptsTo (ea + 48#64) dq3 bs3 -∗ K bs1 bs2 bs3)))) ⊢
        (AtomSep.ptsTo ea dq0 bs0 -∗
          arm64V4Arch.emitLeak lm (.memRead (ea + 16#64) .w128) ∗
          ∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
            ⌜bs1.length = 16⌝ ∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
            (arm64V4Arch.emitLeak lm (.memRead (ea + 32#64) .w128) ∗
              ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
                ⌜bs2.length = 16⌝ ∗ AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
                (arm64V4Arch.emitLeak lm (.memRead (ea + 48#64) .w128) ∗
                  ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
                    ⌜bs3.length = 16⌝ ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
                    (AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
                      AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗
                      AtomSep.ptsTo (ea + 48#64) dq3 bs3 -∗ K bs1 bs2 bs3)))) := by
      refine AtomSep.sepImp_mono (AtomSep.Entails.refl _) (AtomSep.sepConj_mono_right _ ?_)
      refine AtomSep.sepExists_mono fun dq1 => AtomSep.sepExists_mono fun bs1 => ?_
      refine AtomSep.pure_sepConj_elim_left fun hlen1 => ?_
      refine AtomSep.pure_sepConj_intro_left hlen1 ?_
      -- Step 1a: inside P1 -∗ ..., extract P3 from under P2.
      have hStep23 :
          (AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
            arm64V4Arch.emitLeak lm (.memRead (ea + 32#64) .w128) ∗
            ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
              ⌜bs2.length = 16⌝ ∗ AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
              (AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗
                arm64V4Arch.emitLeak lm (.memRead (ea + 48#64) .w128) ∗
                ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
                  ⌜bs3.length = 16⌝ ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
                  (AtomSep.ptsTo (ea + 48#64) dq3 bs3 -∗ K bs1 bs2 bs3))) ⊢
          (AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
            arm64V4Arch.emitLeak lm (.memRead (ea + 32#64) .w128) ∗
            ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
              ⌜bs2.length = 16⌝ ∗ AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
              (arm64V4Arch.emitLeak lm (.memRead (ea + 48#64) .w128) ∗
                ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
                  ⌜bs3.length = 16⌝ ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
                  (AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗
                    AtomSep.ptsTo (ea + 48#64) dq3 bs3 -∗ K bs1 bs2 bs3))) := by
        refine AtomSep.sepImp_mono (AtomSep.Entails.refl _) (AtomSep.sepConj_mono_right _ ?_)
        refine AtomSep.sepExists_mono fun dq2 => AtomSep.sepExists_mono fun bs2 => ?_
        refine AtomSep.pure_sepConj_elim_left fun hlen2 => ?_
        refine AtomSep.pure_sepConj_intro_left hlen2 ?_
        haveI := sepEffFrag_emitLeak_memRead lm (ea + 48#64) .w128
        exact AtomSep.ptsTo_disjoint_wand_extract_exists
          (ea1 := ea + 32#64) (ea2 := ea + 48#64) (dq1 := dq2) (bs1 := bs2)
          (len2 := 16) (R2 := arm64V4Arch.emitLeak lm (.memRead (ea + 48#64) .w128))
          (Q := fun dq3 bs3 => AtomSep.ptsTo (ea + 48#64) dq3 bs3 -∗ K bs1 bs2 bs3)
          (by omega) (by decide) (by simpa [hlen2] using hd23)
      -- Step 1b: extract P2 from under P1, then P3 from under P1.
      refine AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ hStep23) ?_
      refine AtomSep.Entails.trans (ptsTo_disjoint_wand_extract_16 lm hlen1 hd12) ?_
      refine AtomSep.Entails.trans
        (AtomSep.sepConj_mono_right _ (AtomSep.sepExists_mono fun dq2 => AtomSep.sepExists_mono fun bs2 =>
          AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (by
            haveI := sepEffFrag_emitLeak_memRead lm (ea + 48#64) .w128
            exact AtomSep.ptsTo_disjoint_wand_extract_exists
              (ea1 := ea + 16#64) (ea2 := ea + 48#64) (dq1 := dq1) (bs1 := bs1)
              (len2 := 16) (R2 := arm64V4Arch.emitLeak lm (.memRead (ea + 48#64) .w128))
              (Q := fun dq3 bs3 =>
                AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗
                AtomSep.ptsTo (ea + 48#64) dq3 bs3 -∗ K bs1 bs2 bs3)
              (by omega) (by decide) (by simpa [hlen1] using hd13))))) ?_
      rw [AtomSep.sepExists_sepConj_right]; apply AtomSep.sepExists_elim; intro dq2
      rw [AtomSep.sepExists_sepConj_right]; apply AtomSep.sepExists_elim; intro bs2
      refine AtomSep.Entails.trans
        (by sep_perm :
          (arm64V4Arch.emitLeak lm (.memRead (ea + 32#64) .w128) ∗
            ⌜bs2.length = 16⌝ ∗ AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
            AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
            arm64V4Arch.emitLeak lm (.memRead (ea + 48#64) .w128) ∗
            ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
              ⌜bs3.length = 16⌝ ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
              (AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
                AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗
                AtomSep.ptsTo (ea + 48#64) dq3 bs3 -∗ K bs1 bs2 bs3)) ⊢
          (AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
            arm64V4Arch.emitLeak lm (.memRead (ea + 32#64) .w128) ∗
            (⌜bs2.length = 16⌝ ∗ AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
              arm64V4Arch.emitLeak lm (.memRead (ea + 48#64) .w128) ∗
              ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
                ⌜bs3.length = 16⌝ ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
                (AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
                  AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗
                  AtomSep.ptsTo (ea + 48#64) dq3 bs3 -∗ K bs1 bs2 bs3)))) ?_
      refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_)
      refine AtomSep.Entails.trans ?_
        (AtomSep.sepExists_intro (fun dq2 => ∃ₛ bs2 : List (BitVec 8),
          ⌜bs2.length = 16⌝ ∗ AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
            arm64V4Arch.emitLeak lm (.memRead (ea + 48#64) .w128) ∗
            ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
              ⌜bs3.length = 16⌝ ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
              (AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
                AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗
                AtomSep.ptsTo (ea + 48#64) dq3 bs3 -∗ K bs1 bs2 bs3)) dq2)
      exact AtomSep.sepExists_intro (fun bs2 =>
        ⌜bs2.length = 16⌝ ∗ AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
          arm64V4Arch.emitLeak lm (.memRead (ea + 48#64) .w128) ∗
          ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
            ⌜bs3.length = 16⌝ ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
            (AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
              AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗
              AtomSep.ptsTo (ea + 48#64) dq3 bs3 -∗ K bs1 bs2 bs3)) bs2
    -- Outer pass: extract P1, P2, P3 from under P0.
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ hInner1) ?_
    refine AtomSep.Entails.trans (ptsTo_disjoint_wand_extract_16 lm hlen0 hd01) ?_
    refine AtomSep.sepConj_mono_right _ ?_
    apply AtomSep.sepExists_elim; intro dq1
    apply AtomSep.sepExists_elim; intro bs1
    refine AtomSep.pure_sepConj_elim_left fun hlen1 => ?_
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono_right _ (ptsTo_disjoint_wand_extract_16 lm hlen0 hd02)) ?_
    refine AtomSep.Entails.trans
      (by sep_perm :
        (AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
          arm64V4Arch.emitLeak lm (.memRead (ea + 32#64) .w128) ∗
          ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
            ⌜bs2.length = 16⌝ ∗ AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
            (AtomSep.ptsTo ea dq0 bs0 ∗
              (AtomSep.ptsTo ea dq0 bs0 -∗
                arm64V4Arch.emitLeak lm (.memRead (ea + 48#64) .w128) ∗
                ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
                  ⌜bs3.length = 16⌝ ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
                  (AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
                    AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗
                    AtomSep.ptsTo (ea + 48#64) dq3 bs3 -∗ K bs1 bs2 bs3)))) ⊢
        (arm64V4Arch.emitLeak lm (.memRead (ea + 32#64) .w128) ∗
          AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
          ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
            ⌜bs2.length = 16⌝ ∗ AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
            (AtomSep.ptsTo ea dq0 bs0 ∗
              (AtomSep.ptsTo ea dq0 bs0 -∗
                arm64V4Arch.emitLeak lm (.memRead (ea + 48#64) .w128) ∗
                ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
                  ⌜bs3.length = 16⌝ ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
                  (AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
                    AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗
                    AtomSep.ptsTo (ea + 48#64) dq3 bs3 -∗ K bs1 bs2 bs3)))))
      (AtomSep.sepConj_mono_right _ ?_)
    rw [AtomSep.sepExists_sepConj_right]; apply AtomSep.sepExists_elim; intro dq2
    rw [AtomSep.sepExists_sepConj_right]; apply AtomSep.sepExists_elim; intro bs2
    refine AtomSep.Entails.trans
      (by sep_perm :
        (AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
          ⌜bs2.length = 16⌝ ∗ AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
          AtomSep.ptsTo ea dq0 bs0 ∗
          (AtomSep.ptsTo ea dq0 bs0 -∗
            arm64V4Arch.emitLeak lm (.memRead (ea + 48#64) .w128) ∗
            ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
              ⌜bs3.length = 16⌝ ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
              (AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
                AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗
                AtomSep.ptsTo (ea + 48#64) dq3 bs3 -∗ K bs1 bs2 bs3))) ⊢
        (⌜bs2.length = 16⌝ ∗
          AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗ AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
          (AtomSep.ptsTo ea dq0 bs0 ∗
            (AtomSep.ptsTo ea dq0 bs0 -∗
              arm64V4Arch.emitLeak lm (.memRead (ea + 48#64) .w128) ∗
              ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
                ⌜bs3.length = 16⌝ ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
                (AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
                  AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗
                  AtomSep.ptsTo (ea + 48#64) dq3 bs3 -∗ K bs1 bs2 bs3)))))
      (AtomSep.pure_sepConj_elim_left fun hlen2 => ?_)
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (ptsTo_disjoint_wand_extract_16 lm hlen0 hd03))) ?_
    refine AtomSep.Entails.trans
      (by sep_perm :
        (AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗ AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
          arm64V4Arch.emitLeak lm (.memRead (ea + 48#64) .w128) ∗
          ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
            ⌜bs3.length = 16⌝ ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
            AtomSep.ptsTo ea dq0 bs0 ∗
            (AtomSep.ptsTo ea dq0 bs0 -∗
              AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
              AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗
              AtomSep.ptsTo (ea + 48#64) dq3 bs3 -∗ K bs1 bs2 bs3)) ⊢
        (arm64V4Arch.emitLeak lm (.memRead (ea + 48#64) .w128) ∗
          (AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗ AtomSep.ptsTo (ea + 32#64) dq2 bs2) ∗
          ∃ₛ dq3 : AtomSep.Dfrac, ∃ₛ bs3 : List (BitVec 8),
            ⌜bs3.length = 16⌝ ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
            AtomSep.ptsTo ea dq0 bs0 ∗
            (AtomSep.ptsTo ea dq0 bs0 -∗
              AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
              AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗
              AtomSep.ptsTo (ea + 48#64) dq3 bs3 -∗ K bs1 bs2 bs3)))
      (AtomSep.sepConj_mono_right _ ?_)
    rw [AtomSep.sepExists_sepConj_right]; apply AtomSep.sepExists_elim; intro dq3
    rw [AtomSep.sepExists_sepConj_right]; apply AtomSep.sepExists_elim; intro bs3
    refine AtomSep.Entails.trans
      (by sep_perm :
        ((AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗ AtomSep.ptsTo (ea + 32#64) dq2 bs2) ∗
          ⌜bs3.length = 16⌝ ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
          AtomSep.ptsTo ea dq0 bs0 ∗
          (AtomSep.ptsTo ea dq0 bs0 -∗
            AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
            AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗
            AtomSep.ptsTo (ea + 48#64) dq3 bs3 -∗ K bs1 bs2 bs3)) ⊢
        (⌜bs3.length = 16⌝ ∗
          AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗ AtomSep.ptsTo ea dq0 bs0 ∗
          (AtomSep.ptsTo ea dq0 bs0 -∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
            AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 -∗
            K bs1 bs2 bs3) ∗
          AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗ AtomSep.ptsTo (ea + 32#64) dq2 bs2))
      (AtomSep.pure_sepConj_elim_left fun hlen3 => ?_)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ dq1)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bs1)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ dq2)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bs2)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ dq3)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bs3)
    refine AtomSep.pure_sepConj_intro_left ⟨hlen1, hlen2, hlen3⟩ ?_
    refine AtomSep.Entails.trans
      (by sep_perm :
        (AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗ AtomSep.ptsTo ea dq0 bs0 ∗
          (AtomSep.ptsTo ea dq0 bs0 -∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
            AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 -∗
            K bs1 bs2 bs3) ∗
          AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗ AtomSep.ptsTo (ea + 32#64) dq2 bs2) ⊢
        (AtomSep.ptsTo ea dq0 bs0 ∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
          AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
          (AtomSep.ptsTo ea dq0 bs0 -∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
            AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 -∗
            K bs1 bs2 bs3)))
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
        (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_))))
    refine AtomSep.sepImp_intro ?_
    refine AtomSep.Entails.trans
      (by sep_perm :
        ((AtomSep.ptsTo ea dq0 bs0 -∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
            AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 -∗
            K bs1 bs2 bs3) ∗
          (AtomSep.ptsTo ea dq0 bs0 ∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
            AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3)) ⊢
        (((((AtomSep.ptsTo ea dq0 bs0 -∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 -∗
              AtomSep.ptsTo (ea + 32#64) dq2 bs2 -∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 -∗
              K bs1 bs2 bs3) ∗
            AtomSep.ptsTo ea dq0 bs0) ∗
            AtomSep.ptsTo (ea + 16#64) dq1 bs1) ∗
            AtomSep.ptsTo (ea + 32#64) dq2 bs2) ∗
            AtomSep.ptsTo (ea + 48#64) dq3 bs3)) ?_
    exact AtomSep.Entails.trans
      (AtomSep.sepConj_mono_left _
        (AtomSep.Entails.trans
          (AtomSep.sepConj_mono_left _
            (AtomSep.Entails.trans
              (AtomSep.sepConj_mono_left _ (AtomSep.sepImp_mp _ _))
              (AtomSep.sepImp_mp _ _)))
          (AtomSep.sepImp_mp _ _)))
      (AtomSep.sepImp_mp _ _)
  step_mem_read_quad_wp {onExit pc nextPc ea insn s rb' dq0 dq1 dq2 dq3 bs0 bs1 bs2 bs3 tr}
      hSp hAddr hLen0 hLen1 hLen2 hLen3 hFin hDit hEffBase := by
    have hLenAll : (bs0 ++ bs1 ++ bs2 ++ bs3).length = 64 := by
      simp [List.length_append, hLen0, hLen1, hLen2, hLen3]
    have hNotSvc : insn ≠ .system false 0#16 := by
      intro h; subst h; simp [AtomSep.evalMemReadAddr?] at hAddr
    have hEvalCore := AtomSep.evalMemRead_sound hSp hAddr hLenAll hFin
    have hDitPres : ∀ s0 : _root_.Arm64.State,
        s0.pc = pc → AtomSep.MachineRegs.ofState s0 = AtomSep.MachineRegs.ofState s →
        s0.mem.canRead ea (bs0 ++ bs1 ++ bs2 ++ bs3).length = true →
        (∀ (i : Nat) (hi : i < (bs0 ++ bs1 ++ bs2 ++ bs3).length),
          s0.mem.read8 (ea + BitVec.ofNat 64 i) = (bs0 ++ bs1 ++ bs2 ++ bs3)[i]'hi) →
        (_root_.Arm64.execInstPure insn s0).dit = s0.dit := by
      intro s0 hpc0 hrb0 hcan0 hr80
      rw [AtomSep.evalMemRead_evalInst_eq hpc0 hrb0 hSp hAddr hLenAll hFin hcan0 hr80]
      rfl
    cases lm with
    | erased =>
      simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt,
        arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased,
        arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
      refine AtomSep.Entails.trans
        (by sep_perm :
          ((AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.syscallTraceIgnored ∗
              AtomSep.memCreditsUnbounded) ∗ AtomSep.emp ∗
            (∃ₛ word, ⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some insn ∧
                (insn = .system false 0#16 → word = AtomSep.svc0InstrWord)⌝ ∗
              AtomSep.codeAt pc (AsmCore.leBytes32 word)) ∗
            AtomSep.emp ∗ (AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗
              arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗ AtomSep.emp ∗
            AtomSep.ptsTo ea dq0 bs0 ∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
            AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3) ⊢
          ((∃ₛ word, ⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some insn ∧
              (insn = .system false 0#16 → word = AtomSep.svc0InstrWord)⌝ ∗
            AtomSep.codeAt pc (AsmCore.leBytes32 word)) ∗
            AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memCreditsUnbounded ∗
            AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗
            AtomSep.ptsTo ea dq0 bs0 ∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
            AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
            arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗ AtomSep.syscallTraceIgnored)) ?_
      rw [AtomSep.sepExists_sepConj_left]; apply AtomSep.sepExists_elim; intro word
      rw [AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hAl, hDec, _⟩ => ?_
      let Pdelta : List (AsmCore.Effect RegWidth) → Prop := fun d =>
        d = [AsmCore.Effect.pc pc, AsmCore.Effect.memRead ea 64] ∨
        ∃ vs, d = [AsmCore.Effect.pc pc, AsmCore.Effect.memRead ea 64, AsmCore.Effect.nonDit vs]
      have hEff : AtomSep.EffStep Pdelta (fun _ => True) id
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memCredits 64)
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memSpent 64) :=
        AtomSep.EffStep.mem_spend
          (fun d hd => by rcases hd with rfl | ⟨vs, rfl⟩ <;> rfl)
          (fun d hd => by rcases hd with rfl | ⟨vs, rfl⟩ <;> rfl)
      have hStepRaw := AtomSep.ReachesEff.step_mem_read_quad_eff (onExit := onExit)
        (pc := pc) (nextPc := nextPc) (ea := ea) (word := word) (inst := insn)
        (rb := AtomSep.MachineRegs.ofState s) (rb' := rb')
        (dq0 := dq0) (dq1 := dq1) (dq2 := dq2) (dq3 := dq3)
        (bs0 := bs0) (bs1 := bs1) (bs2 := bs2) (bs3 := bs3)
        hAl hDec hEff (fun s0 hrun hpc0 hrb0 _ hcan0 hrbts0 hr80 => by
          obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
            hsa', hsas', hsm', hsp', hexcl'⟩ := hEvalCore s0 hrun hpc0 hrb0 hcan0 hrbts0 hr80
          have hBase := hEffBase s0 hrun hpc0 hrb0 (hLenAll ▸ hcan0)
          have hPdelta : Pdelta (AsmCore.Effect.pc pc :: _root_.Arm64.instEffects s0
              (_root_.Arm64.execInstPure insn s0) insn) := by
            simp only [_root_.Arm64.instEffects, hBase]
            split
            · exact Or.inl rfl
            · split
              · exact Or.inl rfl
              · exact Or.inr ⟨_, rfl⟩
          exact ⟨hst', hpc', hrb', hPdelta, hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
            hsa', hsas', hsm', hsp', hexcl', hDitPres s0 hpc0 hrb0 hcan0 hr80⟩) hNotSvc
      have hStep : AtomSep.ReachesEff onExit pc
          (AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
            (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memCredits 64) ∗
            (AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗
              AtomSep.ptsTo ea dq0 bs0 ∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
              AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3))
          (fun pc' => ⌜pc' = nextPc⌝ ∗
            ((AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memSpent 64) ∗
              (AtomSep.regsOwn rb' ∗
                AtomSep.ptsTo ea dq0 bs0 ∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
                AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3))) := by
        simpa [hLen0, hLen1, hLen2] using hStepRaw
      refine AtomSep.Entails.trans
        (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
          (AtomSep.sepConj_mono_left _ (AtomSep.memCreditsUnbounded_mint 64))))) ?_
      refine AtomSep.Entails.trans (by sep_perm)
        (arm64_wpAtEffAt_of_reachesEffAt_local
          (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗ AtomSep.syscallTraceIgnored) hStep ?_)
      refine AtomSep.Entails.trans
        (by sep_perm :
          (((AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memSpent 64) ∗
            (AtomSep.regsOwn rb' ∗ AtomSep.ptsTo ea dq0 bs0 ∗
              AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗ AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
              AtomSep.ptsTo (ea + 48#64) dq3 bs3)) ∗
            (arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗ AtomSep.syscallTraceIgnored)) ⊢
          (((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗ AtomSep.emp ∗
              AtomSep.ptsTo ea dq0 bs0 ∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
              AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3) ∗
            (AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗
              AtomSep.memSpent 64 ∗ AtomSep.syscallTraceIgnored)))
        (AtomSep.sepConj_elim_left _ _)
    | traced =>
      simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt, arm64LeakInv,
        arm64L0MachineOpt_ditCtx_traced, arm64L0MachineOpt_leakRes_traced,
        arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
      refine AtomSep.Entails.trans
        (by sep_perm :
          (AtomSep.effectsIgnored ∗ AtomSep.ditOwn .discarded true ∗
            (∃ₛ word, ⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some insn ∧
                (insn = .system false 0#16 → word = AtomSep.svc0InstrWord)⌝ ∗
              AtomSep.codeAt pc (AsmCore.leBytes32 word)) ∗
            AtomSep.memCredits 64 ∗
            (AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗
              arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
            (AtomSep.ctTraceOwn tr ∗ ⌜AsmCore.ctTrace? tr = some tr⌝) ∗
            AtomSep.ptsTo ea dq0 bs0 ∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
            AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3) ⊢
          ((∃ₛ word, ⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some insn ∧
              (insn = .system false 0#16 → word = AtomSep.svc0InstrWord)⌝ ∗
            AtomSep.codeAt pc (AsmCore.leBytes32 word)) ∗
            ⌜AsmCore.ctTrace? tr = some tr⌝ ∗
            AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗
            AtomSep.ditOwn .discarded true ∗ AtomSep.memCredits 64 ∗
            AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗
            AtomSep.ptsTo ea dq0 bs0 ∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
            AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
            arm64TpidrOwnOpt useTpidr s.tpidrEl0)) ?_
      rw [AtomSep.sepExists_sepConj_left]; apply AtomSep.sepExists_elim; intro word
      rw [AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hAl, hDec, _⟩ => ?_
      refine AtomSep.Entails.trans (by sep_perm :
        (AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
          ⌜AsmCore.ctTrace? tr = some tr⌝ ∗
          AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗
          AtomSep.ditOwn .discarded true ∗ AtomSep.memCredits 64 ∗
          AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗
          AtomSep.ptsTo ea dq0 bs0 ∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
          AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
          arm64TpidrOwnOpt useTpidr s.tpidrEl0) ⊢
        (⌜AsmCore.ctTrace? tr = some tr⌝ ∗
          AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
          AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗
          AtomSep.ditOwn .discarded true ∗ AtomSep.memCredits 64 ∗
          AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗
          AtomSep.ptsTo ea dq0 bs0 ∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
          AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3 ∗
          arm64TpidrOwnOpt useTpidr s.tpidrEl0))
        (AtomSep.pure_sepConj_elim_left fun hTr => ?_)
      let effDelta : List (AsmCore.Effect RegWidth) :=
        [AsmCore.Effect.pc pc, AsmCore.Effect.memRead ea 64]
      have hEff : AtomSep.EffStep (fun d => d = effDelta) (fun d => d = true) id
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗
            AtomSep.ditOwn .discarded true ∗ AtomSep.memCredits 64)
          (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ effDelta) ∗
            AtomSep.ditOwn .discarded true ∗ AtomSep.memSpent 64) :=
        AtomSep.EffStep.ct_spend
          (fun d hd => by subst hd; rfl)
          (fun d hd => by subst hd; rfl)
          (fun d hd => by subst hd; rfl)
      have hStepRaw := AtomSep.ReachesEff.step_mem_read_quad_eff (onExit := onExit)
        (pc := pc) (nextPc := nextPc) (ea := ea) (word := word) (inst := insn)
        (rb := AtomSep.MachineRegs.ofState s) (rb' := rb')
        (dq0 := dq0) (dq1 := dq1) (dq2 := dq2) (dq3 := dq3)
        (bs0 := bs0) (bs1 := bs1) (bs2 := bs2) (bs3 := bs3)
        hAl hDec hEff (fun s0 hrun hpc0 hrb0 hdit0 hcan0 hrbts0 hr80 => by
          obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
            hsa', hsas', hsm', hsp', hexcl'⟩ := hEvalCore s0 hrun hpc0 hrb0 hcan0 hrbts0 hr80
          have hBase := hEffBase s0 hrun hpc0 hrb0 (hLenAll ▸ hcan0)
          have hPdelta : AsmCore.Effect.pc pc :: _root_.Arm64.instEffects s0
              (_root_.Arm64.execInstPure insn s0) insn = effDelta := by
            simp [_root_.Arm64.instEffects, hdit0, hDit, hBase, effDelta]
          exact ⟨hst', hpc', hrb', hPdelta, hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
            hsa', hsas', hsm', hsp', hexcl', hDitPres s0 hpc0 hrb0 hcan0 hr80⟩) hNotSvc
      have hStep : AtomSep.ReachesEff onExit pc
          (AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
            (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗
              AtomSep.ditOwn .discarded true ∗ AtomSep.memCredits 64) ∗
            (AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗
              AtomSep.ptsTo ea dq0 bs0 ∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
              AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3))
          (fun pc' => ⌜pc' = nextPc⌝ ∗
            ((AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ effDelta) ∗
              AtomSep.ditOwn .discarded true ∗ AtomSep.memSpent 64) ∗
              (AtomSep.regsOwn rb' ∗
                AtomSep.ptsTo ea dq0 bs0 ∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
                AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3))) := by
        simpa [hLen0, hLen1, hLen2] using hStepRaw
      refine AtomSep.Entails.trans (by sep_perm)
        (arm64_wpAtEffAt_of_reachesEffAt_local (useTpidr := useTpidr) (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hStep ?_)
      have hTrPost : AsmCore.ctTrace? (tr ++ effDelta) = some (tr ++ effDelta) :=
        AtomSep.Effects.ctTrace?_append_some hTr (rfl : AsmCore.ctTrace? effDelta = some effDelta)
      refine AtomSep.Entails.trans
        (by sep_perm :
          (((AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ effDelta) ∗
              AtomSep.ditOwn .discarded true ∗ AtomSep.memSpent 64) ∗
            (AtomSep.regsOwn rb' ∗ AtomSep.ptsTo ea dq0 bs0 ∗
              AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗ AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗
              AtomSep.ptsTo (ea + 48#64) dq3 bs3)) ∗
            arm64TpidrOwnOpt useTpidr s.tpidrEl0) ⊢
          (((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
              AtomSep.ctTraceOwn (tr ++ effDelta) ∗
              AtomSep.ptsTo ea dq0 bs0 ∗ AtomSep.ptsTo (ea + 16#64) dq1 bs1 ∗
              AtomSep.ptsTo (ea + 32#64) dq2 bs2 ∗ AtomSep.ptsTo (ea + 48#64) dq3 bs3) ∗
            (AtomSep.effectsIgnored ∗ AtomSep.ditOwn .discarded true ∗ AtomSep.memSpent 64)))
        (AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _)
          (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _
            (AtomSep.pure_sepConj_intro_right hTrPost (AtomSep.Entails.refl _)))))

/-- Zero-hook `L0 → L1` soundness for `LD4 {Vt..Vt+3}.2D, [Rn]` (`checkSimdLd4Insn`). -/
theorem checkSimdLd4Insn_soundOpt (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64)
    (isLoad q : Bool) (size : BitVec 2) (selem : Nat) (rn : Reg) (postIdx : Bool)
    (rm vt : VReg) (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkSimdLd4Insn cc isLoad q size selem rn postIdx vt st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64)
      (.simdLdStMulti isLoad q size selem rn postIdx rm vt) st st' ops :=
  checkSimdLd4Insn_sound_withHookOpt useTpidr lm ctx cc pc isLoad q size selem rn postIdx rm vt st st' ops
    (arm64QuadMemHook_defaultOpt useTpidr lm) hChk

/-- Specialization of `checkSimdLd4Insn_sound_withHookOpt` to `arm64L0Machine` (`useTpidr = true`). -/
theorem checkSimdLd4Insn_sound_withHook (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64)
    (isLoad q : Bool) (size : BitVec 2) (selem : Nat) (rn : Reg) (postIdx : Bool)
    (rm vt : VReg) (st st' : Arm64StepState) (ops : List Op)
    (hQuad : Arm64QuadMemHook lm)
    (hChk : checkSimdLd4Insn cc isLoad q size selem rn postIdx vt st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64)
      (.simdLdStMulti isLoad q size selem rn postIdx rm vt) st st' ops :=
  checkSimdLd4Insn_sound_withHookOpt true lm ctx cc pc isLoad q size selem rn postIdx rm vt st st' ops hQuad hChk

/-- Specialization of `arm64QuadMemHook_defaultOpt` to `arm64L0Machine` (`useTpidr = true`). -/
theorem arm64QuadMemHook_default (lm : LeakModel) : Arm64QuadMemHook lm :=
  arm64QuadMemHook_defaultOpt true lm

/-- Zero-hook `L0 → L1` soundness for `LD4 {Vt..Vt+3}.2D, [Rn]` (`checkSimdLd4Insn`). -/
theorem checkSimdLd4Insn_sound (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64)
    (isLoad q : Bool) (size : BitVec 2) (selem : Nat) (rn : Reg) (postIdx : Bool)
    (rm vt : VReg) (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkSimdLd4Insn cc isLoad q size selem rn postIdx vt st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64)
      (.simdLdStMulti isLoad q size selem rn postIdx rm vt) st st' ops :=
  checkSimdLd4Insn_soundOpt true lm ctx cc pc isLoad q size selem rn postIdx rm vt st st' ops hChk

/-- Unified `L0 → L1` soundness dispatcher for `checkArm64SimdMemInsn` covering
    `LDR`/`STR`/`LDP`/`STP` SIMD across all widths and `LD4 {Vt..Vt+3}.2D, [Rn]` in both
    `.erased` and `.traced` modes (hook-parameterized for pair instructions). -/
theorem checkArm64SimdMemInsn_sound_withHook (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (ops : List Op)
    (hBitcast : Arm64SimdBitcastOk) (hPair : Arm64PairMemHook lm)
    (hChk : checkArm64SimdMemInsn lm cc insn st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) insn st st' ops := by
  cases insn with
  | ldrSimd sz vt addr =>
    exact checkLdrSimdInsn_sound lm ctx cc pc sz vt addr st st' ops hBitcast hChk
  | strSimd sz vt addr =>
    exact checkStrSimdInsn_sound lm ctx cc pc sz vt addr st st' ops hBitcast hChk
  | ldpSimd sz vt1 vt2 addr =>
    exact checkLdpSimdInsn_sound_withHook lm ctx cc pc sz vt1 vt2 addr st st' ops hBitcast hPair hChk
  | stpSimd sz vt1 vt2 addr =>
    exact checkStpSimdInsn_sound_withHook lm ctx cc pc sz vt1 vt2 addr st st' ops hBitcast hPair hChk
  | simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    simp only [checkArm64SimdMemInsn] at hChk
    cases h4 : checkSimdLd4Insn cc isLoad q size selem rn postIdx vt st ops with
    | some st1 =>
      simp only [h4, Option.some.injEq] at hChk; subst hChk
      exact checkSimdLd4Insn_sound lm ctx cc pc isLoad q size selem rn postIdx rm vt st st1 ops h4
    | none =>
      simp only [h4] at hChk
      exact checkSimdLdStMultiGenInsn_soundOpt true lm ctx cc pc isLoad q size selem rn postIdx rm vt st st' ops hChk
  | simdLd1r q size rn postIdx rm vt =>
    exact checkSimdLd1rInsn_soundOpt true lm ctx cc pc q size rn postIdx rm vt st st' ops hChk
  | simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    exact checkSimdLdSt1SingleInsn_soundOpt true lm ctx cc pc isLoad q postIdx rm opcode sBit size rn vt st st' ops hChk
  | st1SinglePost q rm opcode sBit size rn vt =>
    exact checkSt1SinglePostInsn_soundOpt true lm ctx cc pc q rm opcode sBit size rn vt st st' ops hChk
  | simdLdSt1Multi isLoad q size nregs rn postIdx rm vt =>
    exact checkSimdLdSt1MultiInsn_soundOpt true lm ctx cc pc isLoad q size nregs rn postIdx rm vt st st' ops hChk
  | _ => simp [checkArm64SimdMemInsn] at hChk

/-- Parameterized zero-hook unified `L0 → L1` soundness dispatcher for `checkArm64SimdMemInsn`
    over `arm64L0MachineOpt useTpidr` covering `LDR`/`STR`/`LDP`/`STP` SIMD and AdvSIMD
    structure memory instructions. -/
theorem checkArm64SimdMemInsn_soundOpt (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (ops : List Op)
    (hBitcast : Arm64SimdBitcastOk)
    (hChk : checkArm64SimdMemInsn lm cc insn st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) insn st st' ops := by
  cases insn with
  | ldrSimd sz vt addr =>
    exact checkLdrSimdInsn_soundOpt useTpidr lm ctx cc pc sz vt addr st st' ops hBitcast hChk
  | strSimd sz vt addr =>
    exact checkStrSimdInsn_soundOpt useTpidr lm ctx cc pc sz vt addr st st' ops hBitcast hChk
  | ldpSimd sz vt1 vt2 addr =>
    exact checkLdpSimdInsn_soundOpt useTpidr lm ctx cc pc sz vt1 vt2 addr st st' ops hBitcast hChk
  | stpSimd sz vt1 vt2 addr =>
    exact checkStpSimdInsn_soundOpt useTpidr lm ctx cc pc sz vt1 vt2 addr st st' ops hBitcast hChk
  | simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    simp only [checkArm64SimdMemInsn] at hChk
    cases h4 : checkSimdLd4Insn cc isLoad q size selem rn postIdx vt st ops with
    | some st1 =>
      simp only [h4, Option.some.injEq] at hChk; subst hChk
      exact checkSimdLd4Insn_soundOpt useTpidr lm ctx cc pc isLoad q size selem rn postIdx rm vt st st1 ops h4
    | none =>
      simp only [h4] at hChk
      exact checkSimdLdStMultiGenInsn_soundOpt useTpidr lm ctx cc pc isLoad q size selem rn postIdx rm vt st st' ops hChk
  | simdLd1r q size rn postIdx rm vt =>
    exact checkSimdLd1rInsn_soundOpt useTpidr lm ctx cc pc q size rn postIdx rm vt st st' ops hChk
  | simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    exact checkSimdLdSt1SingleInsn_soundOpt useTpidr lm ctx cc pc isLoad q postIdx rm opcode sBit size rn vt st st' ops hChk
  | st1SinglePost q rm opcode sBit size rn vt =>
    exact checkSt1SinglePostInsn_soundOpt useTpidr lm ctx cc pc q rm opcode sBit size rn vt st st' ops hChk
  | simdLdSt1Multi isLoad q size nregs rn postIdx rm vt =>
    exact checkSimdLdSt1MultiInsn_soundOpt useTpidr lm ctx cc pc isLoad q size nregs rn postIdx rm vt st st' ops hChk
  | _ => simp [checkArm64SimdMemInsn] at hChk

/-- Zero-hook unified `L0 → L1` soundness dispatcher for `checkArm64SimdMemInsn` covering
    `LDR`/`STR`/`LDP`/`STP` SIMD across all widths and `LD4 {Vt..Vt+3}.2D, [Rn]` in both
    `.erased` and `.traced` modes. -/
theorem checkArm64SimdMemInsn_sound (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (ops : List Op)
    (hBitcast : Arm64SimdBitcastOk)
    (hChk : checkArm64SimdMemInsn lm cc insn st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) insn st st' ops :=
  checkArm64SimdMemInsn_soundOpt true lm ctx cc pc insn st st' ops hBitcast hChk

end -- public section

end ProofLib.Arm64.V4
