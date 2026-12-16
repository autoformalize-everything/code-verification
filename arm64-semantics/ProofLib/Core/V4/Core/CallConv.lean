/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import AsmCore.Linux.Effects

/-!
# ProofLib V4 Calling Conventions, Leak Model, Islands, Syscalls, & L0 Contracts (`ProofLib.Core.V4.Core.CallConv`)

- **Layer / Role**: ISA-agnostic verification core (`prooflib-core`, `Role::Proof`, zero target-ISA
  imports).
- **Contract Version**: `4.0.0` (frozen clean-slate V4 core contracts).
- **Design**:
  1. **Calling conventions (`CallConv`, `CallConvTable`)**: parameterize argument, return, and
     callee-saved architectural locations, stack alignment, and link-register vs. implicit-stack
     return-slot conventions uniformly across RISC and CISC targets.
  2. **Constant-time leakage model (`LeakModel`, `LeakEvent`)**: unified `.erased` / `.traced`
     leakage vocabulary covering control flow, memory addresses, integer division operands,
     indirect call targets, pure-island timing, and syscall metadata.
  3. **Pure-island specification (`IsaIslandSpec`)**: plain structure (not a typeclass) certifying
     that classified ISA-specific instructions are pure, relocation-free, and emit only `.pc`
     effects when marked `.ditSafe`.
  4. **Whitelisted Linux syscall contract (`SyscallContract`)**: 5-part ISA-neutral syscall
     interface covering whitelist mapping, 6 scalar argument locations, return location, killed
     scratch locations, and TLS-base preservation.
  5. **L0 decoded CFG & certificate schema (`MachBlock`, `MachCFG`, `SpAdjustStep`,
     `PrologueShape`, `CertSchema`)**: plain decoded basic-block CFG, multi-SP-adjust prologue
     descriptors, and the 2-certificate materialization bound.
-/

set_option autoImplicit false

public section

namespace ProofLib.V4

/-! ## 1. Calling Conventions (`CallConv`, `CallConvTable`) -/

/-- ISA-agnostic calling convention descriptor parameterized by architectural location type `Loc`. -/
structure CallConv (Loc : Type) where
  /-- Ordered locations carrying incoming function arguments. -/
  argLocs : List Loc
  /-- Ordered locations carrying outgoing return values. -/
  retLocs : List Loc
  /-- Callee-saved architectural locations preserved across a call. -/
  preservedLocs : List Loc
  /-- Static SSA types corresponding 1-to-1 with `argLocs`. -/
  argTys : List Ty
  /-- Static SSA types corresponding 1-to-1 with `retLocs`. -/
  retTys : List Ty
  /-- Required stack-pointer alignment in bytes at call boundaries. -/
  stackAlign : Nat := 16
  /-- `false` for link-register call/return (RISC), `true` for implicit stack return-address slot
      at `[sp]` (CISC). -/
  callerReturnSlot : Bool := false
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for CallConv
end

namespace CallConv

/-- Well-formedness of a calling convention: location lists match their static type lists and stack
    alignment is strictly positive. -/
@[expose] def wf {Loc : Type} (cc : CallConv Loc) : Prop :=
  cc.argLocs.length = cc.argTys.length ∧
    cc.retLocs.length = cc.retTys.length ∧
    0 < cc.stackAlign

end CallConv

/-- Table mapping interned `CallConvId` identifiers to architectural `CallConv` descriptors. -/
structure CallConvTable (Loc : Type) where
  lookup : CallConvId → Option (CallConv Loc)

namespace CallConvTable

/-- Project the `(argTys, retTys)` static signature for calling convention `cc`. -/
@[expose] def sigOf {Loc : Type} (tbl : CallConvTable Loc) (cc : CallConvId) :
    Option (List Ty × List Ty) :=
  (tbl.lookup cc).map fun c => (c.argTys, c.retTys)

/-- Project the return-type list for calling convention `cc`. -/
@[expose] def retTysOf {Loc : Type} (tbl : CallConvTable Loc) (cc : CallConvId) :
    Option (List Ty) :=
  (tbl.lookup cc).map fun c => c.retTys

/-- Well-formedness of every calling convention registered in `tbl`. -/
@[expose] def wf {Loc : Type} (tbl : CallConvTable Loc) : Prop :=
  ∀ id cc, tbl.lookup id = some cc → cc.wf

end CallConvTable

/-! ## 2. Constant-Time Leakage Model (`LeakModel`, `LeakEvent`) -/

/-- Mode selecting whether constant-time microarchitectural observations are erased (`emp`) or
    tracked explicitly in the WP. -/
inductive LeakModel where
  | erased
  | traced
  deriving Repr, Inhabited

/-- Observable constant-time leakage events emitted by V4 IR execution in `.traced` mode. -/
inductive LeakEvent where
  | blockEntry (blk : BlockId)
  | branch (blk : BlockId) (taken : Bool)
  | switchArm (blk : BlockId) (idx : Nat)
  | memRead (addr : BitVec 64) (w : MemW)
  | memWrite (addr : BitVec 64) (w : MemW)
  | divOp (w : W) (signed : Bool) (lhs rhs : BitVec 64)
  | indTarget (addr : BitVec 64)
  | rawInputs (id : RawId) (ins : List Val)
  | rawVarTime (id : RawId)
  | syscallObs (nr : BitVec 64) (args : List (BitVec 64))
  deriving Repr

@[expose] section
deriving instance DecidableEq, BEq for LeakModel
deriving instance DecidableEq for LeakEvent
end

namespace LeakEvent

/-- Whether `ev` is an unmodeled variable-time island event that fails closed in `.traced` mode. -/
@[expose, reducible] def isVarTime : LeakEvent → Bool
  | .rawVarTime _ => true
  | _ => false

/-- Whether `ev` admits constant-time tracking (every event except fail-closed `.rawVarTime`). -/
@[expose, reducible] def preservesCT (ev : LeakEvent) : Prop :=
  ev.isVarTime = false

theorem not_preservesCT_rawVarTime (id : RawId) : ¬ (LeakEvent.rawVarTime id).preservesCT := by
  simp [preservesCT, isVarTime]

theorem preservesCT_blockEntry (blk : BlockId) : (LeakEvent.blockEntry blk).preservesCT := rfl

theorem preservesCT_branch (blk : BlockId) (taken : Bool) :
    (LeakEvent.branch blk taken).preservesCT := rfl

theorem preservesCT_memRead (addr : BitVec 64) (w : MemW) :
    (LeakEvent.memRead addr w).preservesCT := rfl

theorem preservesCT_memWrite (addr : BitVec 64) (w : MemW) :
    (LeakEvent.memWrite addr w).preservesCT := rfl

end LeakEvent

/-! ## 3. Pure-Island Metadata Helpers & `IsaIslandSpec` -/

/-- Look up the functional effect class of pure island `r` in `table`. -/
@[expose] def rawEffect? (table : RawId → Option (RawEffect × RawTiming × List Ty))
    (r : RawId) : Option RawEffect :=
  (table r).map fun (eff, _, _) => eff

/-- Look up the constant-time timing classification of pure island `r` in `table`. -/
@[expose] def rawTiming? (table : RawId → Option (RawEffect × RawTiming × List Ty))
    (r : RawId) : Option RawTiming :=
  (table r).map fun (_, timing, _) => timing

/-- Look up the output type list of pure island `r` in `table` (`[]` if absent). -/
@[expose] def rawRetTys (table : RawId → Option (RawEffect × RawTiming × List Ty))
    (r : RawId) : List Ty :=
  match table r with
  | some (_, _, retTys) => retTys
  | none => []

theorem rawRetTys_eq_of_table {table : RawId → Option (RawEffect × RawTiming × List Ty)}
    {r : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    (h : table r = some (eff, timing, retTys)) :
    rawRetTys table r = retTys := by
  simp [rawRetTys, h]

theorem rawTiming?_eq_of_table {table : RawId → Option (RawEffect × RawTiming × List Ty)}
    {r : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    (h : table r = some (eff, timing, retTys)) :
    rawTiming? table r = some timing := by
  simp [rawTiming?, h]

/-- Plain specification contract certifying an ISA's pure-island instruction classifier and its
    soundness against architectural single-step execution. -/
structure IsaIslandSpec (Insn State CallCfg Loc DivW : Type) where
  /-- Static metadata table mapping each `RawId` to `(effect, timing, retTys)`. -/
  table : RawId → Option (RawEffect × RawTiming × List Ty)
  /-- Classifier recognizing pure-island instructions and their explicit `(inLocs, outLocs)`. -/
  classify : Insn → Option (RawId × List Loc × List Loc)
  /-- Pure input-output relation defining the semantics of each classified `RawId`. -/
  rawRel : CallCfg → RawId → List Val → List Val → Prop
  /-- Output list length always matches the declared `rawRetTys`. -/
  rawRel_len : ∀ cfg r ins outs,
    rawRel cfg r ins outs → outs.length = (rawRetTys table r).length
  /-- Eligibility predicate ensuring locations are disjoint from architectural control/system state
      (`{sp, pc, df, seg, mxcsr, dit}`) and relocation-free. -/
  eligibleLocs : List Loc → Bool
  /-- Read one architectural location from machine state `State`. -/
  readLoc : State → Loc → Val
  /-- Write an ordered list of `(loc, val)` updates into machine state `State`. -/
  writeLocs : State → List (Loc × Val) → State
  /-- Single-instruction architectural step relation emitting `AsmCore.Effect` events. -/
  step : CallCfg → Insn → State → State → List (AsmCore.Effect DivW) → Prop
  /-- Every classified island accesses only eligible architectural locations. -/
  classify_eligible : ∀ insn r inLocs outLocs,
    classify insn = some (r, inLocs, outLocs) →
      eligibleLocs inLocs = true ∧ eligibleLocs outLocs = true
  /-- Every classified island is registered in `table` with matching output arity. -/
  classify_table : ∀ insn r inLocs outLocs,
    classify insn = some (r, inLocs, outLocs) →
      ∃ eff timing retTys, table r = some (eff, timing, retTys) ∧ outLocs.length = retTys.length
  /-- Soundness of island classification against `step`, including `.ditSafe` effect discipline
      (only `.pc` events may be emitted by a `.ditSafe` island). -/
  classify_sound : ∀ cfg insn r inLocs outLocs s s' effs,
    classify insn = some (r, inLocs, outLocs) →
    step cfg insn s s' effs →
    ∃ outs,
      rawRel cfg r (inLocs.map (readLoc s)) outs ∧
      s' = writeLocs s (outLocs.zip outs) ∧
      (rawTiming? table r = some .ditSafe →
        ∀ e ∈ effs, match e with | .pc _ => True | _ => False)

namespace IsaIslandSpec

/-- A `.ditSafe` classified island step produces a constant-time-safe effect trace (`ctTrace? = some effs`). -/
theorem ditSafe_ctTrace? {Insn State CallCfg Loc DivW : Type}
    (spec : IsaIslandSpec Insn State CallCfg Loc DivW)
    {cfg : CallCfg} {insn : Insn} {r : RawId} {inLocs outLocs : List Loc}
    {s s' : State} {effs : List (AsmCore.Effect DivW)}
    (hCls : spec.classify insn = some (r, inLocs, outLocs))
    (hStep : spec.step cfg insn s s' effs)
    (hDit : rawTiming? spec.table r = some .ditSafe) :
    AsmCore.ctTrace? effs = some effs := by
  obtain ⟨_, _, _, hEffs⟩ := spec.classify_sound cfg insn r inLocs outLocs s s' effs hCls hStep
  have hPc := hEffs hDit
  clear hCls hStep hDit hEffs
  unfold AsmCore.ctTrace?
  induction effs with
  | nil => rfl
  | cons e rest ih =>
      have he := hPc e (by simp)
      cases e with
      | pc addr =>
          have hRest : List.mapM AsmCore.ctEffect? rest = some rest :=
            ih (fun e' he' => hPc e' (by simp [he']))
          simp [AsmCore.ctEffect?, hRest]
      | _ => cases he

end IsaIslandSpec

/-! ## 4. Whitelisted Linux Syscall Contract (`SyscallContract`) -/

/-- Five-part architectural contract governing `Op.syscall` lowering and verification. -/
structure SyscallContract (Loc : Type) where
  /-- Maps architectural Linux syscall numbers to the whitelisted `SyscallId` subset (`none` for
      disallowed syscalls that violate Layer-1 frame, thread, or TLS invariants). -/
  whitelist : BitVec 64 → Option SyscallId
  /-- Ordered architectural locations carrying the 6 scalar Linux syscall arguments. -/
  argLocs : List Loc
  /-- Every Linux syscall ABI passes exactly 6 scalar arguments. -/
  argLocs_len : argLocs.length = 6 := by rfl
  /-- Architectural location receiving the 64-bit syscall return value. -/
  retLoc : Loc
  /-- Architectural scratch locations clobbered by the ISA syscall instruction itself. -/
  killedLocs : List Loc
  /-- Whether every whitelisted syscall preserves the thread-local storage base register. -/
  preservesTlsBase : Bool := true

/-! ## 5. L0 Decoded Machine CFG, Multi-SP Prologue, & Certificate Schema -/

/-- One decoded machine-code basic block in an L0 `MachCFG`. -/
structure MachBlock (Insn : Type) where
  /-- Entry address of the basic block. -/
  addr : BitVec 64
  /-- Decoded instructions in execution order. -/
  insns : List Insn
  /-- Static program-counter addresses corresponding to `insns`. -/
  staticPcs : List (BitVec 64)
  deriving Repr, Inhabited

/-- Plain decoded L0 machine-code control-flow graph. -/
structure MachCFG (Insn : Type) where
  /-- Entry basic-block index into `blocks`. -/
  entry : BlockId := 0
  /-- Flat array of decoded machine basic blocks. -/
  blocks : List (MachBlock Insn)
  deriving Repr, Inhabited

/-- One stack-pointer adjustment instruction inside a function prologue. -/
structure SpAdjustStep where
  /-- Instruction index within the prologue block. -/
  insnOffset : Nat
  /-- Signed byte delta applied to the stack pointer (negative for downward stack growth). -/
  delta : Int
  deriving Repr, Inhabited

/-- Multi-SP-adjust prologue descriptor supporting split frame-allocation sequences. -/
structure PrologueShape where
  /-- Ordered stack-pointer adjustment steps performed by the prologue. -/
  spAdjusts : List SpAdjustStep
  /-- Total allocated stack frame size in bytes across all prologue adjustments. -/
  totalFrameBytes : Nat
  deriving Repr, Inhabited

namespace PrologueShape

/-- Net signed stack-pointer byte delta summed across all prologue adjustment steps. -/
@[expose] def netDelta (p : PrologueShape) : Int :=
  p.spAdjusts.foldl (fun acc s => acc + s.delta) 0

end PrologueShape

/-- Frozen certificate-materialization schema capping materialized proof certificates per function. -/
structure CertSchema where
  /-- Contract version stamp matching `v4ContractVersion`. -/
  version : String := v4ContractVersion
  /-- Upper bound on materialized certificates per function (2-certificate budget). -/
  maxMaterializedCerts : Nat := 2
  /-- Constant-time leakage mode for the certified artifact. -/
  leakModel : LeakModel
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for MachBlock, MachCFG, SpAdjustStep, PrologueShape, CertSchema
end

end ProofLib.V4
