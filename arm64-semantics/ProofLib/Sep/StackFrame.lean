/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure.Bytes
public import ProofLib.Logic.ABI
public import ProofLib.Sep.Tactics
public import ProofLib.Sep.StackFrameCore
import ProofLib.IPM.Arm64
public meta import Lean
public meta import ProofLib.Pure.Bytes
public meta import ProofLib.Logic.ABI
public meta import ProofLib.Sep.Tactics
public meta import ProofLib.Sep.StackFrameCore

/-!
# Prologue Save Areas & Multi-Slot Stack Frame Tactics for AArch64 (`ProofLib.Sep.StackFrame`)

- **Layer / Role**: Untrusted AArch64 separation-logic backend (`ProofLib:Proof`).
- **Purpose**: Specializes the architecture-neutral callee-saved save-area and stack-frame
  combinators from `ProofLib.Sep.StackFrameCore` to `AtomSep.SepProp` (`CalleeSavedAt`,
  `CalleeSavedSlots`, `stackFrame_*`) and registers `carbonStackFrameOps` for
  `stack_frame split` / `stack_frame join`.
-/

public section

namespace AtomSep

/-! ## `CalleeSavedAt` & `CalleeSavedSlots` Prologue/Epilogue Combinators -/

/-- Exclusive stack ownership of `vals.length` contiguous 64-bit callee-saved register slots at
    `base`. Defined as an `abbrev` so `STP`/`LDP` steppers, `sep_frame`, and stack-freeing tactics
    see the underlying right-associated `AsmCore.leBytes64` byte chain directly. -/
abbrev CalleeSavedAt (base : BitVec 64) (vals : List (BitVec 64)) : SepProp :=
  ptsTo base .full (CalleeSavedBytes vals)

/-- Per-slot `ptsToU64` view of a callee-saved register save area starting at `base`. -/
def CalleeSavedSlots (base : BitVec 64) (vals : List (BitVec 64)) : SepProp :=
  CalleeSavedSlotsG (Prop_ := SepProp) base vals

/-- Empty callee-saved register save area `CalleeSavedAt base []` equals `emp`. -/
@[simp]
theorem CalleeSavedAt_nil (base : BitVec 64) :
    CalleeSavedAt base [] = emp :=
  CalleeSavedAtG_nil (Prop_ := SepProp) base

/-- Single-register `CalleeSavedAt base [v]` equals `ptsToU64 base .full v`. -/
theorem CalleeSavedAt_singleton (base : BitVec 64) (v : BitVec 64) :
    CalleeSavedAt base [v] = ptsToU64 base .full v := rfl

/-- Split a two-register `CalleeSavedAt base [v0, v1]` save area into two adjacent `ptsToU64` slots. -/
theorem CalleeSavedAt_pair {base : BitVec 64} {v0 v1 : BitVec 64} :
    CalleeSavedAt base [v0, v1] =
      (ptsToU64 base .full v0 ∗ ptsToU64 (base + 8#64) .full v1) :=
  CalleeSavedAtG_pair (Prop_ := SepProp)

/-- Split the leading 64-bit register slot off `CalleeSavedAt base (v :: vs)` as `ptsToU64 base .full v`. -/
theorem CalleeSavedAt_cons {base : BitVec 64} {v : BitVec 64} {vs : List (BitVec 64)}
    (h264 : 8 * (vs.length + 1) ≤ 2 ^ 64) :
    CalleeSavedAt base (v :: vs) =
      (ptsToU64 base .full v ∗ CalleeSavedAt (base + 8#64) vs) :=
  CalleeSavedAtG_cons (Prop_ := SepProp) h264

/-- Split `CalleeSavedAt base (xs ++ ys)` into adjacent `CalleeSavedAt` regions for `xs` and `ys`. -/
theorem CalleeSavedAt_append {base : BitVec 64} {xs ys : List (BitVec 64)}
    (h264 : 8 * (xs.length + ys.length) ≤ 2 ^ 64) :
    CalleeSavedAt base (xs ++ ys) =
      (CalleeSavedAt base xs ∗ CalleeSavedAt (base + BitVec.ofNat 64 (8 * xs.length)) ys) :=
  CalleeSavedAtG_append (Prop_ := SepProp) h264

/-- Equate contiguous `CalleeSavedAt base vals` with per-slot `CalleeSavedSlots base vals` under the address-space bound. -/
theorem CalleeSavedAt_eq_slots {base : BitVec 64} {vals : List (BitVec 64)}
    (h264 : 8 * vals.length ≤ 2 ^ 64) :
    CalleeSavedAt base vals = CalleeSavedSlots base vals :=
  CalleeSavedAtG_eq_slots (Prop_ := SepProp) h264

/-- Unfold `CalleeSavedAt base vals` into per-slot `CalleeSavedSlots base vals` without an explicit length bound. -/
theorem CalleeSavedAt_entails_slots (base : BitVec 64) (vals : List (BitVec 64)) :
    CalleeSavedAt base vals ⊢ CalleeSavedSlots base vals :=
  CalleeSavedAtG_entails_slots (Prop_ := SepProp) base vals

/-- Reclaim a `CalleeSavedAt` register save area as uninitialized stack memory `ptsToUninit` via basic update `|==>`. -/
theorem CalleeSavedAt_to_ptsToUninit (base : BitVec 64) (vals : List (BitVec 64)) :
    CalleeSavedAt base vals ⊢ |==> ptsToUninit base (8 * vals.length) :=
  CalleeSavedAtG_to_ptsToUninit (Prop_ := SepProp) base vals

/-! ## Multi-Slot `ptsToUninit` Splitting & Joining Kernel Lemmas -/

/-- Split the leading `sz`-byte slot off `ptsToUninit base cap` (`sz ≤ cap`) without requiring a
    separate `cap ≤ 2 ^ 64` assumption. -/
theorem stackFrame_split_step {base nextAddr : BitVec 64} {sz cap rem : Nat}
    (hle : sz ≤ cap)
    (hrem : cap - sz = rem)
    (hnext : base + BitVec.ofNat 64 sz = nextAddr) :
    ptsToUninit base cap ⊢ (ptsToUninit base sz ∗ ptsToUninit nextAddr rem) :=
  stackFrameG_split_step (Prop_ := SepProp) hle hrem hnext

/-- Rewrite `ptsToUninit base cap` to `ptsToUninit base sz` when a stack frame split consumes the exact remaining capacity. -/
theorem stackFrame_split_exact {base : BitVec 64} {sz cap : Nat}
    (heq : sz = cap) :
    ptsToUninit base cap = ptsToUninit base sz :=
  stackFrameG_split_exact (Prop_ := SepProp) heq

/-- Split `ptsToUninit base cap` into `ptsToUninit base sz ∗ ptsToUninit nextAddr rem` as an exact `SepProp` equality. -/
theorem stackFrame_split_step_eq {base nextAddr : BitVec 64} {sz cap rem : Nat}
    (hle : sz ≤ cap)
    (hrem : cap - sz = rem)
    (h264 : cap ≤ 2 ^ 64)
    (hnext : base + BitVec.ofNat 64 sz = nextAddr) :
    ptsToUninit base cap = (ptsToUninit base sz ∗ ptsToUninit nextAddr rem) :=
  stackFrameG_split_step_eq (Prop_ := SepProp) hle hrem h264 hnext

/-- Join two adjacent uninitialized stack slots `ptsToUninit base m` and `ptsToUninit addr2 n` into one `ptsToUninit base outSz`. -/
theorem stackFrame_join_uninit_pair {base addr2 : BitVec 64} {m n outSz : Nat}
    (haddr : addr2 = base + BitVec.ofNat 64 m)
    (hout : m + n = outSz)
    (h264 : outSz ≤ 2 ^ 64) :
    (ptsToUninit base m ∗ ptsToUninit addr2 n) = ptsToUninit base outSz :=
  stackFrameG_join_uninit_pair (Prop_ := SepProp) haddr hout h264

/-- Reclaim an exclusive `ptsTo addr .full bs` stack slot of known length `len` as `ptsToUninit addr len` via `|==>`. -/
theorem stackFrame_ptsTo_to_uninit_len {addr : BitVec 64} {bs : List (BitVec 8)} {len : Nat}
    (hlen : bs.length = len) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr len :=
  stackFrameG_ptsTo_to_uninit_len (Prop_ := SepProp) hlen

/-- Reclaim a `CalleeSavedAt addr vals` save area of byte length `len` as `ptsToUninit addr len` via `|==>`. -/
theorem stackFrame_calleeSaved_to_uninit_len {addr : BitVec 64} {vals : List (BitVec 64)} {len : Nat}
    (hlen : (CalleeSavedBytes vals).length = len) :
    CalleeSavedAt addr vals ⊢ |==> ptsToUninit addr len :=
  stackFrameG_calleeSaved_to_uninit_len (Prop_ := SepProp) hlen

/-- Chain a single `stack_frame split` entailment step with a multi-slot remainder entailment. -/
theorem stackFrame_split_chain {R S R' T : SepProp}
    (h1 : R ⊢ S ∗ R') (h2 : R' ⊢ T) :
    R ⊢ S ∗ T :=
  stackFrameG_split_chain (Prop_ := SepProp) h1 h2

/-- Chain a single `stack_frame split` equality step with a multi-slot remainder equality. -/
theorem stackFrame_split_chain_eq {R S R' T : SepProp}
    (h1 : R = S ∗ R') (h2 : R' = T) :
    R = S ∗ T :=
  stackFrameG_split_chain_eq (Prop_ := SepProp) h1 h2

/-- Split a stack slot when the remainder capacity is zero (entailment form). -/
theorem stackFrame_split_step_zero {base : BitVec 64} {sz cap : Nat}
    (hle : sz ≤ cap) (hrem : cap - sz = 0) :
    ptsToUninit base cap ⊢ ptsToUninit base sz :=
  stackFrameG_split_step_zero (Prop_ := SepProp) hle hrem

/-- Split a stack slot when the remainder capacity is zero (equality form). -/
theorem stackFrame_split_step_zero_eq {base : BitVec 64} {sz cap : Nat}
    (hle : sz ≤ cap) (hrem : cap - sz = 0) :
    ptsToUninit base cap = ptsToUninit base sz :=
  stackFrameG_split_step_zero_eq (Prop_ := SepProp) hle hrem

/-- Rewrite the base address of a `ptsToUninit` slot along an address equality. -/
theorem stackFrame_uninit_addr_eq {a b : BitVec 64} {n : Nat} (h : a = b) :
    ptsToUninit a n = ptsToUninit b n :=
  stackFrameG_uninit_addr_eq (Prop_ := SepProp) h

/-- Extend an accumulated `stack_frame join` equality by one adjacent uninitialized slot. -/
theorem stackFrame_join_eq_step {L M S R : SepProp}
    (hAcc : L = M) (hPair : (M ∗ S) = R) :
    (L ∗ S) = R :=
  stackFrameG_join_eq_step (Prop_ := SepProp) hAcc hPair

/-- Lift a `SepProp` equality into a basic update (`|==>`) entailment. -/
theorem stackFrame_bupd_of_eq {A B : SepProp} (h : A = B) :
    A ⊢ |==> B :=
  stackFrameG_bupd_of_eq (Prop_ := SepProp) h

/-- Rewrite the target of a basic update (`|==>`) entailment along an equality. -/
theorem stackFrame_bupd_rhs_eq {A B C : SepProp}
    (h : A ⊢ |==> B) (heq : B = C) :
    A ⊢ |==> C :=
  stackFrameG_bupd_rhs_eq (Prop_ := SepProp) h heq

/-- Extend an accumulated `stack_frame join` basic update by one adjacent uninitialized slot. -/
theorem stackFrame_join_bupd_uninit {L M U R : SepProp}
    (hAcc : L ⊢ |==> M) (hPair : (M ∗ U) = R) :
    (L ∗ U) ⊢ |==> R :=
  stackFrameG_join_bupd_uninit (Prop_ := SepProp) hAcc hPair

/-- Extend an accumulated `stack_frame join` basic update by one adjacent initialized slot. -/
theorem stackFrame_join_bupd_init {L M S U R : SepProp}
    (hAcc : L ⊢ |==> M) (hConv : S ⊢ |==> U) (hPair : (M ∗ U) = R) :
    (L ∗ S) ⊢ |==> R :=
  stackFrameG_join_bupd_init (Prop_ := SepProp) hAcc hConv hPair

end AtomSep

end

/-! ## AArch64 `StackFrameOps` Registration & Compatibility Wrappers -/

@[expose] public meta section

namespace AtomSep.StackFrameImpl

open Lean Meta

/-- Direct zero-overhead `StackFrameOps` backend for AArch64 `AtomSep.SepProp`. -/
def carbonStackFrameOps : StackFrameOps := {
  propTy := ``AtomSep.SepProp
  ipmInst? := none
  calleeSavedAt := ``AtomSep.CalleeSavedAt
  bupdIntro := ``AtomSep.bupd_intro
  stackFrameSplitStep := ``AtomSep.stackFrame_split_step
  stackFrameSplitExact := ``AtomSep.stackFrame_split_exact
  stackFrameSplitStepEq := ``AtomSep.stackFrame_split_step_eq
  stackFrameJoinUninitPair := ``AtomSep.stackFrame_join_uninit_pair
  stackFramePtsToToUninitLen := ``AtomSep.stackFrame_ptsTo_to_uninit_len
  stackFrameCalleeSavedToUninitLen := ``AtomSep.stackFrame_calleeSaved_to_uninit_len
  stackFrameSplitChain := ``AtomSep.stackFrame_split_chain
  stackFrameSplitChainEq := ``AtomSep.stackFrame_split_chain_eq
  stackFrameSplitStepZero := ``AtomSep.stackFrame_split_step_zero
  stackFrameSplitStepZeroEq := ``AtomSep.stackFrame_split_step_zero_eq
  stackFrameUninitAddrEq := ``AtomSep.stackFrame_uninit_addr_eq
  stackFrameJoinEqStep := ``AtomSep.stackFrame_join_eq_step
  stackFrameBupdOfEq := ``AtomSep.stackFrame_bupd_of_eq
  stackFrameBupdRhsEq := ``AtomSep.stackFrame_bupd_rhs_eq
  stackFrameJoinBupdUninit := ``AtomSep.stackFrame_join_bupd_uninit
  stackFrameJoinBupdInit := ``AtomSep.stackFrame_join_bupd_init
}

run_meta registerStackFrameOps carbonStackFrameOps

/-- Extract spatial precondition `P` from AArch64 `Reaches`, `Entails`, or `SepProp` equality. -/
def getGoalSpatialPre? (goalTy : Expr) : Option Expr :=
  FocusImpl.getGoalSpatialPreOps? goalTy carbonSepOps

/-- Return `true` when `goalTy` is a `SepProp` equality. -/
def isEqSepPropGoal (goalTy : Expr) : Bool :=
  FocusImpl.isEqPropGoalOps goalTy carbonSepOps

/-- Return `true` when `goalTy` supports AArch64 basic updates. -/
def supportsBupdUpdate (goalTy : Expr) : Bool :=
  FocusImpl.supportsBupdUpdateOps goalTy carbonSepOps

/-- AArch64 default wrapper around `inspectStackPieceOps?`. -/
def inspectStackPiece? (atom : Expr) :
    MetaM (Option (Expr × Nat × Bool × Option Expr × Option Expr)) :=
  inspectStackPieceOps? atom carbonSepOps carbonStackFrameOps

/-- AArch64 default wrapper around `mkInitSlotConvOps`. -/
def mkInitSlotConv (s : JoinSlotInfo) : Expr × Expr :=
  mkInitSlotConvOps s carbonSepOps carbonStackFrameOps

end AtomSep.StackFrameImpl

end

/-! ## Self-Contained Smoke Tests (`private`) -/

section SmokeTests

open AtomSep

private theorem test_callee_saved_slots_and_uninit (base : BitVec 64)
    (x29 x30 x19 x20 : BitVec 64) :
    CalleeSavedAt base [x29, x30, x19, x20] ⊢
      |==> ptsToUninit base 32 := by
  simpa using CalleeSavedAt_to_ptsToUninit base [x29, x30, x19, x20]

private theorem test_stack_frame_split_and_join_bupd (sp : BitVec 64) (cap : Nat)
    (x29 x30 vLocal : BitVec 64) (frame : SepProp) :
    (frame ∗ StackBelow (sp - 32#64) cap ∗ ptsToUninit (sp - 32#64) 32 ∗
     ((ptsToUninit (sp - 32#64) 16 ∗ ptsToUninit ((sp - 32#64) + 16#64) 8) -∗
      (CalleeSavedAt (sp - 32#64) [x29, x30] ∗ ptsToU64 ((sp - 32#64) + 16#64) .full vLocal))) ⊢
    |==> (ptsToUninit (sp - 32#64) 32 ∗ StackBelow (sp - 32#64) cap ∗ frame) := by
  stack_frame split (sp - 32#64) [16, 8, 8]
  sep_apply (sepImp_mp
    (ptsToUninit (sp - 32#64) 16 ∗ ptsToUninit ((sp - 32#64) + 16#64) 8)
    (CalleeSavedAt (sp - 32#64) [x29, x30] ∗ ptsToU64 ((sp - 32#64) + 16#64) .full vLocal))
  stack_frame join
  sep_frame

private theorem test_stack_frame_reaches (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pc sp : BitVec 64) (x29 x30 : BitVec 64) (w32 : BitVec 32) (post : BitVec 64 → SepProp)
    (h : Reaches onExit pc (ptsToUninit (sp - 32#64) 32) post) :
    Reaches onExit pc
      (CalleeSavedAt (sp - 32#64) [x29, x30] ∗
       ptsToU32 ((sp - 32#64) + 16#64) .full w32 ∗
       ptsToUninit ((sp - 32#64) + 20#64) 12) post := by
  stack_frame join (sp - 32#64)
  exact h

end SmokeTests
