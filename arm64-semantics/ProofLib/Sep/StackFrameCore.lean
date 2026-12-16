/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.Bytes
public import ProofLib.Pure.Bytes
public import ProofLib.IPM.Core
public import ProofLib.Logic.WorldCore
public import ProofLib.Sep.TacticsCore
public import ProofLib.Sep.FocusCore
public meta import Lean
public meta import AsmCore.Pure.Bytes
public meta import ProofLib.Pure.Bytes
public meta import ProofLib.Sep.TacticsCore
public meta import ProofLib.Sep.FocusCore

/-!
# Architecture-Neutral Prologue Save Areas & Multi-Slot Stack Frame Tactics (`ProofLib.Sep.StackFrameCore`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, zero ISA-specific imports).
- **Purpose**: Provides `@[expose]` callee-saved register byte encoders (`CalleeSavedBytes`),
  generic `[IpmLogic Prop_]` save-area and multi-slot split/join lemmas (`CalleeSavedAtG`,
  `CalleeSavedSlotsG`, `stackFrameG_*`), and the multi-logic `stack_frame split` / `stack_frame join`
  tactic engine dispatching over `StackFrameOps` + `SepOpsNames`.
-/

public section

set_option autoImplicit false

namespace AtomSep

open AtomSep.IPM

/-! ## Pure `CalleeSavedBytes` & Stack-Slot Address Lemmas -/

/-- Right-associated concatenation of 64-bit little-endian register values (`[]` when empty,
    `AsmCore.leBytes64 v` on a singleton, avoiding any trailing `++ []`). -/
@[expose] def CalleeSavedBytes : List (BitVec 64) → List (BitVec 8)
  | [] => []
  | [v] => AsmCore.leBytes64 v
  | v :: vs => AsmCore.leBytes64 v ++ CalleeSavedBytes vs

/-- Empty callee-saved register list encodes to the empty byte list `[]`. -/
@[simp]
theorem CalleeSavedBytes_nil : CalleeSavedBytes [] = [] := rfl

/-- Single callee-saved register `[v]` encodes directly as `AsmCore.leBytes64 v`. -/
@[simp]
theorem CalleeSavedBytes_singleton (v : BitVec 64) :
    CalleeSavedBytes [v] = AsmCore.leBytes64 v := rfl

/-- Two callee-saved registers `[v0, v1]` encode as `leBytes64 v0 ++ leBytes64 v1`. -/
theorem CalleeSavedBytes_pair (v0 v1 : BitVec 64) :
    CalleeSavedBytes [v0, v1] = AsmCore.leBytes64 v0 ++ AsmCore.leBytes64 v1 := rfl

/-- Unfold `CalleeSavedBytes (v :: vs)` into `AsmCore.leBytes64 v ++ CalleeSavedBytes vs`. -/
theorem CalleeSavedBytes_cons (v : BitVec 64) (vs : List (BitVec 64)) :
    CalleeSavedBytes (v :: vs) = AsmCore.leBytes64 v ++ CalleeSavedBytes vs := by
  cases vs with
  | nil => simp [CalleeSavedBytes]
  | cons w ws => rfl

/-- Express `CalleeSavedBytes vals` as `vals.flatMap AsmCore.leBytes64`. -/
theorem CalleeSavedBytes_eq_flatMap (vals : List (BitVec 64)) :
    CalleeSavedBytes vals = vals.flatMap AsmCore.leBytes64 := by
  induction vals with
  | nil => rfl
  | cons v vs ih =>
    rw [CalleeSavedBytes_cons, List.flatMap_cons, ih]

/-- `CalleeSavedBytes` distributes over list concatenation `xs ++ ys`. -/
theorem CalleeSavedBytes_append (xs ys : List (BitVec 64)) :
    CalleeSavedBytes (xs ++ ys) = CalleeSavedBytes xs ++ CalleeSavedBytes ys := by
  rw [CalleeSavedBytes_eq_flatMap, CalleeSavedBytes_eq_flatMap, CalleeSavedBytes_eq_flatMap,
      List.flatMap_append]

/-- Byte length of `CalleeSavedBytes vals` is `8 * vals.length` (8 bytes per 64-bit register slot). -/
@[simp]
theorem CalleeSavedBytes_length (vals : List (BitVec 64)) :
    (CalleeSavedBytes vals).length = 8 * vals.length := by
  induction vals with
  | nil => rfl
  | cons v vs ih =>
    rw [CalleeSavedBytes_cons, List.length_append, AtomSep.Pure.leBytes64_length, ih,
        List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm]

/-- Simplify stack-slot address `(sp - frame) + off` to `sp - (frame - off)` when `off ≤ frame`. -/
theorem stackFrame_addr_sub_add_cancel {sp : BitVec 64} {frame off rem : Nat}
    (hle : off ≤ frame) (hrem : frame - off = rem) :
    (sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 off = sp - BitVec.ofNat 64 rem := by
  subst hrem
  have hf : frame = off + (frame - off) := (Nat.add_sub_of_le hle).symm
  conv => lhs; arg 1; arg 2; rw [hf, BitVec.ofNat_add]
  have h1 : (((sp - (BitVec.ofNat 64 off + BitVec.ofNat 64 (frame - off))) +
      BitVec.ofNat 64 off) + BitVec.ofNat 64 (frame - off)) = sp := by
    rw [BitVec.add_assoc, BitVec.sub_add_cancel]
  have h2 := congrArg (· - BitVec.ofNat 64 (frame - off)) h1
  simpa only [BitVec.add_sub_cancel] using h2

/-- Rewrite stack address `a` as `a + 0` when matching zero-offset stack slots. -/
theorem stackFrame_addr_zero (a : BitVec 64) : a = a + BitVec.ofNat 64 0 :=
  (BitVec.add_zero a).symm

/-- Simplify zero-offset stack address `a + 0` back to `a`. -/
theorem stackFrame_addr_zero_fwd (a : BitVec 64) : a + BitVec.ofNat 64 0 = a :=
  BitVec.add_zero a

/-- Advance a stack slot cursor `(root + k) + sz` to `root + sum` when `k + sz = sum`. -/
theorem stackFrame_next_addr (root : BitVec 64) (k sz sum : Nat) (h : k + sz = sum) :
    (root + BitVec.ofNat 64 k) + BitVec.ofNat 64 sz = root + BitVec.ofNat 64 sum := by
  subst h
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## Generic `[IpmLogic Prop_]` Save-Area & Multi-Slot Split/Join Lemmas -/

section GenericStackFrame

variable {Prop_ : Type} [L : IpmLogic Prop_]

/-- Exclusive stack ownership of `vals.length` contiguous 64-bit callee-saved register slots at `base`. -/
abbrev CalleeSavedAtG (base : BitVec 64) (vals : List (BitVec 64)) : Prop_ :=
  L.ptsTo base .full (CalleeSavedBytes vals)

/-- Per-slot `ptsToU64G` view of a callee-saved register save area starting at `base`. -/
def CalleeSavedSlotsG (base : BitVec 64) : List (BitVec 64) → Prop_
  | [] => L.emp
  | v :: vs => L.sepConj (ptsToU64G (L := L) base .full v) (CalleeSavedSlotsG (base + 8#64) vs)

@[simp]
theorem CalleeSavedAtG_nil (base : BitVec 64) :
    CalleeSavedAtG (L := L) base [] = L.emp := by
  unfold CalleeSavedAtG CalleeSavedBytes
  exact L.ptsTo_nil base .full

theorem CalleeSavedAtG_singleton (base : BitVec 64) (v : BitVec 64) :
    CalleeSavedAtG (L := L) base [v] = ptsToU64G (L := L) base .full v := rfl

theorem CalleeSavedAtG_pair {base : BitVec 64} {v0 v1 : BitVec 64} :
    CalleeSavedAtG (L := L) base [v0, v1] =
      L.sepConj (ptsToU64G (L := L) base .full v0) (ptsToU64G (L := L) (base + 8#64) .full v1) := by
  unfold CalleeSavedAtG ptsToU64G
  rw [CalleeSavedBytes_pair]
  have h16 : (AsmCore.leBytes64 v0).length + (AsmCore.leBytes64 v1).length ≤ 2 ^ 64 := by
    rw [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]
    decide
  rw [L.ptsTo_append h16, AtomSep.Pure.leBytes64_length]

theorem CalleeSavedAtG_cons {base : BitVec 64} {v : BitVec 64} {vs : List (BitVec 64)}
    (h264 : 8 * (vs.length + 1) ≤ 2 ^ 64) :
    CalleeSavedAtG (L := L) base (v :: vs) =
      L.sepConj (ptsToU64G (L := L) base .full v) (CalleeSavedAtG (L := L) (base + 8#64) vs) := by
  unfold CalleeSavedAtG ptsToU64G
  rw [CalleeSavedBytes_cons]
  have hlen : (AsmCore.leBytes64 v).length + (CalleeSavedBytes vs).length ≤ 2 ^ 64 := by
    rw [AtomSep.Pure.leBytes64_length, CalleeSavedBytes_length]
    omega
  rw [L.ptsTo_append hlen, AtomSep.Pure.leBytes64_length]

theorem CalleeSavedAtG_append {base : BitVec 64} {xs ys : List (BitVec 64)}
    (h264 : 8 * (xs.length + ys.length) ≤ 2 ^ 64) :
    CalleeSavedAtG (L := L) base (xs ++ ys) =
      L.sepConj (CalleeSavedAtG (L := L) base xs)
        (CalleeSavedAtG (L := L) (base + BitVec.ofNat 64 (8 * xs.length)) ys) := by
  unfold CalleeSavedAtG
  rw [CalleeSavedBytes_append]
  have hlen : (CalleeSavedBytes xs).length + (CalleeSavedBytes ys).length ≤ 2 ^ 64 := by
    rw [CalleeSavedBytes_length, CalleeSavedBytes_length]
    omega
  rw [L.ptsTo_append hlen, CalleeSavedBytes_length]

theorem CalleeSavedAtG_eq_slots {base : BitVec 64} {vals : List (BitVec 64)}
    (h264 : 8 * vals.length ≤ 2 ^ 64) :
    CalleeSavedAtG (L := L) base vals = CalleeSavedSlotsG (L := L) base vals := by
  induction vals generalizing base with
  | nil =>
    simp [CalleeSavedSlotsG]
  | cons v vs ih =>
    simp only [List.length_cons] at h264
    have hsub : 8 * vs.length ≤ 2 ^ 64 := by omega
    rw [CalleeSavedAtG_cons h264, CalleeSavedSlotsG, ih hsub]

theorem CalleeSavedAtG_entails_slots (base : BitVec 64) (vals : List (BitVec 64)) :
    L.Entails (CalleeSavedAtG (L := L) base vals) (CalleeSavedSlotsG (L := L) base vals) := by
  unfold CalleeSavedAtG
  refine L.entails_trans (L.assert_pure_left (L.ptsTo_length_le base .full (CalleeSavedBytes vals))) ?_
  rw [pure_sepConj_left_iffG]
  intro h264
  rw [CalleeSavedBytes_length] at h264
  change L.Entails (CalleeSavedAtG (L := L) base vals) (CalleeSavedSlotsG (L := L) base vals)
  rw [CalleeSavedAtG_eq_slots h264]
  exact L.entails_refl _

theorem CalleeSavedAtG_to_ptsToUninit (base : BitVec 64) (vals : List (BitVec 64)) :
    L.Entails (CalleeSavedAtG (L := L) base vals) (L.bupd (L.ptsToUninit base (8 * vals.length))) := by
  unfold CalleeSavedAtG
  rw [← CalleeSavedBytes_length vals]
  exact L.ptsTo_uninit_of_full base (CalleeSavedBytes vals)

/-- Split the leading `sz`-byte slot off `L.ptsToUninit base cap` (`sz ≤ cap`) without requiring
    an explicit `cap ≤ 2 ^ 64` assumption. -/
theorem stackFrameG_split_step {base nextAddr : BitVec 64} {sz cap rem : Nat}
    (hle : sz ≤ cap)
    (hrem : cap - sz = rem)
    (hnext : base + BitVec.ofNat 64 sz = nextAddr) :
    L.Entails (L.ptsToUninit base cap)
      (L.sepConj (L.ptsToUninit base sz) (L.ptsToUninit nextAddr rem)) := by
  subst hrem; subst hnext
  refine L.entails_trans (L.assert_pure_left (L.ptsToUninit_length_le base cap)) ?_
  rw [pure_sepConj_left_iffG]
  intro h264
  have hadd : sz + (cap - sz) = cap := Nat.add_sub_of_le hle
  have hbound : sz + (cap - sz) ≤ 2 ^ 64 := by omega
  conv => lhs; rw [← hadd]
  rw [L.ptsToUninit_add hbound]
  exact L.entails_refl _

theorem stackFrameG_split_exact {base : BitVec 64} {sz cap : Nat}
    (heq : sz = cap) :
    L.ptsToUninit base cap = L.ptsToUninit base sz := by
  rw [heq]

theorem stackFrameG_split_step_eq {base nextAddr : BitVec 64} {sz cap rem : Nat}
    (hle : sz ≤ cap)
    (hrem : cap - sz = rem)
    (h264 : cap ≤ 2 ^ 64)
    (hnext : base + BitVec.ofNat 64 sz = nextAddr) :
    L.ptsToUninit base cap =
      L.sepConj (L.ptsToUninit base sz) (L.ptsToUninit nextAddr rem) := by
  subst hrem; subst hnext
  have hadd : sz + (cap - sz) = cap := Nat.add_sub_of_le hle
  have hbound : sz + (cap - sz) ≤ 2 ^ 64 := by omega
  conv => lhs; rw [← hadd]
  exact L.ptsToUninit_add hbound

theorem stackFrameG_join_uninit_pair {base addr2 : BitVec 64} {m n outSz : Nat}
    (haddr : addr2 = base + BitVec.ofNat 64 m)
    (hout : m + n = outSz)
    (h264 : outSz ≤ 2 ^ 64) :
    L.sepConj (L.ptsToUninit base m) (L.ptsToUninit addr2 n) = L.ptsToUninit base outSz := by
  subst haddr; subst hout
  exact (L.ptsToUninit_add h264).symm

theorem stackFrameG_ptsTo_to_uninit_len {addr : BitVec 64} {bs : List (BitVec 8)} {len : Nat}
    (hlen : bs.length = len) :
    L.Entails (L.ptsTo addr .full bs) (L.bupd (L.ptsToUninit addr len)) := by
  subst hlen
  exact L.ptsTo_uninit_of_full addr bs

theorem stackFrameG_calleeSaved_to_uninit_len {addr : BitVec 64} {vals : List (BitVec 64)} {len : Nat}
    (hlen : (CalleeSavedBytes vals).length = len) :
    L.Entails (CalleeSavedAtG (L := L) addr vals) (L.bupd (L.ptsToUninit addr len)) :=
  stackFrameG_ptsTo_to_uninit_len hlen

theorem stackFrameG_split_chain {R S R' T : Prop_}
    (h1 : L.Entails R (L.sepConj S R')) (h2 : L.Entails R' T) :
    L.Entails R (L.sepConj S T) :=
  L.entails_trans h1 (IpmLogic.sepConj_mono_right S h2)

theorem stackFrameG_split_chain_eq {R S R' T : Prop_}
    (h1 : R = L.sepConj S R') (h2 : R' = T) :
    R = L.sepConj S T := by
  rw [h1, h2]

theorem stackFrameG_split_step_zero {base : BitVec 64} {sz cap : Nat}
    (hle : sz ≤ cap) (hrem : cap - sz = 0) :
    L.Entails (L.ptsToUninit base cap) (L.ptsToUninit base sz) := by
  have heq : sz = cap := by omega
  rw [heq]; exact L.entails_refl _

theorem stackFrameG_split_step_zero_eq {base : BitVec 64} {sz cap : Nat}
    (hle : sz ≤ cap) (hrem : cap - sz = 0) :
    L.ptsToUninit base cap = L.ptsToUninit base sz := by
  have heq : sz = cap := by omega
  rw [heq]

theorem stackFrameG_uninit_addr_eq {a b : BitVec 64} {n : Nat} (h : a = b) :
    L.ptsToUninit a n = L.ptsToUninit b n := by
  rw [h]

theorem stackFrameG_join_eq_step {P M S R : Prop_}
    (hAcc : P = M) (hPair : L.sepConj M S = R) :
    L.sepConj P S = R := by
  rw [hAcc, hPair]

theorem stackFrameG_bupd_of_eq {A B : Prop_} (h : A = B) :
    L.Entails A (L.bupd B) := by
  rw [h]; exact L.bupd_intro B

theorem stackFrameG_bupd_rhs_eq {A B C : Prop_}
    (h : L.Entails A (L.bupd B)) (heq : B = C) :
    L.Entails A (L.bupd C) := by
  rw [← heq]; exact h

theorem stackFrameG_join_bupd_uninit {P M U R : Prop_}
    (hAcc : L.Entails P (L.bupd M)) (hPair : L.sepConj M U = R) :
    L.Entails (L.sepConj P U) (L.bupd R) := by
  refine L.entails_trans (IpmLogic.sepConj_mono_left U hAcc) ?_
  refine L.entails_trans (L.bupd_frame_r M U) ?_
  rw [hPair]; exact L.entails_refl _

theorem stackFrameG_join_bupd_init {P M S U R : Prop_}
    (hAcc : L.Entails P (L.bupd M)) (hConv : L.Entails S (L.bupd U))
    (hPair : L.sepConj M U = R) :
    L.Entails (L.sepConj P S) (L.bupd R) := by
  refine L.entails_trans (L.sepConj_mono hAcc hConv) ?_
  refine L.entails_trans (L.bupd_sepConj M U) ?_
  rw [hPair]; exact L.entails_refl _

end GenericStackFrame

end AtomSep

end

/-! ## Multi-Logic `MetaM` Registry, Engines, & Interactive Tactic (`stack_frame split` / `stack_frame join`) -/

@[expose] public meta section

namespace AtomSep.StackFrameImpl

open Lean Meta Elab Tactic

/-- Per-logic descriptor connecting a registered `SepOpsNames` separation logic to its stack-frame
    split/join and `CalleeSavedAt` combinators. -/
structure StackFrameOps where
  propTy : Name
  ipmInst? : Option Name := none
  calleeSavedAt : Name
  bupdIntro : Name
  stackFrameSplitStep : Name
  stackFrameSplitExact : Name
  stackFrameSplitStepEq : Name
  stackFrameJoinUninitPair : Name
  stackFramePtsToToUninitLen : Name
  stackFrameCalleeSavedToUninitLen : Name
  stackFrameSplitChain : Name
  stackFrameSplitChainEq : Name
  stackFrameSplitStepZero : Name
  stackFrameSplitStepZeroEq : Name
  stackFrameUninitAddrEq : Name
  stackFrameJoinEqStep : Name
  stackFrameBupdOfEq : Name
  stackFrameBupdRhsEq : Name
  stackFrameJoinBupdUninit : Name
  stackFrameJoinBupdInit : Name
  deriving Inhabited, BEq

/-- Construct a `StackFrameOps` entry automatically for any separation logic with an `IpmLogic` instance. -/
def StackFrameOps.ofIpmLogic (propTy instNm : Name) : StackFrameOps := {
  propTy := propTy
  ipmInst? := some instNm
  calleeSavedAt := ``AtomSep.CalleeSavedAtG
  bupdIntro := ``AtomSep.IPM.IpmLogic.bupd_intro
  stackFrameSplitStep := ``AtomSep.stackFrameG_split_step
  stackFrameSplitExact := ``AtomSep.stackFrameG_split_exact
  stackFrameSplitStepEq := ``AtomSep.stackFrameG_split_step_eq
  stackFrameJoinUninitPair := ``AtomSep.stackFrameG_join_uninit_pair
  stackFramePtsToToUninitLen := ``AtomSep.stackFrameG_ptsTo_to_uninit_len
  stackFrameCalleeSavedToUninitLen := ``AtomSep.stackFrameG_calleeSaved_to_uninit_len
  stackFrameSplitChain := ``AtomSep.stackFrameG_split_chain
  stackFrameSplitChainEq := ``AtomSep.stackFrameG_split_chain_eq
  stackFrameSplitStepZero := ``AtomSep.stackFrameG_split_step_zero
  stackFrameSplitStepZeroEq := ``AtomSep.stackFrameG_split_step_zero_eq
  stackFrameUninitAddrEq := ``AtomSep.stackFrameG_uninit_addr_eq
  stackFrameJoinEqStep := ``AtomSep.stackFrameG_join_eq_step
  stackFrameBupdOfEq := ``AtomSep.stackFrameG_bupd_of_eq
  stackFrameBupdRhsEq := ``AtomSep.stackFrameG_bupd_rhs_eq
  stackFrameJoinBupdUninit := ``AtomSep.stackFrameG_join_bupd_uninit
  stackFrameJoinBupdInit := ``AtomSep.stackFrameG_join_bupd_init
}

@[inline] def StackFrameOps.mkComb (sops : StackFrameOps) (nm : Name) : Expr :=
  match sops.ipmInst? with
  | some instNm => mkApp2 (mkConst nm) (mkConst sops.propTy) (mkConst instNm)
  | none => mkConst nm

@[inline] def StackFrameOps.asCalleeSavedAt? (sops : StackFrameOps) (e : Expr) :
    Option (Expr × Expr) :=
  let c := e.cleanupAnnotations
  match sops.ipmInst? with
  | none =>
    if c.isAppOfArity sops.calleeSavedAt 2 then
      some (c.getArg! 0, c.getArg! 1)
    else none
  | some _ =>
    if c.isAppOfArity sops.calleeSavedAt 4 && (c.getArg! 0).cleanupAnnotations.isConstOf sops.propTy then
      some (c.getArg! 2, c.getArg! 3)
    else none

initialize stackFrameOpsExt : SimplePersistentEnvExtension StackFrameOps (Array StackFrameOps) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun arr entry =>
      if arr.any (fun e => e.propTy == entry.propTy) then arr else arr.push entry
    addImportedFn := fun arrays =>
      arrays.foldl (init := #[]) fun acc a =>
        a.foldl (init := acc) fun acc2 e =>
          if acc2.any (fun x => x.propTy == e.propTy) then acc2 else acc2.push e
  }

/-- Register a `StackFrameOps` backend for `stack_frame split` and `stack_frame join`. -/
def registerStackFrameOps (sops : StackFrameOps) : CoreM Unit :=
  modifyEnv (stackFrameOpsExt.addEntry · sops)

/-- Look up the `StackFrameOps` entry registered for `propTy`. -/
def findStackFrameOpsForProp? (propTy : Name) : CoreM (Option StackFrameOps) := do
  return (stackFrameOpsExt.getState (← getEnv)).find? (fun s => s.propTy == propTy)

/-- Detect both `SepOpsNames` and its paired `StackFrameOps` for a goal type. -/
def detectStackFrameOpsForGoal? (goalTy : Expr) : MetaM (Option (SepOpsNames × StackFrameOps)) := do
  let some ops ← detectSepOpsForGoal? goalTy | return none
  let some sops ← findStackFrameOpsForProp? ops.propTy | return none
  return some (ops, sops)

def bv8Ty : Expr := FocusImpl.bv8Ty
def bv64Ty : Expr := FocusImpl.bv64Ty

def evalNatClosed? (e : Expr) : MetaM (Option Nat) :=
  FocusImpl.evalNatClosed? e

partial def countConcreteListSpine? (xs : Expr) : Option Nat :=
  let c := xs.cleanupAnnotations
  if c.isAppOfArity ``List.nil 1 then
    some 0
  else if c.isAppOfArity ``List.cons 3 then
    (countConcreteListSpine? (c.getArg! 2)).map (· + 1)
  else
    none

/-- Prove `(len, hLen : bs.length = len)` for stack byte chunks (`leBytes*`, `CalleeSavedBytes`, `++`). -/
def proveStackBytesLen? (bs : Expr) (fuel : Nat := 32) :
    MetaM (Option (Nat × Expr)) :=
  FocusImpl.proveChunkByteLength? bs fuel fun c => do
    if c.isAppOfArity ``CalleeSavedBytes 1 then
      let vals := (← instantiateMVars (c.getArg! 0)).cleanupAnnotations
      let k? ← match countConcreteListSpine? vals with
        | some k => Pure.pure (some k)
        | none => evalNatClosed? (← mkAppM ``List.length #[vals])
      if let some k := k? then
        let outLen := 8 * k
        let hCs := mkApp (mkConst ``CalleeSavedBytes_length) vals
        let eqTy ← mkEq (mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty c) (mkNatLit outLen)
        let hDef ← mkExpectedTypeHint hCs eqTy
        return some (outLen, hDef)
    return none

/-- Recognize `(sp - BitVec.ofNat 64 frame)` vs `(sp - BitVec.ofNat 64 rem)` or `base + off`. -/
def asBv64SubConst? (e : Expr) : MetaM (Option (Expr × Nat)) := do
  let c := (← instantiateMVars e).cleanupAnnotations
  if c.isAppOfArity ``HSub.hSub 6 then
    let ty := (c.getArg! 0).cleanupAnnotations
    if ty.isAppOfArity ``BitVec 1 && SepTacImpl.asNatLitVal? (ty.getArg! 0) == some 64 then
      let lhs := c.getArg! 4
      let rhs := c.getArg! 5
      if let some kArg := SepTacImpl.asBv64OfNatArg? rhs then
        if let some k ← evalNatClosed? kArg then
          return some (lhs, k)
  return none

/-- Compute `(off, hEq : candAddr = base + BitVec.ofNat 64 off)` when `candAddr` lies at non-negative
    byte offset `off` above `base`. -/
def matchConstOffsetFromBase? (base candAddr : Expr) : MetaM (Option (Nat × Expr)) := do
  let s0 ← saveState
  if (← SepTacImpl.matchBv64AddrDefEq candAddr base false) then
    let h0 := mkApp (mkConst ``stackFrame_addr_zero) base
    let targetTy ← mkEq candAddr
      (← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)])
    let h0Typed ← mkExpectedTypeHint h0 targetTy
    return some (0, h0Typed)
  restoreState s0
  if let some (offE, isZero, hDec) ← SepTacImpl.decomposeRelOffset? base candAddr then
    if isZero then
      let hSym ← mkEqSymm hDec
      let hZ := mkApp (mkConst ``stackFrame_addr_zero) base
      return some (0, ← mkEqTrans hSym hZ)
    else if let some offN ← evalNatClosed? offE then
      let hSym ← mkEqSymm hDec
      let targetRhs ← mkAppM ``HAdd.hAdd
        #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit offN)]
      let eqTy ← mkEq candAddr targetRhs
      return some (offN, ← mkExpectedTypeHint hSym eqTy)
  if let some (spBase, frameN) ← asBv64SubConst? base then
    if let some (spCand, remN) ← asBv64SubConst? candAddr then
      if remN ≤ frameN && (← SepTacImpl.matchSubexprControlled spBase spCand) then
        let offN := frameN - remN
        let hLe := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatLit offN) (mkNatLit frameN)
          (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
        let hRem := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit remN)
        let hSub := mkApp6 (mkConst ``stackFrame_addr_sub_add_cancel)
          spBase (mkNatLit frameN) (mkNatLit offN) (mkNatLit remN) hLe hRem
        let hSym ← mkEqSymm hSub
        let targetRhs ← mkAppM ``HAdd.hAdd
          #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit offN)]
        let eqTy ← mkEq candAddr targetRhs
        if (← isDefEq (← inferType hSym) eqTy) then
          return some (offN, hSym)
  return none

/-- O(1) kernel proof of `a ≤ b` when `a` and `b` are syntactic `Nat` literals with `a ≤ b`. -/
def mkNatLeLitProof (a b : Expr) : Expr :=
  mkApp3 (mkConst ``Nat.le_of_ble_eq_true) a b
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))

/-- Prove `a ≤ b` on `Nat`: O(1) via `Nat.le_of_ble_eq_true (Eq.refl true)` for concrete literals,
    falling back to `tryCloseSideObligation` only for symbolic or non-literal expressions. -/
def proveNatLeFast (a b : Expr) (tag : Name) : MetaM (Expr × Option MVarId) := do
  if let (some aN, some bN) := (SepTacImpl.asNatLitVal? a, SepTacImpl.asNatLitVal? b) then
    if aN ≤ bN then
      return (mkNatLeLitProof a b, none)
  let leTy ← mkAppM ``LE.le #[a, b]
  let mLe ← mkFreshExprSyntheticOpaqueMVar leTy tag
  let sg? ← SepTacImpl.tryCloseSideObligation mLe.mvarId!
  return (← instantiateMVars mLe, sg?)

/-- Prove `a = b` on `Nat`: O(1) via `Eq.refl` for identical expressions or equal syntactic literals,
    falling back to `tryCloseSideObligation` otherwise. -/
def proveNatEqFast? (a b : Expr) : MetaM (Option Expr) := do
  if a == b then
    return some (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) a)
  if let (some aN, some bN) := (SepTacImpl.asNatLitVal? a, SepTacImpl.asNatLitVal? b) then
    if aN == bN then
      return some (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit aN))
  let eqTy ← mkEq a b
  let mEq ← mkFreshExprSyntheticOpaqueMVar eqTy
  if (← SepTacImpl.tryCloseSideObligation mEq.mvarId!).isNone then
    return some (← instantiateMVars mEq)
  return none

/-- Prove `a + b = sumLit` on `Nat` where `sumLit = mkNatLit (aN + bN)`. -/
def proveNatAddEqFast? (a b sumLit : Expr) : MetaM (Option Expr) := do
  if (SepTacImpl.asNatLitVal? a).isSome && (SepTacImpl.asNatLitVal? b).isSome then
    return some (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) sumLit)
  let addTy ← mkEq (← mkAppM ``HAdd.hAdd #[a, b]) sumLit
  let mAdd ← mkFreshExprSyntheticOpaqueMVar addTy
  if (← SepTacImpl.tryCloseSideObligation mAdd.mvarId!).isNone then
    return some (← instantiateMVars mAdd)
  return none

/-- Prove `a - b = remLit` on `Nat` where `bN ≤ aN` and `remLit = mkNatLit (aN - bN)`. -/
def proveNatSubEqFast? (a b remLit : Expr) : MetaM (Option Expr) := do
  if (SepTacImpl.asNatLitVal? a).isSome && (SepTacImpl.asNatLitVal? b).isSome then
    return some (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) remLit)
  let subTy ← mkEq (← mkAppM ``HSub.hSub #[a, b]) remLit
  let mSub ← mkFreshExprSyntheticOpaqueMVar subTy
  if (← SepTacImpl.tryCloseSideObligation mSub.mvarId!).isNone then
    return some (← instantiateMVars mSub)
  return none

/-- Compute `(nextAddr, hNext : curBase + BitVec.ofNat 64 sz = nextAddr)` folding `(root + c) + sz`. -/
def mkNextSlotAddr (curBase szExpr : Expr) : MetaM (Expr × Expr) := do
  if let some (root, kExpr) := SepTacImpl.asBv64Add? curBase then
    if let some kArg := SepTacImpl.asBv64OfNatArg? kExpr then
      let kN? ← match SepTacImpl.asNatLitVal? kArg with
        | some n => Pure.pure (some n)
        | none => evalNatClosed? kArg
      let szN? ← match SepTacImpl.asNatLitVal? szExpr with
        | some n => Pure.pure (some n)
        | none => evalNatClosed? szExpr
      if let (some kN, some szN) := (kN?, szN?) then
        let sumLit := mkNatLit (kN + szN)
        let nextAddr ← mkAppM ``HAdd.hAdd
          #[root, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) sumLit]
        if let some hAdd ← proveNatAddEqFast? kArg szExpr sumLit then
          let hPrf := mkApp5 (mkConst ``stackFrame_next_addr)
            root kArg szExpr sumLit hAdd
          return (nextAddr, hPrf)
  let nextAddr ← mkAppM ``HAdd.hAdd
    #[curBase, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) szExpr]
  return (nextAddr, mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Ty nextAddr)

/-- Core implementation of `stack_frame split base [sz_1, ..., sz_k]`. -/
def stackFrameSplitCore (mvarId : MVarId) (baseUser : Expr) (sizes : Array Expr) :
    MetaM (List MVarId) := do
  if sizes.isEmpty then
    return [mvarId]
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    let some (ops, sops) ← detectStackFrameOpsForGoal? goalTy
      | throwError "stack_frame split: expected a `Reaches`, `Entails` (`⊢`), or `SepProp` equality goal"
    let some uninitNm := ops.ptsToUninit?
      | throwError "stack_frame split: separation logic `{ops.propTy}` does not register `ptsToUninit`"
    let some preExpr := FocusImpl.getGoalSpatialPreOps? goalTy ops
      | throwError "stack_frame split: expected a `Reaches`, `Entails` (`⊢`), or `SepProp` equality goal"
    let needEq := FocusImpl.isEqPropGoalOps goalTy ops
    let flat ← flattenSepConjOps preExpr ops
    let mut hit? : Option (Expr × Expr) := none
    for atom in flat.atoms do
      if hit?.isNone then
        let c := atom.cleanupAnnotations
        if c.isAppOfArity uninitNm 2 then
          if (← SepTacImpl.matchSubexprControlled (c.getArg! 0) baseUser) then
            hit? := some (c.getArg! 0, c.getArg! 1)
    let some (initBase, initCap) := hit?
      | throwError "stack_frame split: could not find `ptsToUninit {baseUser} _` in spatial precondition"

    let cap264Lit := mkNatLit (2 ^ 64)
    let mut curBase := initBase
    let mut curCap := initCap
    let mut sideGoals : Array MVarId := #[]
    let mut steps : Array (Expr × Expr × Expr × Expr) := #[]
    let mut tail? : Option (Expr × Expr × Expr) := none

    for idx in [0 : sizes.size] do
      let szExpr := sizes[idx]!
      let isLast := idx + 1 == sizes.size
      let szN? ← match SepTacImpl.asNatLitVal? szExpr with
        | some n => Pure.pure (some n)
        | none => evalNatClosed? szExpr
      let capN? ← match SepTacImpl.asNatLitVal? curCap with
        | some n => Pure.pure (some n)
        | none => evalNatClosed? curCap
      let curAtom := mkApp2 (mkConst uninitNm) curBase curCap
      let slotAtom := mkApp2 (mkConst uninitNm) curBase szExpr

      if isLast && szN?.isSome && szN? == capN? then
        if szExpr == curCap then
          if steps.isEmpty then
            return [mvarId]
          let hId :=
            if needEq then
              mkApp2 (mkConst ``Eq.refl [Level.one]) (SepTacImpl.sepPropConstOps ops) curAtom
            else
              mkApp (ops.mkComb ops.entailsRefl) curAtom
          tail? := some (curAtom, curAtom, hId)
          break
        else if let some hEq ← proveNatEqFast? szExpr curCap then
          let hEx := mkApp4 (sops.mkComb sops.stackFrameSplitExact) curBase szExpr curCap hEq
          let hFinal :=
            if needEq then hEx
            else mkApp3 (ops.mkComb ops.entailsOfEq) curAtom slotAtom hEx
          tail? := some (curAtom, slotAtom, hFinal)
          break

      let (hLe, sgLe?) ← proveNatLeFast szExpr curCap `hslot_bound
      if let some sg := sgLe? then
        sideGoals := sideGoals.push sg
      let (remExpr, hRem, remIsZero) ← (do
        if let (some sN, some cN) := (szN?, capN?) then
          if sN ≤ cN then
            let rN := cN - sN
            let rLit := mkNatLit rN
            if let some hR ← proveNatSubEqFast? curCap szExpr rLit then
              return (rLit, hR, rN == 0)
        let subE ← mkAppM ``HSub.hSub #[curCap, szExpr]
        return (subE, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) subE, false))

      if remIsZero then
        let hZero :=
          if needEq then
            mkApp5 (sops.mkComb sops.stackFrameSplitStepZeroEq) curBase szExpr curCap hLe hRem
          else
            mkApp5 (sops.mkComb sops.stackFrameSplitStepZero) curBase szExpr curCap hLe hRem
        tail? := some (curAtom, slotAtom, hZero)
        break

      let (nextAddr, hNext) ← mkNextSlotAddr curBase szExpr
      let remAtom := mkApp2 (mkConst uninitNm) nextAddr remExpr
      let stepPrf ←
        if needEq then
          let (h264, sg264?) ← proveNatLeFast curCap cap264Lit `hcap_264
          if let some sg := sg264? then
            sideGoals := sideGoals.push sg
          Pure.pure (mkAppN (sops.mkComb sops.stackFrameSplitStepEq)
            #[curBase, nextAddr, szExpr, curCap, remExpr, hLe, hRem, h264, hNext])
        else
          Pure.pure (mkAppN (sops.mkComb sops.stackFrameSplitStep)
            #[curBase, nextAddr, szExpr, curCap, remExpr, hLe, hRem, hNext])

      if isLast then
        let rhsAtom := mkApp2 (mkConst ops.sepConj) slotAtom remAtom
        tail? := some (curAtom, rhsAtom, stepPrf)
        break
      else
        steps := steps.push (curAtom, slotAtom, remAtom, stepPrf)
        curBase := nextAddr
        curCap := remExpr

    let some (_, tailRhs, tailPrf) := tail?
      | return mvarId :: sideGoals.toList
    let chainComb := sops.mkComb (if needEq then sops.stackFrameSplitChainEq else sops.stackFrameSplitChain)
    let mut accRhs := tailRhs
    let mut accPrf := tailPrf
    let mut i := steps.size
    while i > 0 do
      i := i - 1
      let (rI, sI, rNext, hI) := steps[i]!
      accPrf := mkApp6 chainComb rI sI rNext accRhs hI accPrf
      accRhs := mkApp2 (mkConst ops.sepConj) sI accRhs

    let gs ← sepRwStepCore mvarId accPrf
    return gs.head! :: (gs.tail ++ sideGoals.toList)

/-- Slot entry discovered for `stack_frame join`. -/
structure JoinSlotInfo where
  off : Nat
  len : Nat
  atom : Expr
  addr : Expr
  hOffset : Expr
  isUninit : Bool
  bs? : Option Expr
  hLen? : Option Expr
  deriving Inhabited

/-- Inspect a spatial atom as an exclusive stack-slot piece `(addr, len, isUninit, bs?, hLen?)`. -/
def inspectStackPieceOps? (atom : Expr) (ops : SepOpsNames) (sops : StackFrameOps) :
    MetaM (Option (Expr × Nat × Bool × Option Expr × Option Expr)) := do
  let c := (← instantiateMVars atom).cleanupAnnotations
  if let some uninitNm := ops.ptsToUninit? then
    if c.isAppOfArity uninitNm 2 then
      if let some n ← evalNatClosed? (c.getArg! 1) then
        if n > 0 then
          return some (c.getArg! 0, n, true, none, none)
  if let some (addr, vals) := sops.asCalleeSavedAt? c then
    let bs := mkApp (mkConst ``CalleeSavedBytes) vals
    if let some (len, hLen) ← proveStackBytesLen? bs 24 then
      if len > 0 then
        return some (addr, len, false, some bs, some hLen)
  if let some (addr, dq, bs) := SepTacImpl.asPtsToOps? c ops then
    if (← SepTacImpl.isFullDfrac dq) then
      if let some (len, hLen) ← proveStackBytesLen? bs 24 then
        if len > 0 then
          return some (addr, len, false, some bs, some hLen)
  return none

/-- Build `(origAtom, hConv : origAtom ⊢ |==> ptsToUninit s.addr s.len)` for an initialized slot. -/
def mkInitSlotConvOps (s : JoinSlotInfo) (ops : SepOpsNames) (sops : StackFrameOps) : Expr × Expr :=
  let c := s.atom.cleanupAnnotations
  let lenLit := mkNatLit s.len
  let hLen := s.hLen?.get!
  if let some (_, vals) := sops.asCalleeSavedAt? c then
    (c, mkApp4 (sops.mkComb sops.stackFrameCalleeSavedToUninitLen) s.addr vals lenLit hLen)
  else
    let bs := s.bs?.get!
    let ptsNm := ops.ptsTo?.get!
    (mkApp3 (mkConst ptsNm) s.addr (mkConst ``Dfrac.full) bs,
     mkApp4 (sops.mkComb sops.stackFramePtsToToUninitLen) s.addr bs lenLit hLen)

/-- Core implementation of `stack_frame join [base]`. -/
def stackFrameJoinCore (mvarId : MVarId) (baseUser? : Option Expr) :
    MetaM (List MVarId) := do
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    let some (ops, sops) ← detectStackFrameOpsForGoal? goalTy
      | throwError "stack_frame join: expected a `Reaches`, `Entails` (`⊢`), or `SepProp` equality goal"
    let some uninitNm := ops.ptsToUninit?
      | throwError "stack_frame join: separation logic `{ops.propTy}` does not register `ptsToUninit`"
    let some preExpr := FocusImpl.getGoalSpatialPreOps? goalTy ops
      | throwError "stack_frame join: expected a `Reaches`, `Entails` (`⊢`), or `SepProp` equality goal"
    let flat ← flattenSepConjOps preExpr ops
    let mut rawPieces : Array (Expr × Expr × Nat × Bool × Option Expr × Option Expr) := #[]
    for atom in flat.atoms do
      if let some (addr, len, isUninit, bs?, hLen?) ← inspectStackPieceOps? atom ops sops then
        rawPieces := rawPieces.push (atom, addr, len, isUninit, bs?, hLen?)
    if rawPieces.isEmpty then
      throwError "stack_frame join: no `ptsToUninit`, `ptsTo _ .full _`, or `CalleeSavedAt` slots found"

    let collectChainAt (baseCand : Expr) : MetaM (Array JoinSlotInfo) := do
      let mut found : Array JoinSlotInfo := #[]
      for (atom, addr, len, isUninit, bs?, hLen?) in rawPieces do
        if let some (off, hOffset) ← matchConstOffsetFromBase? baseCand addr then
          found := found.push { off, len, atom, addr, hOffset, isUninit, bs?, hLen? }
      let sorted := found.qsort (fun a b => a.off < b.off)
      let mut chain : Array JoinSlotInfo := #[]
      let mut curEnd : Nat := 0
      for s in sorted do
        if s.off == curEnd then
          chain := chain.push s
          curEnd := curEnd + s.len
      return chain

    let (chosenBase, slots) ← (do
      if let some bUser := baseUser? then
        let mut baseAtom := bUser
        for (_, addr, _, _, _, _) in rawPieces do
          if (← SepTacImpl.matchSubexprControlled addr bUser) then
            baseAtom := addr
            break
        let ch ← collectChainAt baseAtom
        if ch.isEmpty then
          throwError "stack_frame join: no stack slot starting at `{bUser}` found in spatial precondition"
        return (baseAtom, ch)

      if let some sbNm := ops.stackBelow? then
        for atom in flat.atoms do
          let c := atom.cleanupAnnotations
          if c.isAppOfArity sbNm 2 then
            let sbAddr := c.getArg! 0
            if (← asBv64SubConst? sbAddr).isSome then
              let ch ← collectChainAt sbAddr
              if !ch.isEmpty then
                return (sbAddr, ch)

      let mut bestBase? : Option Expr := none
      let mut bestChain : Array JoinSlotInfo := #[]
      let mut bestBytes : Nat := 0
      let mut interiorCovered : Std.HashSet Expr := {}
      for (_, addr, _, _, _, _) in rawPieces do
        if interiorCovered.contains addr then
          continue
        let ch ← collectChainAt addr
        for idx in [1 : ch.size] do
          interiorCovered := interiorCovered.insert ch[idx]!.addr
        let span := ch.foldl (fun acc s => acc + s.len) 0
        if ch.size > bestChain.size || (ch.size == bestChain.size && span > bestBytes) then
          bestBase? := some addr
          bestChain := ch
          bestBytes := span
      let some bFound := bestBase?
        | throwError "stack_frame join: could not determine stack frame base address"
      return (bFound, bestChain))

    let needsBupd := slots.any (fun s => !s.isUninit)
    if needsBupd && !FocusImpl.supportsBupdUpdateOps goalTy ops then
      throwError "stack_frame join: converting initialized `ptsTo .full` to `ptsToUninit` requires a `Reaches` or `|==>` goal"

    let firstSlot := slots[0]!
    if !needsBupd && slots.size == 1 && firstSlot.addr == chosenBase then
      return [mvarId]

    let cap264Lit := mkNatLit (2 ^ 64)
    let mut sideGoals : Array MVarId := #[]

    let mkPairJoinPrf (accLen : Nat) (s : JoinSlotInfo) : MetaM (Nat × Expr × Option MVarId) := do
      let newTotal := accLen + s.len
      let newTotalLit := mkNatLit newTotal
      let hOut := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) newTotalLit
      let (h264, sg?) ←
        if newTotal ≤ 2 ^ 64 then
          Pure.pure (mkNatLeLitProof newTotalLit cap264Lit, none)
        else
          proveNatLeFast newTotalLit cap264Lit `hframe_264
      let hPair := mkAppN (sops.mkComb sops.stackFrameJoinUninitPair)
        #[chosenBase, s.addr, mkNatLit accLen, mkNatLit s.len, newTotalLit, s.hOffset, hOut, h264]
      return (newTotal, hPair, sg?)

    let mkFirstAddrEq (s0 : JoinSlotInfo) : MetaM Expr := do
      let hZeroAdd := mkApp (mkConst ``stackFrame_addr_zero_fwd) chosenBase
      let hAddrEq ← mkEqTrans s0.hOffset hZeroAdd
      return mkApp4 (sops.mkComb sops.stackFrameUninitAddrEq) s0.addr chosenBase (mkNatLit s0.len) hAddrEq

    let combinedPrf ←
      if !needsBupd then
        let firstLenLit := mkNatLit firstSlot.len
        let firstTarget := mkApp2 (mkConst uninitNm) chosenBase firstLenLit
        let mut accLhs := mkApp2 (mkConst uninitNm) firstSlot.addr firstLenLit
        let mut accTarget := firstTarget
        let mut accLen := firstSlot.len
        let mut accPrf? : Option Expr ←
          if firstSlot.addr == chosenBase then
            Pure.pure none
          else
            some <$> mkFirstAddrEq firstSlot
        for idx in [1 : slots.size] do
          let s := slots[idx]!
          let sAtom := mkApp2 (mkConst uninitNm) s.addr (mkNatLit s.len)
          let (newTotal, hPair, sg?) ← mkPairJoinPrf accLen s
          if let some sg := sg? then
            sideGoals := sideGoals.push sg
          let newTarget := mkApp2 (mkConst uninitNm) chosenBase (mkNatLit newTotal)
          let nextPrf := match accPrf? with
            | none => hPair
            | some hAcc =>
              mkApp6 (sops.mkComb sops.stackFrameJoinEqStep) accLhs accTarget sAtom newTarget hAcc hPair
          accLhs := mkApp2 (mkConst ops.sepConj) accLhs sAtom
          accTarget := newTarget
          accLen := newTotal
          accPrf? := some nextPrf
        Pure.pure accPrf?.get!
      else
        let firstLenLit := mkNatLit firstSlot.len
        let firstTarget := mkApp2 (mkConst uninitNm) chosenBase firstLenLit
        let (accLhs0, accPrf0) ←
          if firstSlot.isUninit then
            let u0 := mkApp2 (mkConst uninitNm) firstSlot.addr firstLenLit
            if firstSlot.addr == chosenBase then
              Pure.pure (u0, mkApp (sops.mkComb sops.bupdIntro) u0)
            else
              let hEq ← mkFirstAddrEq firstSlot
              Pure.pure (u0, mkApp3 (sops.mkComb sops.stackFrameBupdOfEq) u0 firstTarget hEq)
          else
            let (orig0, hConv0) := mkInitSlotConvOps firstSlot ops sops
            if firstSlot.addr == chosenBase then
              Pure.pure (orig0, hConv0)
            else
              let u0 := mkApp2 (mkConst uninitNm) firstSlot.addr firstLenLit
              let hEq ← mkFirstAddrEq firstSlot
              Pure.pure (orig0, mkApp5 (sops.mkComb sops.stackFrameBupdRhsEq) orig0 u0 firstTarget hConv0 hEq)
        let mut accLhs := accLhs0
        let mut accTarget := firstTarget
        let mut accLen := firstSlot.len
        let mut accPrf := accPrf0
        for idx in [1 : slots.size] do
          let s := slots[idx]!
          let uAtom := mkApp2 (mkConst uninitNm) s.addr (mkNatLit s.len)
          let (newTotal, hPair, sg?) ← mkPairJoinPrf accLen s
          if let some sg := sg? then
            sideGoals := sideGoals.push sg
          let newTarget := mkApp2 (mkConst uninitNm) chosenBase (mkNatLit newTotal)
          if s.isUninit then
            accPrf := mkApp6 (sops.mkComb sops.stackFrameJoinBupdUninit)
              accLhs accTarget uAtom newTarget accPrf hPair
            accLhs := mkApp2 (mkConst ops.sepConj) accLhs uAtom
          else
            let (origS, hConvS) := mkInitSlotConvOps s ops sops
            accPrf := mkAppN (sops.mkComb sops.stackFrameJoinBupdInit)
              #[accLhs, accTarget, origS, uAtom, newTarget, accPrf, hConvS, hPair]
            accLhs := mkApp2 (mkConst ops.sepConj) accLhs origS
          accTarget := newTarget
          accLen := newTotal
        Pure.pure accPrf

    let gs ← sepRwStepCore mvarId combinedPrf
    return gs.head! :: (gs.tail ++ sideGoals.toList)

end AtomSep.StackFrameImpl

namespace AtomSep

open Lean Elab Tactic

/-- `stack_frame split <base> [sz_1, ..., sz_k]` splits `ptsToUninit <base> total` into contiguous
    `ptsToUninit (<base> + off_i) sz_i` slots (plus any remaining tail `total - sum(sz_i)` when
    `sum(sz_i) < total`) in `Reaches`, `⊢`, or `SepProp` `=` goals.

    - **When to use:** Run after `sym_stack_alloc N` to carve dedicated stack slots for indirect
      return (`sret` / `AbiSpec.sretBytes`) buffers, stack out-pointers passed to `sym_call`, or
      local spill slots before non-canonical store accesses.
    - **Pitfall:** Each `sz_i` must be `Nat` with `sum(sz_i) ≤ total`; pair with `stack_frame join`
      at function epilogue before `sym_stack_free` and `sym_ret`. -/
syntax (name := stackFrameSplitTac)
  "stack_frame " "split " colGt term:max ppSpace "[" term,* "]" : tactic

/-- `stack_frame join [<base>]` collects all contiguous stack slots starting at `<base>` (or an
    auto-detected `sp - N` base) — including initialized `ptsTo ... .full`, `ptsToU8..U128 ... .full`,
    `CalleeSavedAt`, `CalleeSavedSlots`, and `ptsToUninit` — reclaims initialized slots via
    `ptsTo_uninit_of_full` (`|==>`), and merges them into one `ptsToUninit <base> totalSz` ready for
    `sym_stack_free`.

    **Note:** When reclaiming initialized slots (`ptsTo` / `CalleeSavedAt`), the goal must support
    basic updates (`Reaches` or `LHS ⊢ |==> RHS`). -/
syntax (name := stackFrameJoinTac)
  "stack_frame " "join" (ppSpace colGt term:max)? : tactic

@[tactic stackFrameSplitTac]
def evalStackFrameSplit : Tactic := fun stx => do
  match stx with
  | `(tactic| stack_frame split $baseStx [ $[$szStxs],* ]) =>
    withMainContext do
      let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
      let baseE ← elabTermEnsuringType baseStx bv64
      let mut sizes : Array Expr := #[]
      for sStx in szStxs do
        sizes := sizes.push (← elabTermEnsuringType sStx (mkConst ``Nat))
      let gs ← StackFrameImpl.stackFrameSplitCore (← getMainGoal) baseE sizes
      replaceMainGoal gs
  | _ => throwUnsupportedSyntax

@[tactic stackFrameJoinTac]
def evalStackFrameJoin : Tactic := fun stx => do
  match stx with
  | `(tactic| stack_frame join) =>
    withMainContext do
      let gs ← StackFrameImpl.stackFrameJoinCore (← getMainGoal) none
      replaceMainGoal gs
  | `(tactic| stack_frame join $baseStx) =>
    withMainContext do
      let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
      let baseE ← elabTermEnsuringType baseStx bv64
      let gs ← StackFrameImpl.stackFrameJoinCore (← getMainGoal) (some baseE)
      replaceMainGoal gs
  | _ => throwUnsupportedSyntax

end AtomSep

end
