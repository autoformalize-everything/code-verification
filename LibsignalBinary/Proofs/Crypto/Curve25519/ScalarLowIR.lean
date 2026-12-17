/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec.IR.WP
public import ProofLib.VDec.IR.Tactics
public import ProofLib.VDec.IR.SimdLib
public import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase
public meta import Lean
public meta import ProofLib.VDec.IR.Tactics

/-!
# Shared V1 `LowIR` Pure-Op Binder & `VDec` AdvSIMD Lemmas (`ScalarLowIR`)

Consolidates the straight-line V1 `LowIR` block-entry and pure-op binder tactics
(`ir_enter_rev`, `ir_bind_pure`) and the 13 `VDec.IR` AdvSIMD `ushl.2d` / `dup.2d` / `ins.d`
packing lemmas shared across `Scalar52Mont`, `ScalarReduce`, and `ScalarWide`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.ScalarLowIR

open AtomSep (SepProp)
open VDec.IR (
  IRFn BasicBlock CalleeEnv AllocaId BlockId Val PureOp Op IRReaches wpOps wpTerm
  evalPureOp envGetList wpOps_pure_intro_eq evalSimdInsDupVecVal evalSimdThreeSameVal
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase (
  lane64_append64_0 lane64_append64_1 lane64_zipSimdLanes_64
  append_zero64_ushr_trunc64 zext128_eq_append
)

/-! ## 1. Shared `VDec.IR` AdvSIMD `dup`, `ins`, & `ushl.2d` Packing Lemmas -/

theorem evalDup2d_eq (x : BitVec 64) :
    evalSimdInsDupVecVal true false 8#5 1#4 (0#64 ++ x) 0#128 = x ++ x := by
  rw [← zext128_eq_append]
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  rw [VDec.IR.lane64_evalSimdInsDupVecVal_dup_gpr (by decide) _ _ hi]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [lane64_append64_0]; bv_bits
  · rw [lane64_append64_1]; bv_bits

theorem evalIns2d1_eq (x a1 a0 : BitVec 64) :
    evalSimdInsDupVecVal true false 24#5 3#4 (0#64 ++ x) (a1 ++ a0) = x ++ a0 := by
  rw [← zext128_eq_append, VDec.IR.evalSimdInsDupVecVal_ins_gpr]
  change Arm64.setSimdLane (a1 ++ a0) 64 1 (x.zeroExtend 128) = x ++ a0
  dsimp only [Arm64.setSimdLane]
  have hm : ((1#128 <<< 64) - 1#128) = 0xffffffffffffffff#128 := rfl
  rw [hm]; bv_bits

theorem evalUshl2d_eq (a1 a0 : BitVec 64) (c : BitVec 128) (sh1 sh0 : Nat)
    (h0 : ((0#64 ++ c.truncate 64 : BitVec 128).truncate 8).toInt = -(sh0 : Int) := by decide)
    (h1 : ((0#64 ++ (c >>> 64).truncate 64 : BitVec 128).truncate 8).toInt = -(sh1 : Int) := by decide)
    (hs0 : sh0 < 64 := by decide) (hs1 : sh1 < 64 := by decide) :
    evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) c 0#128 = (a1 >>> sh1) ++ (a0 >>> sh0) := by
  have hc : c = (c >>> 64).truncate 64 ++ c.truncate 64 := by bv_bits
  conv => lhs; rw [hc]
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  have hm : ((1#128 <<< 64) - 1#128) = 0xffffffffffffffff#128 := rfl
  have hl : ∀ (a k : BitVec 64) (sh : Nat),
      ((0#64 ++ k : BitVec 128).truncate 8).toInt = -(sh : Int) → sh < 64 →
      ((if ((0#64 ++ k : BitVec 128).truncate 8).toInt ≥ 0 then
          if ((0#64 ++ k : BitVec 128).truncate 8).toInt.toNat ≥ 64 then 0#128
          else ((0#64 ++ a : BitVec 128) <<< ((0#64 ++ k : BitVec 128).truncate 8).toInt.toNat) &&&
            0xffffffffffffffff#128
        else
          if (-((0#64 ++ k : BitVec 128).truncate 8).toInt).toNat ≥ 64 then 0#128
          else (0#64 ++ a : BitVec 128) >>> (-((0#64 ++ k : BitVec 128).truncate 8).toInt).toNat).truncate 64) =
      a >>> sh := by
    intro a k sh hk hlt; rw [hk]
    by_cases hsh0 : sh = 0
    · subst hsh0
      have hz : (-((0 : Nat) : Int)) = 0 := rfl
      rw [hz]; simp only [ge_iff_le, Int.le_refl, ↓reduceIte, Int.toNat_zero, show ¬(64 ≤ 0) by omega,
        BitVec.shiftLeft_zero, BitVec.ushiftRight_zero]; bv_bits
    · have hneg : ¬(-(sh : Int) ≥ 0) := by omega
      have hnat : (- -(sh : Int)).toNat = sh := by omega
      simp only [hneg, ↓reduceIte, hnat, show ¬(64 ≤ sh) by omega, append_zero64_ushr_trunc64]
  dsimp only [evalSimdThreeSameVal]
  have h64 : (8 <<< (3#2 : BitVec 2).toNat) = 64 := rfl
  simp only [show (8#5 == 3#5) = false from rfl, show ((3#2 == 3#2) && !true) = false from rfl,
    show (8#5 == 16#5) = false from rfl, show (8#5 == 17#5) = false from rfl,
    show (8#5 == 7#5) = false from rfl, show (8#5 == 6#5) = false from rfl,
    show (8#5 == 8#5) = true from rfl, Bool.false_eq_true, Bool.true_or, ↓reduceIte, h64, hm]
  rw [lane64_zipSimdLanes_64 a1 a0 ((c >>> 64).truncate 64) (c.truncate 64) _ hi]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [↓reduceIte, lane64_append64_0]; exact hl a0 _ sh0 h0 hs0
  · simp only [show (1 : Nat) ≠ 0 by omega, ↓reduceIte, lane64_append64_1]; exact hl a1 _ sh1 h1 hs1

theorem ushl_vdec_4_0 (a1 a0 : BitVec 64) :
    evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xfffffffffffffffc0000000000000000#128 0#128 =
      (a1 >>> 4) ++ a0 := by simpa using evalUshl2d_eq a1 a0 _ 4 0
theorem ushl_vdec_0_44 (a1 a0 : BitVec 64) :
    evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0x0000000000000000ffffffffffffffd4#128 0#128 =
      a1 ++ (a0 >>> 44) := by simpa using evalUshl2d_eq a1 a0 _ 0 44
theorem ushl_vdec_16_8 (a1 a0 : BitVec 64) :
    evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xfffffffffffffff0fffffffffffffff8#128 0#128 =
      (a1 >>> 16) ++ (a0 >>> 8) := evalUshl2d_eq a1 a0 _ 16 8
theorem ushl_vdec_36_28 (a1 a0 : BitVec 64) :
    evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xffffffffffffffdcffffffffffffffe4#128 0#128 =
      (a1 >>> 36) ++ (a0 >>> 28) := evalUshl2d_eq a1 a0 _ 36 28
theorem ushl_vdec_20_12 (a1 a0 : BitVec 64) :
    evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xffffffffffffffecfffffffffffffff4#128 0#128 =
      (a1 >>> 20) ++ (a0 >>> 12) := evalUshl2d_eq a1 a0 _ 20 12
theorem ushl_vdec_24_16 (a1 a0 : BitVec 64) :
    evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xffffffffffffffe8fffffffffffffff0#128 0#128 =
      (a1 >>> 24) ++ (a0 >>> 16) := evalUshl2d_eq a1 a0 _ 24 16
theorem ushl_vdec_8_0 (a1 a0 : BitVec 64) :
    evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xfffffffffffffff80000000000000000#128 0#128 =
      (a1 >>> 8) ++ a0 := by simpa using evalUshl2d_eq a1 a0 _ 8 0
theorem ushl_vdec_40_32 (a1 a0 : BitVec 64) :
    evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xffffffffffffffd8ffffffffffffffe0#128 0#128 =
      (a1 >>> 40) ++ (a0 >>> 32) := evalUshl2d_eq a1 a0 _ 40 32
theorem ushl_vdec_0_40 (a1 a0 : BitVec 64) :
    evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0x0000000000000000ffffffffffffffd8#128 0#128 =
      a1 ++ (a0 >>> 40) := by simpa using evalUshl2d_eq a1 a0 _ 0 40
theorem ushl_vdec_32_24 (a1 a0 : BitVec 64) :
    evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xffffffffffffffe0ffffffffffffffe8#128 0#128 =
      (a1 >>> 32) ++ (a0 >>> 24) := evalUshl2d_eq a1 a0 _ 32 24
theorem ushl_vdec_28_20 (a1 a0 : BitVec 64) :
    evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xffffffffffffffe4ffffffffffffffec#128 0#128 =
      (a1 >>> 28) ++ (a0 >>> 20) := evalUshl2d_eq a1 a0 _ 28 20
theorem ushl_vdec_12_4 (a1 a0 : BitVec 64) :
    evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xfffffffffffffff4fffffffffffffffc#128 0#128 =
      (a1 >>> 12) ++ (a0 >>> 4) := evalUshl2d_eq a1 a0 _ 12 4
theorem ushl_vdec_44_36 (a1 a0 : BitVec 64) :
    evalSimdThreeSameVal true true 3#2 8#5 (a1 ++ a0) 0xffffffffffffffd4ffffffffffffffdc#128 0#128 =
      (a1 >>> 44) ++ (a0 >>> 36) := evalUshl2d_eq a1 a0 _ 44 36

theorem ubfm64_48_51_eq (x : BitVec 64) :
    Arm64.evalBitfield .W64 .UBFM 0#64 x 48 51 = (x >>> 48) &&& 15#64 := by
  have h1 : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true := rfl
  have h2 : (51 : Nat) ≥ 48 := by decide
  simp [Arm64.evalBitfield, h1, h2]

/-! ## 2. Straight-Line V1 `LowIR` Pure-Op Binder (`ir_enter_rev`, `ir_bind_pure`) -/

theorem irReaches_step_env {fn : IRFn} {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {bid : BlockId} {args env : List Val} {P : SepProp}
    {blk : BasicBlock} (hblk : fn.blocks[bid]? = some blk) (henv : args.reverse = env)
    (h : wpOps callees ab blk.ops env P
      (fun e Q => wpTerm callees
        (fun nextBid nextArgs P' => IRReaches fn callees ab post nextBid nextArgs P' tailPost)
        (fun rv Q' => Q' ⊢ post rv) blk.term e Q fn.allocas ab (fun rv Q' => Q' ⊢ tailPost rv))) :
    IRReaches fn callees ab post bid args P tailPost := by
  subst henv; exact IRReaches.step hblk h

theorem wpOps_pure_bind64 {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {op : PureOp} {args : List Nat} {rest : List Op} {env : List Val}
    {P : SepProp} {k : List Val → SepProp → Prop} {rhs : BitVec 64}
    (heq : evalPureOp callees.symAddr ab op (envGetList env args) = .i64 rhs)
    (h : ∀ v : BitVec 64, v = rhs → wpOps callees ab rest (.i64 v :: env) P k) :
    wpOps callees ab (.pure op args :: rest) env P k :=
  wpOps_pure_intro_eq heq (h rhs rfl)

theorem wpOps_pure_val {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {op : PureOp} {args : List Nat} {rest : List Op} {env : List Val}
    {P : SepProp} {k : List Val → SepProp → Prop} {v : Val}
    (heq : evalPureOp callees.symAddr ab op (envGetList env args) = v)
    (h : wpOps callees ab rest (v :: env) P k) :
    wpOps callees ab (.pure op args :: rest) env P k :=
  wpOps_pure_intro_eq heq h

theorem ubfm64_20_51_eq (x : BitVec 64) :
    Arm64.evalBitfield .W64 .UBFM 0#64 x 20 51 = (x >>> 20) &&& 0xffff_ffff#64 := by
  have h1 : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true := rfl
  have h2 : (51 : Nat) ≥ 20 := by decide
  simp [Arm64.evalBitfield, h1, h2]

theorem csinc64_cc_eq_adcVal (a : BitVec 64) (f : Arm64.PState) :
    (if Arm64.ConditionHolds .CC f then a else a + 1#64) = AtomSep.adcVal a 0#64 f.c := by
  cases f; rename_i _ _ c _; cases c
  · simp [Arm64.ConditionHolds, AtomSep.adcVal, AtomSep.AddWithCarry]
  · simp only [Arm64.ConditionHolds, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      AtomSep.adcVal, AtomSep.AddWithCarry]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

theorem eq_i64_of_eq {a b : BitVec 64} (h : a = b) : Val.i64 a = Val.i64 b := congrArg Val.i64 h
theorem eq_i32_of_eq {a b : BitVec 32} (h : a = b) : Val.i32 a = Val.i32 b := congrArg Val.i32 h
theorem bv64_zero_or (x : BitVec 64) : 0#64 ||| x = x := BitVec.zero_or
theorem bv64_and_lit (a b c : BitVec 64) (h : (a &&& b == c) = true) : a &&& b = c := beq_iff_eq.mp h
theorem bv64_or_lit (a b c : BitVec 64) (h : (a ||| b == c) = true) : a ||| b = c := beq_iff_eq.mp h
theorem bv32_and_lit (a b c : BitVec 32) (h : (a &&& b == c) = true) : a &&& b = c := beq_iff_eq.mp h
theorem bv32_or_lit (a b c : BitVec 32) (h : (a ||| b == c) = true) : a ||| b = c := beq_iff_eq.mp h
theorem bv_zext32_lit (a : BitVec 32) (c : BitVec 64)
    (h : (a.zeroExtend 64 == c) = true) : a.zeroExtend 64 = c := beq_iff_eq.mp h

open Lean Meta Elab Tactic

private meta partial def getNatLit? (e : Expr) : Option Nat :=
  match e.cleanupAnnotations with
  | .lit (.natVal n) => some n
  | e => if e.isConstOf ``Nat.zero then some 0
    else if e.isAppOfArity ``Nat.succ 1 then (getNatLit? e.appArg!).map (· + 1)
    else if e.isAppOfArity ``OfNat.ofNat 3 then getNatLit? (e.getArg! 1) else none

private meta def getBvLit? (w : Nat) (e : Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  if (e.isAppOfArity ``BitVec.ofNat 2 && getNatLit? (e.getArg! 0) == some w) ||
      e.isAppOfArity ``OfNat.ofNat 3 then
    (getNatLit? (e.getArg! 1)).map (· % (2 ^ w))
  else none

private meta partial def flattenEnv (e : Expr) : List Expr :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``List.cons 3 then e.getArg! 1 :: flattenEnv (e.getArg! 2)
  else if e.isAppOfArity ``List.reverse 2 then (flattenEnv (e.getArg! 1)).reverse else []

private meta partial def getNatList? (e : Expr) : Option (List Nat) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``List.nil 1 then some []
  else if e.isAppOfArity ``List.cons 3 then
    match getNatLit? (e.getArg! 1), getNatList? (e.getArg! 2) with
    | some n, some r => some (n :: r) | _, _ => none
  else none

private meta partial def unfoldLets (e : Expr) : Expr :=
  match e.cleanupAnnotations with
  | .letE _ _ v b _ => unfoldLets (b.instantiate1 (unfoldLets v))
  | .app f a => .app (unfoldLets f) (unfoldLets a)
  | e => e

private meta def mkBv (w n : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)
private meta def mkRefl (ty e : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) ty e
private meta def mkTrueRefl : Expr := mkRefl (mkConst ``Bool) (mkConst ``Bool.true)

private meta def stepBindPureOne (bTag idx : Nat) : TacticM Bool := withMainContext do
  let g ← getMainGoal
  let gTy := (← instantiateMVars (← g.getType)).cleanupAnnotations
  if !gTy.isAppOfArity ``VDec.IR.wpOps 6 then return false
  let callees := gTy.getArg! 0; let ab := gTy.getArg! 1
  let ops := (gTy.getArg! 2).cleanupAnnotations
  let env := gTy.getArg! 3; let P := gTy.getArg! 4; let k := gTy.getArg! 5
  if !ops.isAppOfArity ``List.cons 3 then return false
  let op := (ops.getArg! 1).cleanupAnnotations; let rest := ops.getArg! 2
  if !op.isAppOfArity ``VDec.IR.Op.pure 2 then return false
  let po := (op.getArg! 0).cleanupAnnotations; let argsE := op.getArg! 1
  let some idxs := getNatList? argsE | return false
  let envList := flattenEnv env
  let some vals := idxs.mapM (fun i => envList[i]?) | return false
  let valTy := mkConst ``VDec.IR.Val; let bv64Ty := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let mkCons (v : Expr) := mkApp3 (mkConst ``List.cons [0]) valTy v env
  let finishVal (v heq : Expr) : TacticM Bool := do
    let next ← mkFreshExprSyntheticOpaqueMVar
      (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab rest (mkCons v) P k)
    g.assign (mkAppN (mkConst ``wpOps_pure_val)
      #[callees, ab, po, argsE, rest, env, P, k, v, heq, next])
    setGoals [next.mvarId!]; return true
  let finishBind64 (rhs heq : Expr) : TacticM Bool := do
    let vName := Name.mkSimple s!"v{bTag}_{idx}"; let hvName := Name.mkSimple s!"hv{bTag}_{idx}"
    let nextTy ← withLocalDeclD vName bv64Ty fun v =>
      withLocalDeclD hvName (mkApp3 (mkConst ``Eq [1]) bv64Ty v rhs) fun hv =>
        mkForallFVars #[v, hv] (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab rest
          (mkCons (mkApp (mkConst ``VDec.IR.Val.i64) v)) P k)
    let next ← mkFreshExprSyntheticOpaqueMVar nextTy
    g.assign (mkAppN (mkConst ``wpOps_pure_bind64)
      #[callees, ab, po, argsE, rest, env, P, k, rhs, heq, next])
    let (_, g') ← next.mvarId!.introN 2 [vName, hvName]; setGoals [g']; return true
  let un (ctor fallback : Name) (v : Expr) : Expr :=
    let vc := v.cleanupAnnotations
    if vc.isAppOfArity ctor 1 then vc.appArg! else mkApp (mkConst fallback) v
  let un64 := un ``VDec.IR.Val.i64 ``VDec.IR.Val.as64
  let un32 := un ``VDec.IR.Val.i32 ``VDec.IR.Val.as32
  let foldLit (w : Nat) (valCtor eqLem litLem opName : Name) (fn : Nat → Nat → Nat) (a b : Expr) :
      TacticM (Option Bool) := do
    let (some an, some bn) := (getBvLit? w a, getBvLit? w b) | return none
    let c := mkBv w (fn an bn)
    return some (← finishVal (mkApp (mkConst valCtor) c)
      (mkApp3 (mkConst eqLem) (← mkAppM opName #[a, b]) c
        (mkApp4 (mkConst litLem) a b c mkTrueRefl)))
  if po.isAppOfArity ``VDec.IR.PureOp.const64 1 then
    let v := mkApp (mkConst ``VDec.IR.Val.i64) po.appArg!; return ← finishVal v (mkRefl valTy v)
  if po.isAppOfArity ``VDec.IR.PureOp.const32 1 then
    let v := mkApp (mkConst ``VDec.IR.Val.i32) po.appArg!; return ← finishVal v (mkRefl valTy v)
  if po.isConstOf ``VDec.IR.PureOp.and64 then
    let v0 :: v1 :: _ := vals | return false
    let a := un64 v0; let b := un64 v1
    if let some r ← foldLit 64 ``VDec.IR.Val.i64 ``eq_i64_of_eq ``bv64_and_lit ``HAnd.hAnd (· &&& ·) a b then
      return r
    let rhs ← mkAppM ``HAnd.hAnd #[a, b]
    return ← finishBind64 rhs (mkRefl valTy (mkApp (mkConst ``VDec.IR.Val.i64) rhs))
  if po.isConstOf ``VDec.IR.PureOp.or64 then
    let v0 :: v1 :: _ := vals | return false
    let a := un64 v0; let b := un64 v1
    if let some r ← foldLit 64 ``VDec.IR.Val.i64 ``eq_i64_of_eq ``bv64_or_lit ``HOr.hOr (· ||| ·) a b then
      return r
    if getBvLit? 64 a == some 0 then
      return ← finishVal (mkApp (mkConst ``VDec.IR.Val.i64) b)
        (mkApp3 (mkConst ``eq_i64_of_eq) (← mkAppM ``HOr.hOr #[a, b]) b
          (mkApp (mkConst ``bv64_zero_or) b))
    let rhs ← mkAppM ``HOr.hOr #[a, b]
    return ← finishBind64 rhs (mkRefl valTy (mkApp (mkConst ``VDec.IR.Val.i64) rhs))
  if po.isConstOf ``VDec.IR.PureOp.and32 then
    let v0 :: v1 :: _ := vals | return false
    if let some r ← foldLit 32 ``VDec.IR.Val.i32 ``eq_i32_of_eq ``bv32_and_lit ``HAnd.hAnd
        (· &&& ·) (un32 v0) (un32 v1) then return r
  if po.isConstOf ``VDec.IR.PureOp.or32 then
    let v0 :: v1 :: _ := vals | return false
    if let some r ← foldLit 32 ``VDec.IR.Val.i32 ``eq_i32_of_eq ``bv32_or_lit ``HOr.hOr
        (· ||| ·) (un32 v0) (un32 v1) then return r
  if po.isConstOf ``VDec.IR.PureOp.zext32to64 then
    let v0 :: _ := vals | return false
    let a := un32 v0
    if let some an := getBvLit? 32 a then
      let c := mkBv 64 an
      return ← finishVal (mkApp (mkConst ``VDec.IR.Val.i64) c)
        (mkApp3 (mkConst ``eq_i64_of_eq)
          (mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 32) (mkNatLit 64) a) c
          (mkApp3 (mkConst ``bv_zext32_lit) a c mkTrueRefl))
    let rhs := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 32) (mkNatLit 64) a
    return ← finishBind64 rhs (mkRefl valTy (mkApp (mkConst ``VDec.IR.Val.i64) rhs))
  if po.isConstOf ``VDec.IR.PureOp.trunc64to32 then
    let v0 :: _ := vals | return false
    let v := mkApp (mkConst ``VDec.IR.Val.i32)
      (mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 32) (un64 v0))
    return ← finishVal v (mkRefl valTy v)
  if po.isConstOf ``VDec.IR.PureOp.addFlags64 then
    let v0 :: v1 :: _ := vals | return false
    let v := mkApp (mkConst ``VDec.IR.Val.flags)
      (mkApp3 (mkConst ``AtomSep.addPState) (mkNatLit 64) (un64 v0) (un64 v1))
    return ← finishVal v (mkRefl valTy v)
  if po.isAppOfArity ``VDec.IR.PureOp.ubfm64 2 &&
      getNatLit? (po.getArg! 0) == some 20 && getNatLit? (po.getArg! 1) == some 51 then
    let v0 :: _ := vals | return false
    let x := un64 v0
    let lhs := mkAppN (mkConst ``Arm64.evalBitfield)
      #[mkConst ``Arm64.RegWidth.W64, mkConst ``Arm64.BitfieldOp.UBFM, mkBv 64 0, x,
        mkNatLit 20, mkNatLit 51]
    let rhs ← mkAppM ``HAnd.hAnd #[← mkAppM ``HShiftRight.hShiftRight #[x, mkNatLit 20], mkBv 64 0xffffffff]
    return ← finishBind64 rhs
      (mkApp3 (mkConst ``eq_i64_of_eq) lhs rhs (mkApp (mkConst ``ubfm64_20_51_eq) x))
  if po.isAppOfArity ``VDec.IR.PureOp.csinc64 1 &&
      (po.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.CondCode.CC then
    let v0 :: _ :: v2 :: _ := vals | return false
    let a := un64 v0; let ps := un ``VDec.IR.Val.flags ``VDec.IR.Val.asFlags v2
    let cc := mkApp2 (mkConst ``Arm64.ConditionHolds) (mkConst ``Arm64.CondCode.CC) ps
    let lhs := mkAppN (mkConst ``ite [1])
      #[bv64Ty, mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) cc (mkConst ``Bool.true),
        mkApp2 (mkConst ``instDecidableEqBool) cc (mkConst ``Bool.true),
        a, ← mkAppM ``HAdd.hAdd #[a, mkBv 64 1]]
    let rhs := mkApp4 (mkConst ``AtomSep.adcVal) (mkNatLit 64) a (mkBv 64 0)
      (mkApp (mkConst ``Arm64.PState.c) ps)
    return ← finishBind64 rhs
      (mkApp3 (mkConst ``eq_i64_of_eq) lhs rhs (mkApp2 (mkConst ``csinc64_cc_eq_adcVal) a ps))
  let rhs? : Option Expr ←
    if po.isConstOf ``VDec.IR.PureOp.add64 then
      match vals with
      | v0 :: v1 :: _ => pure (some (← mkAppM ``HAdd.hAdd #[un64 v0, un64 v1]))
      | _ => pure none
    else if po.isConstOf ``VDec.IR.PureOp.sub64 then
      match vals with
      | v0 :: v1 :: _ => pure (some (← mkAppM ``HSub.hSub #[un64 v0, un64 v1]))
      | _ => pure none
    else if po.isConstOf ``VDec.IR.PureOp.mul64 then
      match vals with
      | v0 :: v1 :: _ => pure (some (← mkAppM ``HMul.hMul #[un64 v0, un64 v1]))
      | _ => pure none
    else if po.isConstOf ``VDec.IR.PureOp.umulh then
      match vals with
      | v0 :: v1 :: _ =>
        let p ← mkAppM ``HMul.hMul
          #[mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 64) (mkNatLit 128) (un64 v0),
            mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 64) (mkNatLit 128) (un64 v1)]
        pure (some (mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 128) (mkNatLit 64)
          (← mkAppM ``HShiftRight.hShiftRight #[p, mkNatLit 64])))
      | _ => pure none
    else if po.isConstOf ``VDec.IR.PureOp.adc64 then
      match vals with
      | v0 :: v1 :: v2 :: _ =>
        let ps := un ``VDec.IR.Val.flags ``VDec.IR.Val.asFlags v2
        pure (some (mkApp4 (mkConst ``AtomSep.adcVal) (mkNatLit 64) (un64 v0) (un64 v1)
          (mkApp (mkConst ``Arm64.PState.c) ps)))
      | _ => pure none
    else if po.isAppOfArity ``VDec.IR.PureOp.extr64 1 then
      match vals, getNatLit? po.appArg! with
      | v0 :: v1 :: _, some sh =>
        let app ← mkAppM ``HAppend.hAppend #[un64 v0, un64 v1]
        pure (some (mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 128) (mkNatLit 64)
          (← mkAppM ``HShiftRight.hShiftRight #[app, mkNatLit (sh % 64)])))
      | _, _ => pure none
    else if po.isAppOfArity ``VDec.IR.PureOp.lsr64Imm 1 then
      match vals, getNatLit? po.appArg! with
      | v0 :: _, some sh =>
        pure (some (← mkAppM ``HShiftRight.hShiftRight #[un64 v0, mkNatLit (sh % 64)]))
      | _, _ => pure none
    else if po.isAppOfArity ``VDec.IR.PureOp.shl64Imm 1 then
      match vals, getNatLit? po.appArg! with
      | v0 :: _, some sh =>
        pure (some (← mkAppM ``HShiftLeft.hShiftLeft #[un64 v0, mkNatLit (sh % 64)]))
      | _, _ => pure none
    else if po.isAppOfArity ``VDec.IR.PureOp.asr64Imm 1 then
      match vals, getNatLit? po.appArg! with
      | v0 :: _, some sh =>
        pure (some (mkApp3 (mkConst ``BitVec.sshiftRight) (mkNatLit 64) (un64 v0)
          (mkNatLit (sh % 64))))
      | _, _ => pure none
    else if po.isConstOf ``VDec.IR.PureOp.zext8to64 then
      match vals with
      | v0 :: _ =>
        pure (some (mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 8) (mkNatLit 64)
          (mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 8) (un64 v0))))
      | _ => pure none
    else pure none
  if let some rhs := rhs? then
    return ← finishBind64 rhs (mkRefl valTy (mkApp (mkConst ``VDec.IR.Val.i64) rhs))
  return false

elab "ir_enter_rev " blkId:ident : tactic => withMainContext do
  let g ← getMainGoal
  let gTy := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let (fn, callees, ab, post, tailPost, bidE, args, P) ←
    if gTy.isAppOfArity ``VDec.IR.IRReaches 8 then
      pure (gTy.getArg! 0, gTy.getArg! 1, gTy.getArg! 2, gTy.getArg! 3,
            gTy.getArg! 7, gTy.getArg! 4, gTy.getArg! 5, gTy.getArg! 6)
    else if gTy.isAppOfArity ``VDec.IR.IRReachesCore 8 then
      pure (gTy.getArg! 0, gTy.getArg! 1, gTy.getArg! 2, gTy.getArg! 3,
            gTy.getArg! 4, gTy.getArg! 5, gTy.getArg! 6, gTy.getArg! 7)
    else
      throwError "ir_enter_rev: expected IRReaches or IRReachesCore goal, got {gTy}"
  let valTy := mkConst ``VDec.IR.Val
  let listValTy := mkApp (mkConst ``List [0]) valTy
  let sepPropTy := mkConst ``AtomSep.SepProp
  let envE := (flattenEnv args).reverse.foldr
    (fun v acc => mkApp3 (mkConst ``List.cons [0]) valTy v acc)
    (mkApp (mkConst ``List.nil [0]) valTy)
  let blkConst := mkConst (← resolveGlobalConstNoOverload blkId)
  let blkVal := unfoldLets (← getConstInfo blkConst.constName!).value!
  let onJ ← withLocalDeclD `nextBid (mkConst ``VDec.IR.BlockId) fun nextBid =>
    withLocalDeclD `nextArgs listValTy fun nextArgs =>
    withLocalDeclD `P' sepPropTy fun P' =>
      mkLambdaFVars #[nextBid, nextArgs, P']
        (mkAppN (mkConst ``VDec.IR.IRReaches)
          #[fn, callees, ab, post, nextBid, nextArgs, P', tailPost])
  let onR ← withLocalDeclD `rv listValTy fun rv =>
    withLocalDeclD `Q sepPropTy fun Q =>
      mkLambdaFVars #[rv, Q] (mkApp2 (mkConst ``AtomSep.Entails) Q (mkApp post rv))
  let onTailR ← withLocalDeclD `rv listValTy fun rv =>
    withLocalDeclD `Q sepPropTy fun Q =>
      mkLambdaFVars #[rv, Q] (mkApp2 (mkConst ``AtomSep.Entails) Q (mkApp tailPost rv))
  let fnAllocas := mkApp (mkConst ``VDec.IR.IRFn.allocas) fn
  let k ← withLocalDeclD `e listValTy fun e =>
    withLocalDeclD `Q sepPropTy fun Q =>
      mkLambdaFVars #[e, Q]
        (mkAppN (mkConst ``VDec.IR.wpTerm)
          #[callees, onJ, onR, blkVal.getArg! 2, e, Q, fnAllocas, ab, onTailR])
  let hblk := mkRefl (mkApp (mkConst ``Option [0]) (mkConst ``VDec.IR.BasicBlock))
    (mkApp2 (mkConst ``Option.some [0]) (mkConst ``VDec.IR.BasicBlock) blkConst)
  let next ← mkFreshExprSyntheticOpaqueMVar
    (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab (blkVal.getArg! 1) envE P k)
  g.assign (mkAppN (mkConst ``irReaches_step_env)
    #[fn, callees, ab, post, tailPost, bidE, args, envE, P, blkConst, hblk,
      mkRefl listValTy envE, next])
  setGoals [next.mvarId!]

elab "ir_bind_pure " bTag:num startIdx:num : tactic => do
  let mut idx := startIdx.getNat; let b := bTag.getNat
  for _ in [0:300] do
    if !(← stepBindPureOne b idx) then break
    idx := idx + 1

end LibsignalBinary.Proofs.Crypto.Curve25519.ScalarLowIR
